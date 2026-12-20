/*
 * measure_rss_exec.c - Low-footprint POSIX C99 process wrapper for accurate
 * Linux peak RSS (ru_maxrss) and monotonic wall-time measurement.
 *
 * Why this helper exists (Phase 6A Defect E2, Part 2):
 *   When Python 3.12 (~20-22 MB RSS) executes fork() + execve() via
 *   subprocess.Popen() and collects rusage with os.wait4(), the Linux kernel
 *   initializes the forked child's mm->hiwater_rss from Python's parent mm
 *   and updates task->signal->maxrss across exec_mmap() before switching to
 *   the new mm_struct. Consequently, wait4() reports
 *       max(python_parent_rss_kb, target_peak_rss_kb)
 *   which creates a ~20.3-21.7 MB measurement floor masking small native
 *   benchmarks.
 *
 *   Running fork() + execvp() + wait4() from this tiny C binary (~1-1.5 MB
 *   pre-fork RSS, zero heap allocations before fork()) drops the inheritance
 *   floor by ~15x so native benchmark peak RSS is measured accurately.
 *
 * Usage:
 *   measure_rss_exec [--meta-file <path>] [--core <cpu>] -- <cmd> [args...]
 *   measure_rss_exec --self-test [--meta-file <path>] [--core <cpu>] [-- <cmd> [args...]]
 *   measure_rss_exec --noop
 *
 * Build (zero warnings on Linux):
 *   cc -std=c99 -O2 -Wall -Wextra -Wpedantic -o measure_rss_exec measure_rss_exec.c
 */

#if defined(__linux__)
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#else
#ifndef _DEFAULT_SOURCE
#define _DEFAULT_SOURCE
#endif
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#endif

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#if defined(__linux__)
#include <sched.h>
#endif

#define SELF_TEST_MAX_RSS_KB 2560L
#define FLOOR_MARGIN_KB 64L

static void write_all(int fd, const char *buf, size_t len) {
    size_t off = 0;
    while (off < len) {
        ssize_t n = write(fd, buf + off, len - off);
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            break;
        }
        off += (size_t)n;
    }
}

static int parse_nonneg_int(const char *s, int *out) {
    char *end = NULL;
    long v;
    if (s == NULL || s[0] == '\0') {
        return -1;
    }
    errno = 0;
    v = strtol(s, &end, 10);
    if (errno != 0 || end == s || *end != '\0' || v < 0 || v > INT_MAX) {
        return -1;
    }
    *out = (int)v;
    return 0;
}

static long parse_status_kb(const char *buf, const char *key) {
    size_t klen = strlen(key);
    const char *p = buf;
    while (*p != '\0') {
        if (strncmp(p, key, klen) == 0) {
            const char *q = p + klen;
            char *end = NULL;
            long val;
            while (*q == ' ' || *q == '\t') {
                q++;
            }
            errno = 0;
            val = strtol(q, &end, 10);
            if (errno == 0 && end != q && val >= 0) {
                return val;
            }
            return -1;
        }
        while (*p != '\0' && *p != '\n') {
            p++;
        }
        if (*p == '\n') {
            p++;
        }
    }
    return -1;
}

static void read_self_proc_rss(long *vmhwm_kb, long *vmrss_kb) {
    *vmhwm_kb = -1;
    *vmrss_kb = -1;
#if defined(__linux__)
    int fd = open("/proc/self/status", O_RDONLY);
    if (fd < 0) {
        return;
    }
    char buf[4096];
    size_t used = 0;
    while (used + 1 < sizeof(buf)) {
        ssize_t n = read(fd, buf + used, sizeof(buf) - 1 - used);
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            break;
        }
        if (n == 0) {
            break;
        }
        used += (size_t)n;
    }
    close(fd);
    buf[used] = '\0';
    *vmhwm_kb = parse_status_kb(buf, "VmHWM:");
    *vmrss_kb = parse_status_kb(buf, "VmRSS:");
#endif
}

static int64_t timespec_diff_ns(const struct timespec *a, const struct timespec *b) {
    int64_t sec = (int64_t)(b->tv_sec - a->tv_sec);
    int64_t nsec = (int64_t)(b->tv_nsec - a->tv_nsec);
    return sec * 1000000000LL + nsec;
}

static int pin_current_process_to_core(int core) {
#if defined(__linux__)
    int n_cpus = core + 1;
    if (n_cpus < 64) {
        n_cpus = 64;
    }
    size_t set_sz = CPU_ALLOC_SIZE((size_t)n_cpus);
    cpu_set_t *set = CPU_ALLOC((size_t)n_cpus);
    if (set == NULL) {
        return errno ? errno : ENOMEM;
    }
    CPU_ZERO_S(set_sz, set);
    CPU_SET_S((size_t)core, set_sz, set);
    int rc = sched_setaffinity(0, set_sz, set);
    int saved_err = errno;
    CPU_FREE(set);
    if (rc != 0) {
        return saved_err ? saved_err : EINVAL;
    }
    return 0;
#else
    (void)core;
    return ENOSYS;
#endif
}

static int open_cloexec_pipe(int fds[2]) {
#if defined(__linux__)
    if (pipe2(fds, O_CLOEXEC) == 0) {
        return 0;
    }
    return -1;
#else
    if (pipe(fds) != 0) {
        return -1;
    }
    if (fcntl(fds[0], F_SETFD, FD_CLOEXEC) != 0 ||
        fcntl(fds[1], F_SETFD, FD_CLOEXEC) != 0) {
        int saved = errno;
        close(fds[0]);
        close(fds[1]);
        errno = saved;
        return -1;
    }
    return 0;
#endif
}

static void print_usage(const char *prog) {
    fprintf(stderr,
            "Usage:\n"
            "  %s [--meta-file <path>] [--core <cpu>] -- <cmd> [args...]\n"
            "  %s --self-test [--meta-file <path>] [--core <cpu>] [-- <cmd> [args...]]\n"
            "  %s --noop\n",
            prog, prog, prog);
}

int main(int argc, char **argv) {
    const char *meta_file = NULL;
    int core = -1;
    int self_test = 0;
    int cmd_idx = -1;

    if (argc == 2 && strcmp(argv[1], "--noop") == 0) {
        _exit(0);
    }

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--") == 0) {
            cmd_idx = i + 1;
            break;
        } else if (strcmp(argv[i], "--meta-file") == 0) {
            if (i + 1 >= argc) {
                print_usage(argv[0]);
                return 2;
            }
            meta_file = argv[++i];
        } else if (strcmp(argv[i], "--core") == 0) {
            if (i + 1 >= argc || parse_nonneg_int(argv[++i], &core) != 0) {
                fprintf(stderr, "measure_rss_exec: invalid --core value\n");
                return 2;
            }
        } else if (strcmp(argv[i], "--self-test") == 0) {
            self_test = 1;
        } else if (strcmp(argv[i], "--help") == 0 || strcmp(argv[i], "-h") == 0) {
            print_usage(argv[0]);
            return 0;
        } else {
            fprintf(stderr, "measure_rss_exec: unknown option: %s\n", argv[i]);
            print_usage(argv[0]);
            return 2;
        }
    }

    char *default_cmd[3];
    char **child_argv = NULL;
    if (cmd_idx >= 0 && cmd_idx < argc) {
        child_argv = &argv[cmd_idx];
    } else if (self_test) {
        static char noop_arg[] = "--noop";
        default_cmd[0] = argv[0];
        default_cmd[1] = noop_arg;
        default_cmd[2] = NULL;
        child_argv = default_cmd;
    } else {
        print_usage(argv[0]);
        return 2;
    }

    long wrapper_vmhwm_kb = -1;
    long wrapper_vmrss_kb = -1;
    read_self_proc_rss(&wrapper_vmhwm_kb, &wrapper_vmrss_kb);

    int err_pipe[2];
    if (open_cloexec_pipe(err_pipe) != 0) {
        perror("measure_rss_exec: pipe");
        return 1;
    }

    struct timespec t0;
    struct timespec t1;
    if (clock_gettime(CLOCK_MONOTONIC, &t0) != 0) {
        perror("measure_rss_exec: clock_gettime(start)");
        close(err_pipe[0]);
        close(err_pipe[1]);
        return 1;
    }

    pid_t pid = fork();
    if (pid < 0) {
        int saved = errno;
        close(err_pipe[0]);
        close(err_pipe[1]);
        fprintf(stderr, "measure_rss_exec: fork failed: %s\n", strerror(saved));
        return 1;
    }

    if (pid == 0) {
        close(err_pipe[0]);
        if (core >= 0) {
            int pin_err = pin_current_process_to_core(core);
            if (pin_err != 0) {
                int msg[2] = {1, pin_err};
                write_all(err_pipe[1], (const char *)msg, sizeof(msg));
                close(err_pipe[1]);
                _exit(126);
            }
        }
        execvp(child_argv[0], child_argv);
        int exec_err = errno ? errno : ENOEXEC;
        int msg[2] = {2, exec_err};
        write_all(err_pipe[1], (const char *)msg, sizeof(msg));
        close(err_pipe[1]);
        _exit(127);
    }

    close(err_pipe[1]);

    int child_err_msg[2] = {0, 0};
    size_t err_bytes = 0;
    while (err_bytes < sizeof(child_err_msg)) {
        ssize_t n = read(err_pipe[0], ((char *)child_err_msg) + err_bytes,
                         sizeof(child_err_msg) - err_bytes);
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            break;
        }
        if (n == 0) {
            break;
        }
        err_bytes += (size_t)n;
    }
    close(err_pipe[0]);

    int status = 0;
    struct rusage ru;
    memset(&ru, 0, sizeof(ru));
    pid_t wpid;
    do {
        wpid = wait4(pid, &status, 0, &ru);
    } while (wpid < 0 && errno == EINTR);

    if (clock_gettime(CLOCK_MONOTONIC, &t1) != 0) {
        perror("measure_rss_exec: clock_gettime(end)");
        return 1;
    }

    if (wpid < 0) {
        perror("measure_rss_exec: wait4");
        return 1;
    }

    if (err_bytes == sizeof(child_err_msg)) {
        const char *stage = (child_err_msg[0] == 1) ? "sched_setaffinity" : "execvp";
        fprintf(stderr, "measure_rss_exec: child %s(%s) failed: %s\n",
                stage, child_argv[0], strerror(child_err_msg[1]));
        return 127;
    }

    int64_t wall_ns = timespec_diff_ns(&t0, &t1);
    if (wall_ns < 0) {
        wall_ns = 0;
    }

    int exit_code = 0;
    int term_sig = 0;
    if (WIFEXITED(status)) {
        exit_code = WEXITSTATUS(status);
    } else if (WIFSIGNALED(status)) {
        term_sig = WTERMSIG(status);
        exit_code = 128 + term_sig;
    }

#if defined(__APPLE__)
    long ru_maxrss_kb = (long)(ru.ru_maxrss / 1024L);
#else
    long ru_maxrss_kb = (long)ru.ru_maxrss;
#endif
    int64_t ru_utime_us = (int64_t)ru.ru_utime.tv_sec * 1000000LL + (int64_t)ru.ru_utime.tv_usec;
    int64_t ru_stime_us = (int64_t)ru.ru_stime.tv_sec * 1000000LL + (int64_t)ru.ru_stime.tv_usec;
    int at_wrapper_floor = (wrapper_vmhwm_kb > 0 && ru_maxrss_kb > 0 &&
                            ru_maxrss_kb <= wrapper_vmhwm_kb + FLOOR_MARGIN_KB) ? 1 : 0;

    char json_buf[512];
    int n = snprintf(
        json_buf,
        sizeof(json_buf),
        "{\"wall_ns\":%lld,\"exit_code\":%d,\"signal\":%d,"
        "\"ru_maxrss_kb\":%ld,\"wrapper_vmhwm_kb\":%ld,"
        "\"wrapper_vmrss_kb\":%ld,\"at_wrapper_floor\":%s,"
        "\"ru_utime_us\":%lld,\"ru_stime_us\":%lld,"
        "\"ru_minflt\":%ld,\"ru_majflt\":%ld}\n",
        (long long)wall_ns,
        exit_code,
        term_sig,
        ru_maxrss_kb,
        wrapper_vmhwm_kb,
        wrapper_vmrss_kb,
        at_wrapper_floor ? "true" : "false",
        (long long)ru_utime_us,
        (long long)ru_stime_us,
        (long)ru.ru_minflt,
        (long)ru.ru_majflt
    );
    if (n < 0 || (size_t)n >= sizeof(json_buf)) {
        fprintf(stderr, "measure_rss_exec: metadata buffer overflow\n");
        return 1;
    }

    if (meta_file != NULL) {
        int mfd = open(meta_file, O_WRONLY | O_CREAT | O_TRUNC, 0644);
        if (mfd < 0) {
            perror("measure_rss_exec: open meta-file");
            return 1;
        }
        write_all(mfd, json_buf, (size_t)n);
        if (close(mfd) != 0) {
            perror("measure_rss_exec: close meta-file");
            return 1;
        }
    } else {
        write_all(STDOUT_FILENO, json_buf, (size_t)n);
    }

    if (self_test) {
        if (exit_code != 0 || term_sig != 0) {
            fprintf(stderr, "measure_rss_exec self-test FAIL: exit_code=%d signal=%d\n",
                    exit_code, term_sig);
            return 1;
        }
        if (ru_maxrss_kb <= 0 || ru_maxrss_kb >= SELF_TEST_MAX_RSS_KB) {
            fprintf(stderr,
                    "measure_rss_exec self-test FAIL: ru_maxrss_kb=%ld (expected 1..%ld KB)\n",
                    ru_maxrss_kb, SELF_TEST_MAX_RSS_KB - 1L);
            return 1;
        }
    }

    return exit_code;
}
