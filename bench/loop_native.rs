fn main() {
    let mut sum: i64 = 0;
    let mut i: i64 = 0;
    while i < 10_000_000 {
        sum += i;
        i += 1;
    }
    println!("{}", sum);
}
