def clamp(value):
    if value < 0:
        return 0
    return value


def sum_range(limit):
    total = 0
    for item in range(limit):
        total = total + item
    return total
