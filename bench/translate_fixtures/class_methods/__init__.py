class Counter:
    def __init__(self, start):
        value = start

    def bump(self, amount):
        return amount + 1


def make_counter(seed):
    return seed + 1
