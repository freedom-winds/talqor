PREFIX = "talqor"
from helper import bump


def join_label(a, b):
    return a + b


def bumped(value):
    return bump(value)


def literal_label():
    return "translated"
