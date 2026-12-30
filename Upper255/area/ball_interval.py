"""Outward fixed-point intervals for the circular-cover certificates."""

from fractions import Fraction
from math import isqrt


SCALE = 10**37


def ceildiv(n, d):
    return -((-n) // d)


class I:
    __slots__ = ("l", "h")

    def __init__(self, lower, upper):
        if lower > upper:
            raise ValueError("reversed interval")
        self.l = lower
        self.h = upper

    def __add__(self, other):
        other = iv(other)
        return I(self.l + other.l, self.h + other.h)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.h, -self.l)

    def __sub__(self, other):
        return self + (-iv(other))

    def __rsub__(self, other):
        return iv(other) + (-self)

    def __mul__(self, other):
        other = iv(other)
        products = (self.l * other.l, self.l * other.h, self.h * other.l, self.h * other.h)
        return I(min(products) // SCALE, ceildiv(max(products), SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if type(other) is int and other > 0:
            return I(self.l // other, ceildiv(self.h, other))
        other = iv(other)
        if other.l <= 0 <= other.h:
            raise ValueError("interval division by zero")
        return self * I(SCALE*SCALE // other.h, ceildiv(SCALE*SCALE, other.l))

    def __rtruediv__(self, other):
        return iv(other) / self

    def root(self):
        if self.l < 0:
            raise ValueError("negative interval radicand")
        hi = isqrt(self.h*SCALE)
        return I(isqrt(self.l*SCALE), hi + (hi*hi != self.h*SCALE))

    def rep(self):
        def render(n):
            prefix = "-" if n < 0 else ""
            return f"{prefix}{abs(n)//SCALE}.{abs(n)%SCALE:037d}"

        return [render(self.l), render(self.h)]


def iv(value):
    if type(value) is I:
        return value
    ratio = Fraction(value) * SCALE
    return I(ratio.numerator // ratio.denominator, ceildiv(ratio.numerator, ratio.denominator))


def span(a, b):
    return I(iv(a).l, iv(b).h)


def norm(p):
    return p[0]*p[0] + p[1]*p[1]


O = iv(0)
half = iv(Fraction(1, 2))
