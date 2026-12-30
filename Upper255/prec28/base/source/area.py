"""Independent interval verification of the second-zero boundary area."""

from fractions import Fraction
from math import isqrt


DIGITS = 45
SCALE = 10**DIGITS
PARAMETERS = ("a", "b0", "c0", "tan_half_delta")


class VerificationError(ValueError):
    pass


def ceiling(n, d):
    return -((-n) // d)


class Interval:
    """A closed interval with endpoints on the fixed rational lattice."""

    def __init__(self, lower, upper):
        self.lo, self.hi = lower, upper

    @staticmethod
    def of(x):
        if isinstance(x, Interval):
            return x
        if not isinstance(x, (int, Fraction)):
            raise TypeError("expected an integer, fraction, or interval")
        numerator = x.numerator * SCALE
        return Interval(numerator // x.denominator, ceiling(numerator, x.denominator))

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, other):
        if isinstance(other, Series):
            return NotImplemented
        y = Interval.of(other)
        return Interval(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, Series):
            return NotImplemented
        y = Interval.of(other)
        products = (self.lo * y.lo, self.lo * y.hi, self.hi * y.lo, self.hi * y.hi)
        return Interval(min(products) // SCALE, ceiling(max(products), SCALE))

    __rmul__ = __mul__

    def inverse(self):
        if self.lo <= 0 <= self.hi:
            raise VerificationError("reciprocal enclosure hits zero")
        return Interval(SCALE**2 // self.hi, ceiling(SCALE**2, self.lo))

    def __truediv__(self, other):
        if isinstance(other, Series):
            return NotImplemented
        if isinstance(other, int):
            if other < 0:
                return (-self) / (-other)
            return Interval(self.lo // other, ceiling(self.hi, other))
        return self * Interval.of(other).inverse()

    def __rtruediv__(self, other):
        return Interval.of(other) * self.inverse()

    def sqrt(self):
        if self.lo < 0:
            raise VerificationError("square-root enclosure hits negative values")
        lower = isqrt(self.lo * SCALE)
        upper = isqrt(self.hi * SCALE)
        return Interval(lower, upper + (upper * upper < self.hi * SCALE))

    def absolute_upper(self):
        upper = max(abs(self.lo), abs(self.hi))
        return Interval(upper, upper)

    def render(self):
        def decimal(endpoint):
            integer, remainder = divmod(abs(endpoint), SCALE)
            sign = "-" if endpoint < 0 else ""
            return f"{sign}{integer}.{remainder:0{DIGITS}d}"
        return [decimal(self.lo), decimal(self.hi)]


class Series:
    """Normalized derivative enclosures, at a point or throughout a cell.

    Coefficient k encloses f^(k)/k! for each base point in the enclosure
    of coefficient zero of the input variable. All recurrences are formal
    power-series identities in a displacement about such a base point.
    """

    def __init__(self, coefficients):
        self.c = tuple(coefficients)

    @classmethod
    def variable(cls, base, order):
        return cls([Interval.of(base), Interval.of(1)] + [Interval.of(0)] * (order - 1))

    def extended(self, other):
        if isinstance(other, Series):
            if len(self.c) != len(other.c):
                raise ValueError("incompatible series orders")
            return other.c
        return (Interval.of(other),) + (Interval.of(0),) * (len(self.c) - 1)

    def __neg__(self):
        return Series(-x for x in self.c)

    def __add__(self, other):
        return Series(x + y for x, y in zip(self.c, self.extended(other)))

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Series):
            return Series(x * other for x in self.c)
        y = self.extended(other)
        return Series(sum(self.c[i] * y[k - i] for i in range(k + 1))
                      for k in range(len(self.c)))

    __rmul__ = __mul__

    def inverse(self):
        reciprocal = self.c[0].inverse()
        result = [reciprocal]
        for k in range(1, len(self.c)):
            tail = sum(self.c[i] * result[k - i] for i in range(1, k + 1))
            result.append(-tail * reciprocal)
        return Series(result)

    def __truediv__(self, other):
        if isinstance(other, Series):
            return self * other.inverse()
        return Series(x / other for x in self.c)

    def __rtruediv__(self, other):
        return self.inverse() * other

    def sqrt(self):
        root = self.c[0].sqrt()
        divisor = (2 * root).inverse()
        result = [root]
        for k in range(1, len(self.c)):
            middle = sum(result[i] * result[k - i] for i in range(1, k))
            result.append((self.c[k] - middle) * divisor)
        return Series(result)

    def derivative(self):
        return Series(k * self.c[k] for k in range(1, len(self.c)))


def positive(name, value):
    if value.lo <= 0:
        raise VerificationError(f"{name} is not strictly positive: {value.render()}")
    return value


def plus(u, v):
    return u[0] + v[0], u[1] + v[1]


def minus(u, v):
    return u[0] - v[0], u[1] - v[1]


def scale(factor, u):
    return factor * u[0], factor * u[1]


def quarterturn(u):
    return -u[1], u[0]


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1]


def cross(u, v):
    return u[0] * v[1] - u[1] * v[0]


def rotate(u, v):
    return u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0]


def outward(p, q):
    return scale(-1, quarterturn(minus(q, p)))


def angles(name, normals):
    """Adjacent normal gaps lie strictly between 0 and pi/2."""
    checks = []
    for index, (start, end) in enumerate(zip(normals, normals[1:]), 1):
        checks.append(positive(f"{name} turn {index}", cross(start, end)))
        positive(f"{name} acute turn {index}", dot(start, end))
    # Keep all intermediate normals inside the same endpoint sector.
    for index, normal in enumerate(normals[1:-1], 1):
        positive(f"{name} sector start {index}", cross(normals[0], normal))
        positive(f"{name} sector end {index}", cross(normal, normals[-1]))
    return checks


class Boundary:
    def __init__(self, parameters, epsilon):
        self.a, self.b, self.c = (Interval.of(parameters[k]) for k in PARAMETERS[:3])
        self.epsilon = Interval.of(epsilon)
        self.half = Interval.of(Fraction(1, 2))
        self.r = Interval.of(3).sqrt() / 2
        self.u = (Interval.of(1), Interval.of(0))
        self.v = (self.half, self.r)
        self.w = (-self.half, self.r)
        self.j, self.k = quarterturn(self.v), scale(-1, quarterturn(self.w))
        self.d = self.line_height(self.c)
        self.R = self.intersection(self.side_n(self.b), self.side_l(self.c))
        self.U = self.intersection(self.side_n(-self.b), self.side_l(self.d))
        self.Q = self.side_l(self.a)
        span = minus(self.R, self.Q)
        distance_squared = dot(span, span)
        tangent_size = positive("R outside the unit circle about Q", distance_squared - 1).sqrt()
        self.T = plus(self.Q, scale(1 / distance_squared,
                                    minus(span, scale(tangent_size, quarterturn(span)))))
        self.top_step = minus(self.T, self.R)
        # At R, the two positive roots in contact_coordinates are obtained
        # from the unit-distance identities by projecting onto v,j and w,k.
        positive("start branch N", dot(minus(self.R, self.side_n(self.b)), self.j))
        positive("start branch L", dot(minus(self.R, self.side_l(self.c)), self.k))
        # Hence B(R)=b0 and C(R)=c0, so gamma(0)=U identically.
        self.V = self.gamma(Interval.of(1))

    def side_n(self, coordinate):
        return plus(scale(-self.half, self.v), scale(coordinate, self.j))

    def side_l(self, coordinate):
        return plus(scale(-self.half, self.w), scale(coordinate, self.k))

    def line_height(self, c):
        offset = Fraction(3, 4) + self.r * c
        return (c - self.r) / 2 + (1 - offset * offset).sqrt()

    def contact_coordinates(self, point):
        first = dot(self.v, point) + self.half
        second = dot(self.w, point) + self.half
        return (dot(self.j, point) - (1 - first * first).sqrt(),
                dot(self.k, point) - (1 - second * second).sqrt())

    def intersection(self, center1, center2):
        span = minus(center2, center1)
        factor = (1 / dot(span, span) - Fraction(1, 4)).sqrt()
        return plus(scale(self.half, plus(center1, center2)),
                    scale(factor, quarterturn(span)))

    def gamma(self, time, branches=False):
        point = plus(self.R, scale(time, self.top_step))
        b, c = self.contact_coordinates(point)
        center1, center2 = self.side_n(-b), self.side_l(self.line_height(c))
        point = self.intersection(center1, center2)
        if branches:
            return point, dot(minus(point, center1), self.j), dot(minus(point, center2), self.k)
        return point

    def pieces(self):
        a, h, r, u, v, w = self.a, self.half, self.r, self.u, self.v, self.w
        left = (-h, a)
        turn = -2 * a
        denominator = 1 + turn * turn
        p = ((1 - turn * turn) / denominator, 2 * turn / denominator)
        q = rotate(v, p)
        F, B, D = (-h, r / 3), (h, r / 3), (Interval.of(0), -2 * r / 3)
        Z = (h, -a)
        Zb = plus(self.side_n(-a), v)
        H = minus(Z, u)
        f = (-r, h)
        ray = scale(h / dot(scale(-1, p), f), f)
        dx = h - ray[0]
        height = (1 - dx * dx).sqrt() - ray[1]
        Zs = (h, -height)
        outward_e = (-r, -h)
        projection = h - self.epsilon - dot(outward_e, Z)
        Ue = plus(Z, minus(scale(projection, outward_e),
                           scale((1 - projection * projection).sqrt(), quarterturn(outward_e))))
        Te = self.intersection(Zs, Zb)
        Ie, Ic = minus(Zb, q), plus(left, p)
        G = self.side_l(self.line_height(a))
        Pr, Pl = plus(self.side_n(a), v), plus(G, w)
        I = self.intersection(self.side_n(a), self.Q)
        R, T, U, V = self.R, self.T, self.U, self.V
        vertices = [F, H, Ue, Te, Ie, self.side_n(a), D, G, Ic, Z, B, Pr, I, T, R, U, V, Pl, F]
        arcs = {1: Z, 3: Zb, 7: left, 11: self.side_n(a), 12: self.Q, 16: G}
        derivative_start = tuple(item.c[1] for item in self.gamma(Series.variable(0, 1)))
        derivative_end = tuple(item.c[1] for item in self.gamma(Series.variable(1, 1)))
        # The unit circle about Q touches RT at T. Its positive contact
        # branch gives C(T)=a and C'(T)=0. Differentiating the unit-circle
        # identity about L(D(C)) then gives an exact join to the arc V–Pl.
        positive("end contact branch Q", dot(minus(T, self.Q), self.k))
        positive("curve to arc at V", dot(derivative_end, quarterturn(minus(V, G))))
        minus_u, minus_v, minus_w = (scale(-1, axis) for axis in (u, v, w))
        normals = (
            ("lower left", (minus_u, minus(Ue, Z), outward(Ue, Te), minus(Te, Zb), scale(-1, q), minus_v)),
            ("bottom", (minus_v, minus_w)),
            ("lower right", (minus_w, minus(G, left), p, u)),
            ("right", (u, v)),
            ("top", (v, minus(I, self.side_n(a)), minus(I, self.Q), minus(T, self.Q),
                     outward(R, U), scale(-1, quarterturn(derivative_start)), minus(V, G), w)),
            ("upper left", (w, minus_u)),
        )
        checks = []
        for label, sector in normals:
            checks.extend(angles(label, sector))
        positive("arc to tangent at T", dot(minus(R, T), quarterturn(minus(T, self.Q))))
        # All line directions lying on named hexagon faces are identities.
        # Check their orientation by projection onto the anticipated tangent.
        face_edges = {0: minus_u, 4: scale(-1, q), 5: minus_v, 6: minus_w,
                      8: p, 9: u, 10: v, 17: w}
        for index, normal in face_edges.items():
            segment = minus(vertices[index + 1], vertices[index])
            positive(f"face edge {index} orientation", dot(segment, quarterturn(normal)))
        return vertices, arcs, min(check.lo for check in checks)


def atan_positive(x, terms=22):
    positive("atan argument", x)
    positive("atan series convergence", 1 - x)
    square = x * x
    term = x
    total = Interval.of(0)
    for k in range(terms):
        total += term / (2 * k + 1)
        term *= -square
    next_term = term / (2 * terms + 1)
    return total + Interval(min(next_term.lo, 0), max(next_term.hi, 0))


def arc_correction(start, end, center):
    x, y = minus(start, center), minus(end, center)
    # All arc endpoints are exactly unit distance from their respective
    # centers by the face/circle intersection identities in Boundary.
    for vector in (x, y):
        norm = dot(vector, vector)
        if not norm.lo <= SCALE <= norm.hi:
            raise VerificationError(f"unit arc endpoint discrepancy: {norm.render()}")
    sine = positive("arc orientation", cross(x, y))
    cosine = positive("acute arc", dot(x, y))
    # tan(theta/2) = sin(theta)/(1+cos(theta)).
    return atan_positive(sine / (1 + cosine)) - sine / 2


def green_expression(series_points):
    velocity = tuple(coordinate.derivative() for coordinate in series_points)
    same_order = tuple(Series(coordinate.c[:-1]) for coordinate in series_points)
    return cross(same_order, velocity) / 2


def integrate_curve(boundary, cells, order):
    half_width = Fraction(1, 2 * cells)
    factors = [Interval.of(2 * half_width**(k + 1) / (k + 1)) for k in range(order + 1)]
    total = Interval.of(0)
    estimates = {}
    remainder_upper = 0
    for i in range(cells):
        midpoint = Fraction(2 * i + 1, 2 * cells)
        start, end = Interval.of(midpoint - half_width), Interval.of(midpoint + half_width)
        cell = Interval(start.lo, end.hi)
        points, n_branch, l_branch = boundary.gamma(Series.variable(cell, order + 1), branches=True)
        velocity = tuple(coordinate.c[1] for coordinate in points)
        acceleration = tuple(2 * coordinate.c[2] for coordinate in points)
        signs = {"-dx": -velocity[0], "-dy": -velocity[1],
                 "curvature determinant": cross(velocity, acceleration),
                 "branch N": n_branch.c[0], "branch L": l_branch.c[0]}
        for name, value in signs.items():
            positive(f"cell {i} {name}", value)
            estimates[name] = min(estimates.get(name, value.lo), value.lo)

        centered = boundary.gamma(Series.variable(midpoint, order))
        coefficients = green_expression(centered).c
        polynomial = sum(coefficients[k] * factors[k] for k in range(0, order, 2))
        # Taylor to degree order-1, with Lagrange remainder bounded using
        # the coefficient of order at every base point in the whole cell.
        derivative_bound = green_expression(points).c[order].absolute_upper()
        remainder = derivative_bound * factors[order]
        total += polynomial + Interval(-remainder.hi, remainder.hi)
        remainder_upper += remainder.hi
    return total, estimates, remainder_upper


def verify(parameters, cells, order, epsilon):
    boundary = Boundary(parameters, epsilon)
    vertices, arcs, normal_minimum = boundary.pieces()
    edges = list(zip(vertices, vertices[1:]))
    polygon = sum(cross(x, y) for x, y in edges) / 2
    circles = sum(arc_correction(*edges[i], center) for i, center in arcs.items())
    curve, signs, remainder = integrate_curve(boundary, cells, order)
    curve_correction = curve - cross(boundary.U, boundary.V) / 2
    return polygon + circles + curve_correction, {
        "polygon": polygon.render(),
        "circular arc correction": circles.render(),
        "curve Green integral": curve.render(),
        "curve correction": curve_correction.render(),
        "summed curve integration remainder bound": Interval(0, remainder).render()[1],
        "normal turn determinant lower bound": Interval(normal_minimum, normal_minimum).render()[0],
        "curve sign lower bounds": {name: Interval(value, value).render()[0] for name, value in signs.items()},
    }
