"""Finite replay from the proof formulas, using interval Bernstein bounds."""

import argparse
from fractions import Fraction as F
import json
from math import comb, isqrt
from pathlib import Path


class I:
    """Exact rational interval, with outward rounding only at square roots."""

    def __init__(self, low=0, high=None):
        self.low = F(low)
        self.high = self.low if high is None else F(high)

    @staticmethod
    def cast(value):
        return value if isinstance(value, I) else I(value)

    def __add__(self, other):
        if isinstance(other, Poly):
            return NotImplemented
        other = I.cast(other)
        return I(self.low + other.low, self.high + other.high)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.high, -self.low)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, Poly):
            return NotImplemented
        other = I.cast(other)
        products = [x * y for x in (self.low, self.high) for y in (other.low, other.high)]
        return I(min(products), max(products))

    __rmul__ = __mul__

    def inv(self):
        if self.low <= 0 <= self.high:
            raise ValueError("denominator enclosure crosses zero")
        return I(1 / self.high, 1 / self.low)

    def __truediv__(self, other):
        return self * I.cast(other).inv()

    def __rtruediv__(self, other):
        return self.inv() * other

    def sqrt(self):
        if self.low < 0:
            raise ValueError("negative radicand enclosure")
        grid = 10**52
        low = isqrt((self.low * grid**2).__floor__())
        high = isqrt((self.high * grid**2).__floor__())
        if F(high**2, grid**2) < self.high:
            high += 1
        return I(F(low, grid), F(high, grid))


class Poly:
    def __init__(self, coefficients):
        self.c = [I.cast(value) for value in coefficients]

    @staticmethod
    def cast(other):
        return other if isinstance(other, Poly) else Poly([other])

    def get(self, i):
        return self.c[i] if i < len(self.c) else I()

    def __add__(self, other):
        other = Poly.cast(other)
        return Poly(self.get(i) + other.get(i) for i in range(max(len(self.c), len(other.c))))

    __radd__ = __add__

    def __neg__(self):
        return Poly(-a for a in self.c)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Poly):
            return Poly(a * other for a in self.c)
        coefficients = [I() for _ in range(len(self.c) + len(other.c) - 1)]
        for i, a in enumerate(self.c):
            for j, b in enumerate(other.c):
                coefficients[i + j] += a * b
        return Poly(coefficients)

    __rmul__ = __mul__

    def __truediv__(self, other):
        return self * I.cast(other).inv()

    def bernstein_lower(self, start, stop):
        """Map [start, stop] to [0,1], then convert powers to Bernstein."""
        degree = len(self.c) - 1
        powers = [
            sum(self.c[i] * (comb(i, k) * start**(i-k) * (stop-start)**k)
                for i in range(k, degree+1))
            for k in range(degree+1)
        ]
        return min(sum(powers[k] * F(comb(j, k), comb(degree, k)) for k in range(j+1)).low
                   for j in range(degree+1))


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y))


def minus(x, y):
    return tuple(a - b for a, b in zip(x, y))


def scale(c, x):
    return tuple(c * a for a in x)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def J(x):
    return (-x[1], x[0])


def det(x, y):
    return dot(J(x), y)


def rotate(cos_sin, x):
    c, s = cos_sin
    return plus(scale(c, x), scale(s, J(x)))


def reflect(axis, x):
    return minus(scale(2 * dot(axis, x), axis), x)


def half_angle(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def circle_intersection(x, y):
    d = minus(y, x)
    return plus(scale(F(1, 2), plus(x, y)), scale((1/dot(d, d)-F(1, 4)).sqrt(), J(d)))


class Checks:
    def __init__(self):
        self.results = {}

    def save(self, name, lower, allow_zero=False):
        if lower < 0 or (not allow_zero and lower == 0):
            raise ValueError(f"{name}: failed at lower bound {decimal_floor(lower)}")
        self.results[name] = min(self.results.get(name, lower), lower)

    def positive(self, name, value):
        self.save(name, I.cast(value).low)

    def range(self, name, p, left, right, allow_zero=False):
        # Eight low-degree enclosures avoid overestimating from a single
        # set of Bernstein coefficients on the longest angular interval.
        lo = min(p.bernstein_lower(left+(right-left)*F(i, 8), left+(right-left)*F(i+1, 8))
                 for i in range(8))
        self.save(name, lo, allow_zero)


def decimal_floor(value):
    digits = 35
    n = (value * 10**digits).__floor__()
    integer, decimal = divmod(abs(n), 10**digits)
    sign = "-" if n < 0 else ""
    return f"{sign}{integer}.{decimal:0{digits}d}"


def symmetry_table():
    tangent = (1, 2, -3, -1, -2, 3)
    transforms = {}
    for i in range(6):
        for kind, signs in (("R", [tangent[(j-i) % 6] for j in range(3)]),
                            ("H", [-tangent[(i-j) % 6] for j in range(3)])):
            transforms[f"{kind}{i}"] = (signs[0], signs[1], -signs[2])
    lower = {key for key, (d, b, c) in transforms.items() if d < 0 and b < 0}
    if lower != {"R3", "R4", "H0", "H1"}:
        raise ValueError("7.4: sign classification differs from the proof")
    for key in lower:
        kind, i = key[0], int(key[1])
        partner = f"{'H' if kind == 'R' else 'R'}{(4-i) % 6}"
        if partner not in lower or partner == key:
            raise ValueError("7.4: double-lower pairing differs from the proof")
    if transforms["H1"] != (-2, -1, 3):
        raise ValueError("8.2: H1 contact coordinate signs differ from the proof")
    return transforms


def verify(raw):
    names = ("a", "b0", "c0", "tan_half_delta", "epsilon")
    if any(type(raw[name]) is not str for name in names):
        raise ValueError("expected exact strings for all certificate parameters")
    a, b0, c0, tan_delta, eps = (I(F(raw[name])) for name in names)
    check = Checks()
    positive, whole = check.positive, check.range
    half = F(1, 2)
    r = I(3).sqrt()/2
    u, v, w = (I(1), I()), (I(half), r), (I(-half), r)
    j, k = J(v), scale(-1, J(w))
    A, B, f, e = (I(), I(1)), (r, I(half)), (-r, I(half)), (-r, I(-half))
    gamma_t = F("0.05371")
    gamma_cs = half_angle(gamma_t)
    psi_cs = half_angle(2*a)
    delta_cs = half_angle(tan_delta)
    thirty = (r, I(half))
    sigma_cs = rotate(thirty, (psi_cs[0], -psi_cs[1]))
    tau_cs = rotate(thirty, (gamma_cs[0], -gamma_cs[1]))

    positive("1: delta positive", delta_cs[1])
    positive("1: delta below pi/6", delta_cs[0]-r)
    positive("1: psi positive", psi_cs[1])
    positive("1: psi below pi/6", psi_cs[0]-r)
    positive("8: twice gamma below pi/6", det(rotate(gamma_cs, gamma_cs), thirty))
    positive("8: tau below psi", det(tau_cs, psi_cs))

    def N(b):
        return plus(scale(-half, v), scale(b, j))

    def D(c):
        z = F(3, 4) + r*c
        return (c-r)/2 + (1-z*z).sqrt()

    Da, Dc = D(a), D(c0)
    for label, value in (("b0", b0), ("a-b0", a-b0), ("c0-a", c0-a),
                         ("D(c0)-c0", Dc-c0), ("D(a)-D(c0)", Da-Dc), ("r/3-D(a)", r/3-Da)):
        positive(f"2: {label}", value)
    Z = (I(half), -a)
    p = (psi_cs[0], -psi_cs[1])
    q = rotate(v, p)
    n = reflect(v, q)
    r0 = scale(1/(2*sigma_cs[0]), f)
    horizontal = half-r0[0]
    s0 = (1-horizontal*horizontal).sqrt()-r0[1]
    Zs = (I(half), -s0)
    Zb = plus(N(-a), v)
    m = half-eps-dot(e, Z)
    U = minus(plus(Z, scale(m, e)), scale((1-m*m).sqrt(), J(e)))
    T = circle_intersection(Zs, Zb)
    for label, value in (("s0", s0), ("a-s0", a-s0), ("U below Zs", -s0-U[1]),
                         ("T below Zs", -s0-T[1]), ("T outward along chord", dot(minus(T, Zs), minus(U, T)))):
        positive(f"2/4: {label}", value)
    n_E_minus = rotate((sigma_cs[0], -sigma_cs[1]), e)
    for point in (U, T):
        positive("4: lower chord beyond n_E_minus", dot(n_E_minus, point)-half)
    l0 = minus(r0, Zs)
    positive("4: l0 above Zs", l0[1])
    positive("4: l0 projection on f", dot(l0, f))
    positive("4: l0 wedge", dot(l0, J(f))*sigma_cs[0]-dot(l0, f)*sigma_cs[1])

    zeta = dot(e, T)-half
    positive("5: epsilon", eps)
    positive("5: zeta exceeds epsilon", zeta-eps)
    rho = 2*eps/(eps+zeta)
    step = scale(rho, minus(T, U))
    tangent_step = dot(J(e), step)
    kappa = tangent_step*tangent_step/(4*eps)
    Bc = (1+kappa)/(1+2*kappa)
    dc = (1-2*kappa)/(1+2*kappa)
    positive("5: kappa", kappa)
    positive("5: Bc in (0,1)", Bc)
    positive("5: Bc below one", 1-Bc)
    positive("5: dc", dc)
    ends = [U, plus(U, scale(Bc, step))]

    def f1(point):
        x = half-point[0]
        radicand = 1-x*x
        positive("5: chord square root", radicand)
        root = radicand.sqrt()
        return point[1]+root, step[1]+x*step[0]/root

    _, fprime0 = f1(ends[0])
    D1, fprime_Bc = f1(ends[1])
    positive("5: f1'(Bc)", fprime_Bc)
    positive("5: D1 above lower quoted bound", D1-I("-0.12040"))
    positive("5: D1 below upper quoted bound", I("-0.12039")-D1)
    positive("5: D1+a positive", D1+a)
    positive("5: D1+a below 0.005", I("0.005")-(D1+a))
    b_projection = dot(n, j)
    positive("5: n projection on j", b_projection)
    radial_gap = half-dot(n, N(D1))
    positive("5: Q1 radial gap", radial_gap)
    positive("5: Q1 endpoint square root", 1-radial_gap*radial_gap)
    root = (1-radial_gap*radial_gap).sqrt()
    qm = dot(J(n), N(D1))-root
    Q_prime = dot(J(n), j)-radial_gap*b_projection/root
    C = -Q_prime
    positive("5: qm positive", qm)
    positive("5: C=-Q1' positive", C)
    Y = plus(scale(half, n), scale(qm, J(n)))

    P = circle_intersection(U, N(D1))
    p1, p2 = minus(P, U), minus(P, N(D1))
    positive("6: negative p2.j", -dot(p2, j))
    positive("6: p2.j above -0.015", dot(p2, j)+I("0.015"))
    positive("6: negative p1.Delta", -dot(p1, step))
    Bg, Ag, Fg = (rotate(gamma_cs, vector) for vector in (B, A, f))
    denominator = det(p1, p2)
    lam, mu = det(Bg, p2)/denominator, det(p1, Bg)/denominator
    for label, value in (("lambda", lam), ("mu", mu), ("Fg.y", Fg[1]),
                         ("Ag.n", dot(Ag, n)), ("Ag.Jn", dot(Ag, J(n)))):
        positive(f"6: {label}", value)
    L0 = -dot(Bg, P)-dot(Fg, Z)+dot(Ag, Y)-half
    CA = C*dot(Ag, J(n))+mu*dot(p2, j)
    M0 = -lam*dot(p1, step)-Fg[1]*fprime0+CA*fprime_Bc*dc
    positive("6: L0 positive", L0)
    positive("6: L0 exceeds 5e-9", L0-I("0.000000005"))
    positive("5: qm exceeds quoted bound", qm-I("0.06160"))
    positive("6: C_A positive", CA)
    positive("6: M0 exceeds quoted bound", M0-I("0.00051"))

    # These are numerators after t = tan(h/2), with common positive d.
    d, cos_num, sin_num = Poly([1, 0, 1]), Poly([1, 0, -1]), Poly([0, 2])
    bn, an, fn = (rotate((cos_num, sin_num), vector) for vector in (B, A, f))
    whole("7: F.y positive", fn[1], 0, gamma_t)
    whole("7: A.n positive", dot(an, n), 0, gamma_t)
    whole("7: A.Jn positive", dot(an, J(n)), 0, gamma_t)
    la = dot(an, Y)-half*d
    lower_center = (I(half), D1)
    uf = half*d+dot(fn, lower_center)
    ub_base = dot(bn, P)-half*d
    lam_num, mu_num = det(bn, p2)/denominator, det(p1, bn)/denominator
    whole("6: lambda_h positive", lam_num, 0, gamma_t)
    whole("6: mu_h positive", mu_num, 0, gamma_t)
    whole("6: mu_h below 0.23", I("0.23")*d-mu_num, 0, gamma_t)
    whole("7: F_h center derivative negative", -dot(J(fn), lower_center), 0, gamma_t)
    whole("7: B_h P derivative positive", dot(J(bn), P), 0, gamma_t)
    whole("7: upper s_F below 0.007", I("0.007")*d-uf, 0, gamma_t)
    whole("7: B_h P - 1/2 below 0.0118", I("0.0118")*d-ub_base, 0, gamma_t)
    whole("8: lA exceeds 0.0017", la-I("0.0017")*d, 0, gamma_t)

    positive("7: s_B above -0.0003", I("0.0003")-eps)
    sb_upper = F("0.0118") + F("0.23")*F("0.015")*F("0.005")
    positive("7: s_B below 0.012", F("0.012")-sb_upper)
    positive("7: s_A below 0.019", F("0.019")-sb_upper-F("0.007"))
    positive("7: translation norm below 0.023", F("0.023")**2-F(4,3)*F("0.0193")**2)

    R = circle_intersection(N(b0), plus(scale(-half, w), scale(c0, k)))
    U_top = circle_intersection(N(-b0), plus(scale(-half, w), scale(Dc, k)))
    positive("7: R.x negative", -R[0])
    positive("7: R.x exceeds U.x", R[0]-U_top[0])
    positive("7: U.y positive", U_top[1])
    positive("7: R.y exceeds U.y", R[1]-U_top[1])
    positive("7: upper chord incompatible with original hexagon",
             -I("0.023")+U_top[1]*gamma_cs[0]+U_top[0]*gamma_cs[1]-half)
    whole("7: upper chord projection on full angle interval",
          U_top[1]*cos_num+U_top[0]*sin_num-(half+I("0.023"))*d, 0, gamma_t)

    sum_angle = rotate(sigma_cs, gamma_cs)
    positive("7: sigma+gamma below pi/2", sum_angle[0])
    positive("7: sin(sigma+gamma) below .14", I("0.14")-sum_angle[1])
    positive("7: new contact coordinates above -0.105", I("0.105")-I("0.14")/(2*r)-I("0.023"))

    for index, point in enumerate(ends):
        wy = reflect(w, point)
        positive("7: B_0 support tangential projection positive", dot(J(B), wy)-2*eps.sqrt())
        lb = dot(bn, wy)-half*d
        lb_eps = lb+eps*d
        zbound = dot(e, point)*cos_num-dot(J(e), point)*sin_num-(half-eps)*d
        if index == 0:
            # At h=0 both values are identically zero by e.U=1/2-eps.
            lb_eps.c[0] = I()
            zbound.c[0] = I()
        whole("8: lB >= -epsilon", lb_eps, 0, gamma_t, allow_zero=True)
        whole("8: rotated chord projection", zbound, 0, gamma_t, allow_zero=True)

    whole("8: coefficient of sA positive", cos_num/(2*r)-sin_num, 0, gamma_t)
    whole("8: coefficient of sB positive", cos_num/(2*r)+sin_num, 0, gamma_t)
    translation = I("0.0017")*(gamma_cs[0]/(2*r)-gamma_cs[1])-eps*(1/(2*r)+gamma_cs[1])
    positive("8: v.o exceeds epsilon", translation-eps)
    tau_t = tau_cs[1]/(1+tau_cs[0])
    # Divide the numerator by t after its exact zero at the origin.
    whole("8: s_u and s_v nonnegative", Poly([-2*D1, -1]), 0, tau_t.high)
    positive("8: s_u upper bound", I("0.016")-((1+4*a*a).sqrt()-1)/2)
    positive("8: tangent upper bound before recenter", I("0.095")-half*tau_cs[1]-D1*tau_cs[0])
    positive("8: tangent upper bound after recenter", I("0.115")-I("0.095")-I("0.016")/r)
    positive("8: a exceeds 0.115", a-I("0.115"))
    positive("8: -D1 exceeds 0.115", -D1-I("0.115"))
    return {"checks": {name: decimal_floor(value) for name, value in check.results.items()},
            "signed contact permutations": symmetry_table()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--epsilon", help="override epsilon for a negative control")
    args = parser.parse_args()
    data = json.loads(args.certificate.read_text(encoding="utf-8-sig"))["parameters"]
    if args.epsilon is not None:
        data["epsilon"] = args.epsilon
    try:
        print(json.dumps(verify(data), indent=2))
    except ValueError as error:
        parser.exit(1, f"Geometry verification failed: {error}\n")
