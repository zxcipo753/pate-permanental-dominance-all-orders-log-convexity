"""Exact checks for normalized Gaussian moments.

All modes run the complete checks, including mathematical negative controls.
The analytic arguments (domains, weak derivatives, integrals, convexity)
are given in the paper. These finite computations do not prove them.
"""
import argparse
import json
from dataclasses import dataclass
from itertools import product
from fractions import Fraction as F
from math import comb, factorial


class Rejected(Exception):
    """A discrepancy in an exact mathematical test."""


def require(condition, message):
    if not condition:
        raise Rejected(message)


def plus(a, b, sign=1):
    out = a.copy()
    for key, value in b.items():
        v = out.get(key, 0) + sign * value
        if v:
            out[key] = v
        else:
            out.pop(key, None)
    return out


def times(a, b):
    out = {}
    for x, u in a.items():
        for y, v in b.items():
            key = tuple(sorted(x + y))
            out[key] = out.get(key, 0) + u * v
    return {k: v for k, v in out.items() if v}


def partial(a, variable):
    out = {}
    for x, value in a.items():
        if variable in x:
            i = x.index(variable)
            out[x[:i] + x[i+1:]] = value * x.count(variable)
    return out


ONE = {(): 1}


class Expr:
    """A rational expression in commuting variables over the rationals."""
    def __init__(self, num, den=None):
        if isinstance(num, str):
            num = {(num,): 1}
        elif isinstance(num, (int, F)):
            num = {(): num} if num else {}
        self.num = num
        self.den = ONE if den is None else den
        require(bool(self.den), "identically zero symbolic denominator")

    def __add__(self, other):
        other = expr(other)
        if self.den == other.den:
            return Expr(plus(self.num, other.num), self.den)
        return Expr(plus(times(self.num, other.den),
                         times(self.den, other.num)), times(self.den, other.den))

    __radd__ = __add__

    def __neg__(self):
        return Expr({k: -c for k, c in self.num.items()}, self.den)

    def __sub__(self, other):
        return self + (-expr(other))

    def __rsub__(self, other):
        return expr(other) + (-self)

    def __mul__(self, other):
        other = expr(other)
        return Expr(times(self.num, other.num), times(self.den, other.den))

    __rmul__ = __mul__

    def __pow__(self, power):
        if power < 0:
            return Expr(self.den, self.num) ** (-power)
        out = Expr(1)
        for _ in range(power):
            out = out * self
        return out

    def diff(self, name):
        return Expr(plus(times(partial(self.num, name), self.den),
                         times(self.num, partial(self.den, name)), -1),
                    times(self.den, self.den))


def expr(x):
    return x if isinstance(x, Expr) else Expr(x)


def variables(names):
    return tuple(Expr(x) for x in names.split())


def equal(left, right, title):
    residual = (expr(left) - right).num
    if residual:
        m = min(residual, key=lambda t: (len(t), t))
        symbols = sorted(set(m))
        term = "*".join(x if m.count(x) == 1 else x+"^"+str(m.count(x))
                        for x in symbols) or "1"
        raise Rejected(title + " | cleared coefficient of " + term
                       + " differs by " + str(residual[m]))


class Audit:
    def __init__(self):
        self.labels = set()
        self.mutations = {}
        self.diagnostics = set()
        self.totals = {}

    def count(self, name, n=1):
        self.totals[name] = self.totals.get(name, 0) + n

    def reject(self, label, test, *args):
        require(label not in self.labels, "duplicate mutation " + label)
        self.labels.add(label)
        try:
            test(*args, label)
        except Rejected as exc:
            detail = str(exc)
            require(detail.startswith(label), "unrelated rejection " + detail)
            require(detail not in self.diagnostics, "duplicate diagnostic")
            self.diagnostics.add(detail)
            self.mutations["NC-%03d" % len(self.labels)] = detail
        else:
            raise Rejected("mutation survived " + label)

    def identity(self, name, actual, target, *changes):
        equal(actual, target, name)
        self.count("symbolic_identities")
        for mistake, mutant in changes:
            self.reject(name + " | " + mistake, equal, actual, mutant)

    def finish(self):
        expected = {
            "symbolic_identities": 69, "scalar_sign_certificates": 6,
            "rational_switch_points": 5850, "rank_one_intervals": 40,
            "pair_intervals": 30, "pair_integer_cross_checks": 12,
            "weighted_pair_intervals": 30, "inverse_shift_indices": 9,
            "cycle_flux_equalities": 180, "cycle_moments": 160,
            "cycle_centers": 120, "cycle_sphere_witnesses": 20,
            "padded_pair_centers": 144, "polynomial_families": 7,
            "derivative_levels": 57, "small_switch_points": 1911,
            "small_endpoint_pairs": 49, "boundary_separations": 2,
            "falling_terms": 80, "resolvent_matrices": 42,
            "complex_scalings": 1, "complex_resolvent_matrices": 3,
            "complex_euler_directions": 6, "formal_ode_samples": 729,
            "worked_enclosures": 2,
        }
        require(self.totals == expected, "incomplete positive test coverage")
        require(len(self.mutations) == len(self.diagnostics) == len(self.labels) == 138,
                "negative control coverage")
        require(set(self.mutations) ==
                {"NC-%03d" % k for k in range(1, len(self.labels)+1)},
                "control identifiers are not contiguous")
        return {"status": "PASS", "checks": self.totals,
                "negative_controls": len(self.mutations),
                "diagnostics": self.mutations}


def calculus(audit):
    check = audit.identity
    s, u, r = variables("s u r")
    x, y, g, v = variables("X Xbar g v")
    # Wirtinger variables are independent. The weighted adjoint contains
    # an arbitrary holomorphic logarithmic derivative.
    test = 1 + x*x*y + 2*x*y*y
    def adj(h):
        return -h.diff("X") + (y-s*(x+g))*h
    comm = adj(test).diff("Xbar")-adj(test.diff("Xbar"))
    check("adjoint commutator", comm, test,
          ("reverse adjoint sign", -test),
          ("lose the Gaussian term", 0),
          ("differentiate the log factor as antiholomorphic", (1-s)*test))
    p, q, z = variables("p q z")
    check("variance projection", 2*p*q-q*q, p*p-(q-p)**2,
          ("halve the cross term", p*q-q*q),
          ("omit the norm of the test", 2*p*q))
    check("transpose bound", p*p+q*q-2*p*q, (p-q)**2,
          ("reverse the transposed pairing", (p+q)**2))
    phi = u**-1
    def radial(h):
        return (u-s-1)*h-u*h.diff("u")
    check("inverse radial moment", radial(phi), 1-s*phi,
          ("omit the area derivative", 1-(s+1)*phi),
          ("replace inverse radius squared by radius squared", radial(u)))
    value, prime, second = variables("beta beta_u beta_uu")
    # A polynomial with arbitrary value and first two derivatives at u.
    B = value + (x*y-u)*prime + (x*y-u)**2*F(1,2)*second
    W = x*B
    DW = W.diff("Xbar")
    formal = W-DW.diff("X")+(y-(s+r)*x**-1)*DW
    def on_radius(h):
        # Substitute Xbar=u/X by clearing all Laurent powers of X.
        def transform(polynomial):
            answer = Expr(0)
            for key, coefficient in polynomial.items():
                term = Expr(coefficient)
                for var in key:
                    term *= (u*x**-1 if var == "Xbar" else Expr(var))
                answer += term
            return answer
        return transform(h.num)*transform(h.den)**-1
    check("radial gradient", on_radius(DW), x*x*prime,
          ("forget the outer coordinate", x*prime),
          ("take the holomorphic derivative", value+u*prime))
    base = value+(u-s-2-r)*prime-u*second
    check("weak residual equation", on_radius(formal), x*base,
          ("erase the remaining factors", x*(base+r*prime)),
          ("change the residual sign", x*(base+2*r*prime)),
          ("count only one product derivative", x*(base+prime)),
          ("lose the second derivative", x*(base+u*second)),
          ("drop the identity in the form", x*(base-value)))
    ell = -u*prime
    check("gamma differential identity", u*(base+r*prime),
          u*value-(u-s-1)*ell+u*(-prime-u*second),
          ("freeze the radius in the score derivative",
           u*value-(u-s-1)*ell-u*u*second),
          ("shift the gamma shape by one",
           u*value-(u-s-2)*ell+u*(-prime-u*second)))
    G0, Gp, trigamma = variables("gamma_0 gamma_u trigamma")
    G = G0+u*Gp
    # Differentiating (u-s-1) beta-u beta' in s, with gamma=-beta_s.
    check("shape derivative", -value-(u-s-1)*G+u*Gp+trigamma,
          trigamma-value-radial(G),
          ("delete the derivative of the shape coefficient",
           trigamma-(u-s-1)*G+u*Gp),
          ("change the trigamma sign", -value-(u-s-1)*G+u*Gp-trigamma))
    # Gamma kernel. Keep k as a formal indeterminate and insert its ODE.
    K, t = variables("k t")
    h = 1-v*K
    hprime = h.diff("v")+h.diff("k")*(K-v**-1)
    check("kernel ODE", -v*hprime, 1-(1+v)*h,
          ("omit the Gaussian integration boundary", -(1+v)*h),
          ("reverse the dilation derivative", (1+v)*h-1))
    kp = K-(u*t)**-1
    lhs = (1-t)*K+(u*(1-t)-s-1)*t*kp
    rhs = -(s+1)*t*kp+(1-t)*(kp+u*t*(kp+(u*t)**-2))
    check("gamma kernel divergence", lhs, rhs,
          ("differentiate weight of shape s only", rhs+t*kp),
          ("omit the pole in the second derivative", rhs-(1-t)*(u*t)**-1),
          ("drop differentiation of the factor t", rhs-(1-t)*kp))
    check("first kernel product", K+v*(K-v**-1), K-h,
          ("sign of the first log derivative", K+h))
    check("second kernel product", 2*v*K+v*v*(K-v**-1), v*(2*K-h),
          ("drop the product multiplicity", v*(K-h)),
          ("reverse the radial correction", v*(2*K+h)))
    # Regularized circular means. Strip the common power (z+p)^(s-2).
    check("slice Laplacian", 4*s*((z+p)+(s-1)*z),
          4*s*(p+s*z),
          ("drop the second chain-rule term", 4*s*(z+p)),
          ("use the real derivative factor", 2*s*(p+s*z)))
    check("covariance of opposite monotonicities",
          (p-q)*(x-y), p*x+q*y-p*y-q*x,
          ("pair only unlike samples", -p*y-q*x))


def scalar_estimates(audit):
    check = audit.identity
    a, b, s, u, r, x = variables("a b s u rho x")
    t, lam = variables("t lambda")
    # v=t^2. The denominator is cleared before comparing coefficients.
    d = 1+t*t+lam*t
    barrier = -t*(2*t+lam)*F(1,2)-(1+t*t)*d+d*d
    quadratic = lam*F(1,2)+(lam**2-1)*t+lam*t*t
    check("kernel comparison polynomial", barrier, t*quadratic,
          ("omit the square-root chain factor", t*quadratic-lam*t*F(1,2)),
          ("erase the constant in the kernel ODE", t*quadratic-d*d),
          ("use the opposite barrier orientation", -t*quadratic))
    check("discriminant after completing the square", 4*lam*quadratic,
          (2*lam*t+lam**2-1)**2+2*lam**2-(1-lam**2)**2,
          ("omit the linear coefficient square",
           (2*lam*t+lam**2-1)**2+2*lam**2))
    C = F(2,7)
    def barrier_sign(C0, msg):
        require(2*C0 > (1-C0)**2, msg+" | nonpositive discriminant margin")
    barrier_sign(C, "barrier")
    audit.reject("kernel barrier | substitute lambda squared one quarter",
                 barrier_sign, F(1,4))
    require(2*C-(1-C)**2 == F(3,49), "kernel discriminant value")
    check("kernel variance", (a-b)*r-a*a, a*(r-a)-r*b,
          ("lose the mean square", (a-b)*r),
          ("negate the derivative cost", a*(r-a)+r*b))
    check("beta second moment", 1-2*(s+1)*(s+2)**-1+(s+1)*(s+3)**-1,
          2*((s+2)*(s+3))**-1,
          ("omit the two factorial", ((s+2)*(s+3))**-1),
          ("multiply the means", (s+2)**-2))
    mean = (s+2)**-1
    moment2 = 2*((s+2)*(s+3))**-1
    lower = ((s+2)*(2+2*u*(s+3)**-1))**-1
    check("Cauchy bound for the lower kernel moment",
          mean**2*(2*mean+u*moment2)**-1, lower,
          ("forget the tilted mean", mean**2*(2+u*moment2)**-1),
          ("replace the second moment with the squared mean",
           mean**2*(2*mean+u*mean**2)**-1))
    check("gamma derivative reserve", (r-a)-(r-a-b)*F(1,2),
          (r-a+b)*F(1,2),
          ("drop the angular derivative contribution", (r-a)*F(1,2)),
          ("flip the integrated derivative", (r-a-b)*F(1,2)))
    check("small exponent denominator", 4*(s+2)-3*(1+s)**2,
          (1-s)*(3*s+5),
          ("replace the last factor with a constant", 5*(1-s)))
    # Exact inequalities used after separating the two ranges of a.
    def costs(C0, z, bounded, decaying, msg):
        require(C0*F(1,3) <= z < 1, msg+" | derivative not covered")
        require(C0 <= 4*(1-z)*bounded, msg+" | bounded correction fails")
        require(1 <= 16*(1-z)*decaying, msg+" | decaying correction fails")
    costs(C, F(1,10), F(1,12), F(1,12), "correction constants")
    audit.reject("coercivity | shrink the derivative allowance", costs,
                 C, F(1,12), F(1,12), F(1,12))
    audit.reject("finite radius | shrink the correction to one thirteenth",
                 costs, C, F(1,10), F(1,13), F(1,12))
    audit.reject("large radius | spend only one fifteenth on decay", costs,
                 C, F(1,10), F(1,12), F(1,15))
    check("large radius substitution", x*(1-x)*(1-r*x)-x*(1-x)**2,
          x*x*(1-x)*(1-r),
          ("replace the scaled variance by the unscaled one", 0))
    check("quadratic maximum", F(1,4)-x*(1-x), (x-F(1,2))**2,
          ("move the maximum to one third", (x-F(1,3))**2))
    audit.count("scalar_sign_certificates", 5)


def weak_form(audit):
    check = audit.identity
    a, b, s, u, g, r = variables("a b s u g r")
    h, x, y, z, t, w = variables("h x y z T w")
    # Real parts of the pairings in the residual energy identity. g=[w,w], x=E Re(r) beta,
    # y=E Re(r) ell beta and z=Re<bar(r) A,w>.
    check("self-adjoint substitution", s*h+x-s*(y-g)-z,
          s*h+(x-s*y)-(z-s*g),
          ("drop the residual energy", s*h+x-s*y-z),
          ("reverse the resolvent residual", s*h+x+s*y-s*g-z),
          ("subtract the energy twice", s*h+x-s*y-z+2*s*g))
    # p is the real pairing with qG. Its coefficient cancels by the
    # weak equation for the residual, independently of the value of q.
    p = Expr("p")
    check("multiplier cancellation", z+p-(s*g+p), z-s*g,
          ("subtract the weighted form without its source", z-s*g-p),
          ("double the source multiplier", z+p-s*g))
    check("gradient completion",
          t*(z*z+w*w)-x*w*z,
          t*(z-x*w*(2*t)**-1)**2+(t-x*x*(4*t)**-1)*w*w,
          ("double the derivative coupling", t*(z*z+w*w)-2*x*w*z),
          ("lose the radial derivative", t*(z*z+w*w)))
    check("source completion", p*p*(4*t)**-1-(p*w-t*w*w),
          (2*t*w-p)**2*(4*t)**-1,
          ("halve the penalty for the residual", p*p*(8*t)**-1-p*w+t*w*w),
          ("replace the optimum by the full source", (t*w-p)**2*t**-1))
    multiplier, ell = variables("q ell")
    objective = (1+multiplier*ell)**2*(s+multiplier)**-1
    slope = (1+multiplier*ell)*(2*s*ell-1+multiplier*ell)*(s+multiplier)**-2
    check("multiplier optimum", objective.diff("q"), slope,
          ("minimize only the numerator", 2*ell*(1+multiplier*ell)*(s+multiplier)**-1),
          ("omit the shift in the stationary point",
           (1+multiplier*ell)*(multiplier*ell-1)*(s+multiplier)**-2))
    mult = s*(a**-1-2)
    T = s+mult
    check("active multiplier", T, s*(1-a)*a**-1,
          ("use only added energy", mult),
          ("lose one copy of s in the multiplier", s*a**-1))
    relative = (T.diff("a")*(-b))**2*(4*u*T*T)**-1
    zeta = b**2*(4*u*a**2*(1-a)**2)**-1
    check("relative radial derivative", relative, zeta,
          ("forget the squared denominator factor", zeta*(1-a)**2),
          ("replace the derivative by the logarithmic-radius derivative", zeta*u*u))
    check("active source cost", s*(1+mult*a*s**-1)**2*(4*T*(1-z))**-1,
          a*(1-a)*(1-z)**-1,
          ("omit the multiplier in the source", s*(4*T*(1-z))**-1),
          ("replace the absolute-value bound by signed cancellation",
           s*(1-mult*a*s**-1)**2*(4*T*(1-z))**-1),
          ("remove the relative derivative cost", a*(1-a)))
    check("excess after the multiplier", a*(1-a)*zeta,
          b*b*(4*u*a*(1-a))**-1,
          ("misplace the power of the radius", b*b*(4*a*(1-a))**-1))
    check("inactive multiplier", a*(1-a)+(a-F(1,2))**2, F(1,4),
          ("extend the active formula across the corner", a*(1-a)))
    # Differentiate a generic affine radial numerator. The identity is
    # linear in its value and derivative, so these suffice at every point.
    e = x+y*u
    phi = e*(s*u)**-1
    check("radial integration with the score", (u-s-1)*phi-u*phi.diff("u"),
          ((1-s*u**-1)*e-y)*s**-1,
          ("ignore the derivative of the numerator", (1-s*u**-1)*e*s**-1),
          ("ignore the derivative of the inverse radius",
           ((1-(s+1)*u**-1)*e-y)*s**-1))
    e0 = a*(1-a)
    beta = (s+(u-s-1)*a+b)*(s*u)**-1
    # h is the scalar reserve denoted B in the proof.
    sgamma = beta-a*s**-1-h
    J = s*u*(beta*(1-a)-sgamma)-(u-s)*e0-b*e0.diff("a")
    reduced = a*a-(1-a)*b+s*u*h
    check("radial score cancellation", J, reduced,
          ("lose the exponent derivative of beta", reduced+s*u*sgamma),
          ("freeze the cost numerator", reduced+b*(1-2*a)),
          ("negate the kernel remainder", reduced-2*s*u*h))
    check("score after the kernel bound", a*a-(1-a)*b+(r-a+b)*F(1,2),
          r*F(1,2)+(a-F(1,2))*(a+b),
          ("charge the first derivative with the wrong sign",
           r*F(1,2)+(a-F(1,2))*(a-b)),
          ("replace the beta mass by one", F(1,2)+(a-F(1,2))*(a+b)))
    hinge = (a-F(1,2))**2
    check("hinge restoration", (a-F(1,2))*(a+b)-b*hinge.diff("a"),
          (a-F(1,2))*(a-b),
          ("discard the hinge derivative", (a-F(1,2))*(a+b)),
          ("replace the derivative by the hinge", (a-F(1,2))*(a+b)-b*hinge))
    check("high exponent square", 2*a*a-a, 2*(a-F(1,4))**2-F(1,8),
          ("keep only the positive square", 2*(a-F(1,4))**2))
    require(F(1,4)-F(1,8)-F(1,24) == F(1,12), "curvature constant")
    audit.count("scalar_sign_certificates")


def switch(audit):
    check = audit.identity
    s, u, rho, tau = variables("s u rho tau")
    near = rho*(12*tau)**-1
    far = rho*(12*u)**-1
    def D(h):
        return (s-u)*h+u*h.diff("u")
    check("inner correction", D(near), (s-u)*rho*(12*tau)**-1,
          ("extrapolate the outer derivative inward", (s-u-1)*near))
    check("outer correction", D(far), -rho*(1+(1-s)*u**-1)*F(1,12),
          ("omit the radial derivative", (s-u)*far),
          ("reverse the radial derivative", (s-u+1)*far))
    check("correction jump", (s-tau)*near-(s-tau-1)*near, near,
          ("exchange one-sided limits", -near))
    den = (s+2)*(4+4*u*(s+3)**-1)
    check("outer lower-envelope slope", (u*den**-1).diff("u"),
          4*(s+2)*den**-2,
          ("hold the linear denominator fixed", den**-1))
    check("outer loss slope", (-(1+(1-s)*u**-1)).diff("u"),
          (1-s)*u**-2,
          ("reverse branch monotonicity", (s-1)*u**-2))
    check("inner scaled slope", (den**-1+(s-u)*(12*tau*u)**-1).diff("u"),
          -4*(s+2)*(s+3)**-1*den**-2-s*(12*tau*u**2)**-1,
          ("drop the exponent-dependent slope", -4*(s+2)*(s+3)**-1*den**-2))
    t = (s+2)*(s+1)**-1
    check("matching radius", s*(s+1)**-1*(12*t)**-1,
          s*(12*(s+2))**-1,
          ("freeze the matching radius at two", s*(24*(s+1))**-1))
    delta = t*((s+2)*(4+4*t*(s+3)**-1))**-1-(1+(1-s)*t**-1)*F(1,12)
    numer = s**4+4*s**3-5*s+3
    clear = 12*(s+2)*(s**2+5*s+5)
    check("right-hand switch polynomial", delta*clear, numer,
          ("erase the fourth degree term", 4*s**3-5*s+3),
          ("use the left limit", numer+clear*(12*t)**-1),
          ("replace the shape-three shift by shape two",
           (t*((s+2)*(4+4*t*(s+2)**-1))**-1-(1+(1-s)*t**-1)*F(1,12))*clear))
    check("switch positivity", numer, (2*s-1)**2*(s+1)+s**4+2*(1-s),
          ("change the tangent point", (2*s-2)**2*(s+1)+s**4+2*(1-s)),
          ("drop the endpoint reserve", (2*s-1)**2*(s+1)+2*(1-s)))
    # A separate direct arithmetic check of both pieces, including the
    # endpoint one and exponents on either side of the switch.
    for i in range(1, 151):
        f = F(i, 50)
        mass = f*(f+1)**-1
        cutoff = (f+2)*(f+1)**-1
        for j in range(1, 40):
            radius = cutoff*F(j, 20)
            cost = mass*(12*max(radius, cutoff))**-1
            correction = (f-radius-int(radius >= cutoff))*cost
            if f <= 1:
                margin = mass*radius*((f+2)*(4+4*radius*(f+3)**-1))**-1
                require(correction+margin > 0, "small exponent radial margin")
                if f < 1:
                    require(correction+margin >= f*f*formal_coefficient(f),
                            "formal radial margin below one")
                    retained = F(7,12)*mass**2+(1-2*mass)*margin
                    require(correction+retained > f*f*coefficient(f),
                            "uniform radial margin below one")
                    audit.count("small_switch_points")
            if f >= 1:
                require(correction+mass*F(1,2)-F(1,8) >= f*f*coefficient(f) >= F(1,12),
                        "large exponent radial margin")
            audit.count("rational_switch_points")


def coefficient(exponent):
    """Uniform coefficient in the positive-ray curvature estimate."""
    exponent = F(exponent)
    require(exponent > 0, "positive exponent required")
    return (4*(1+exponent+exponent**2))**-1


def formal_coefficient(s):
    """The weaker piecewise coefficient in the Lean specifications."""
    s = F(s)
    require(s > 0, "positive exponent required")
    if s >= 1:
        return (12*s*s)**-1
    rho, tau = s*(1+s)**-1, (s+2)*(s+1)**-1
    delta = (s**4+4*s**3-5*s+3)*(12*(s+2)*(s*s+5*s+5))**-1
    return rho*s**-2*min(s*(12*tau)**-1, delta)


def trigamma_bounds(x, n=256):
    """Decreasing positive series. Integrate the omitted tail."""
    x = F(x)
    total = sum((x+j)**-2 for j in range(n))
    low = total+(x+n)**-1
    return low, low+(x+n)**-2


def pair_bounds(s, q, x=1, y=1):
    """A covariance pair with squared correlation q and weights x,y."""
    s, q, x, y = F(s), F(q), F(x), F(y)
    bound = s if x == y == 1 else (s+1)*max(x, y)
    n = 72+6*((bound.numerator+bound.denominator-1)//bound.denominator)
    g0, g1, g2 = F(1), F(0), F(0)
    a0, a1, a2 = g0, g1, g2
    sx = sy = F(1)
    for j in range(1, n+1):
        w = q*F(1, j*j)
        v, p = s*x+j, s*y+j
        u = x*p+y*v
        a0, a1, a2 = (w*v*p*a0, w*(v*p*a1+u*a0),
                      w*(v*p*a2+u*a1+x*y*a0))
        g0 += a0
        g1 += a1
        g2 += a2
        sx += a0*s*x*v**-1
        sy += a0*s*y*p**-1
    ratio = q*(1+(s+1)*x*F(1,n+1))*(1+(s+1)*y*F(1,n+1))
    require(0 < ratio < 1, "pair geometric envelope")
    error = (a0+a1+a2)*ratio*(1-ratio)**-1
    lower = 2*g2*(g0+error)**-1-((g1+error)*g0**-1)**2
    deficits = []
    for shift in (sx, sy):
        dlo = 1-(shift+error)*((1-q)*g0)**-1
        dhi = 1-shift*((1-q)*(g0+error))**-1
        require(0 < dlo <= dhi < 1, "pair inverse moment interval")
        require(all(isinstance(z, F) for z in (lower, dlo, dhi, error)),
                "pair arithmetic type")
        deficits.append((dlo, dhi))
    upper = 2*(g2+error)*g0**-1-(g1*(g0+error)**-1)**2
    require(isinstance(upper, F) and lower <= upper, "pair curvature interval")
    return lower, deficits, g0, error, upper


def inverse_shift(audit):
    """Check the rising-factorial ratio in the inverse moment numerator."""
    s, j = variables("s j")
    ratio = s*(s+j)**-1
    step = (s+j)*(s+j+1)**-1
    audit.identity("pair inverse moment shift", ratio*step, s*(s+j+1)**-1,
                   ("use the forward shape instead of the inverse shift",
                    ratio**-1*step))

    def rising(x, n):
        value = Expr(1)
        for k in range(n):
            value *= x+k
        return value

    # Start at r_0 = 1. Compare the iterated recurrence with the closed
    # form, then check the latter against two independent finite products.
    r = Expr(1)
    for n in range(9):
        if n:
            r *= (s+n-1)*(s+n)**-1
        closed = s*(s+n)**-1
        equal(r, closed, "inverse shift recurrence at j=" + str(n))
        equal(rising(1+s, n)*closed, rising(s, n),
              "inverse shift products at j=" + str(n))
        audit.count("inverse_shift_indices")


def real_cases(audit):
    v, h, a, b, c, q = variables("v h a b c q")
    recurrence = q*(v+h)**2*(a+b*h+c*h*h)
    for _ in range(2):
        recurrence = recurrence.diff("h")
    formula = 2*q*(a+2*v*b+v*v*c+3*(b+2*v*c)*h+6*c*h*h)
    audit.identity("pair Taylor recurrence", recurrence, formula,
                   ("suppress the cross derivative", formula-4*q*v*b),
                   ("interpret the second coefficient as the derivative", formula*F(1,2)))
    inverse_shift(audit)
    powers = (F(1,20), F(1,3), F(3,4), F(1), F(5,4), F(2),
              F(7,2), F(11), F(73,4), F(36))
    for s in powers:
        lo, hi = trigamma_bounds(1+s)
        require(lo > 0 and lo < hi, "trigamma enclosure")
        for m in (2, 7, 8, 9):
            high_shape, _ = trigamma_bounds(1+m*s)
            curvature = m*m*high_shape-m*hi
            price = (m-1)*coefficient(s)
            require(curvature > price, "rank-one curvature bound")
            audit.count("rank_one_intervals")
        for q in (F(1,9), F(1,4), F(4,9)):
            lower, deficits, g0, error, _ = pair_bounds(s, q)
            require(deficits[0] == deficits[1], "symmetric inverse shifts")
            dlo, dhi = deficits[0]
            price = 2*dhi*coefficient(s)
            require(lower > price, "pair curvature lower bound")
            audit.count("pair_intervals")
            if s.denominator == 1:
                n = s.numerator
                exact = sum(comb(n, j)**2*q**j for j in range(n+1))
                factor = (1-q)**(2*n+1)
                require(g0*factor <= exact <= (g0+error)*factor,
                        "pair angular sum versus exact binomial value")
                inverse = sum(comb(n-1, j)*comb(n, j)*q**j for j in range(n))
                require(dlo <= 1-inverse*exact**-1 <= dhi,
                        "pair inverse shift versus binomial value")
                audit.count("pair_integer_cross_checks")


    for s in (F(1,5), F(7,8), F(1), F(11,4), F(6)):
        for q in (F(1,9), F(4,9)):
            for x,y in ((F(1,3), F(2)), (F(3), F(5,4)), (F(1), F(1,4))):
                lower, deficits, _, _, upper = pair_bounds(s, q, x, y)
                price = sum(alpha**2*coefficient(s*alpha)*high
                            for alpha, (_, high) in zip((x, y), deficits))
                require(lower > price, "unequal exponents on a fixed ray")
                if (s,q,x,y) == (F(7,8), F(4,9), F(1,3), F(2)):
                    require(F(248,1000) < lower <= upper < F(249,1000)
                            and 0 < price < F(28,1000), "mixed ray enclosure")
                    audit.count("worked_enclosures")
                audit.count("weighted_pair_intervals")


def product_matrix(left, right):
    cols = tuple(zip(*right))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols]
            for row in left]


def traces(matrix, orders):
    power = matrix
    out = {}
    for m in range(1, max(orders)+1):
        if m > 1:
            power = product_matrix(power, matrix)
        if m in orders:
            out[m] = sum(row[i] for i, row in enumerate(power))
    return out


def flow(k, ell):
    # For m >= 3, extract from the repeated Gram with diagonal 5 and edge modulus 2.
    def entry(i, j):
        n = i+j+ell
        if n > k:
            return 0
        return comb(k, n)*comb(n, i)*2**n*5**(k-n)
    return [[entry(i, j) for j in range(k-ell+1)] for i in range(k-ell+1)]


def expansion(k, ell):
    # Expand the product of powers of 2*z_i + phase_i*z_(i+1).
    return [[comb(k, j)*comb(k, j-ell)*2**(2*k-2*j+ell)
             * factorial(k+i-j) for j in range(ell, k+1)]
            for i in range(ell, k+1)]


def cosine_list(c, k):
    values = [F(1), F(c)]
    while len(values) <= k:
        values.append(2*c*values[-1]-values[-2])
    return values


def cycle_cases(audit):
    orders = (7, 8, 9, 10, 12)
    phases = (F(-1), F(0), F(3,5), F(1))
    data = {(m, phase): [] for m in orders for phase in phases}
    for k in range(8):
        pieces = {m: [] for m in orders}
        for ell in range(k+1):
            left = traces(flow(k, ell), orders)
            right = traces(expansion(k, ell), orders)
            for m in orders:
                require(left[m]*factorial(k)**m == right[m],
                        "cycle coefficient at flux " + str((k, ell, m)))
                pieces[m].append(left[m])
                audit.count("cycle_flux_equalities")
        for m in orders:
            for phase in phases:
                cs = cosine_list(phase, k)
                terms = pieces[m]
                value = terms[0]+2*sum(cs[l]*terms[l] for l in range(1, k+1))
                require(value > 0, "positive definite cycle moment")
                data[m, phase].append(value)
                audit.count("cycle_moments")
                if m == 8 and phase == F(3,5) and k == 3:
                    audit.reject("cycle | suppress the reverse winding",
                                 equal, value, terms[0]+sum(
                                     cs[l]*terms[l] for l in range(1, k+1)))
                    audit.reject("cycle | replace powers of the phase by powers of its cosine",
                                 equal, value, terms[0]+2*sum(
                                     phase**l*terms[l] for l in range(1, k+1)))
                    audit.reject("cycle | remove flux two",
                                 equal, value, value-2*cs[2]*terms[2])
    for (m, phase), vals in data.items():
        require(vals[0] == 1, "cycle zeroth normalization")
        for k in range(1, len(vals)-1):
            require(vals[k-1]*vals[k+1] > vals[k]**2, "cycle strict center")
            audit.count("cycle_centers")
        # For a negative closing edge use z_j=((12+5i)/13)^j.
        if phase == -1:
            cos_step = F(12,13)
            trial = (5+4*cos_step)**(m-1)*(5-4*cosine_list(cos_step,m-1)[-1])
        else:
            trial = 9**(m-1)*(5+4*phase)
        require(trial*vals[1] > vals[2], "cycle sphere ratio witness")
        audit.count("cycle_sphere_witnesses")
        if phase == -1 and m == 7:
            require(vals[1:3] == [195609,121627573705], "negative closing edge fixture")
            audit.reject("sphere | constant phase on the negative seven-cycle gives 531441 times 195609 below 121627573705",
                         require, 9**6*vals[1] >= vals[2])


def padded_pairs(audit):
    # A pair with independent unit factors realizes all these centers
    # in each full order at least two. Compute up through index 37.
    for q in (F(1,16), F(1,4), F(9,25), F(49,64)):
        vals = [sum(comb(k,j)**2*q**j for j in range(k+1)) for k in range(38)]
        for k in range(1, 37):
            require(vals[k]**2 < vals[k-1]*vals[k+1], "padded pair center")
            audit.count("padded_pair_centers")


# Gaussian integers, stored as two ordinary integers.
ZERO = (0, 0)
UNIT = (1, 0)
IUNIT = (0, 1)


def gadd(x, y):
    return x[0]+y[0], x[1]+y[1]


def gmul(x, y):
    return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def gconj(x):
    return x[0], -x[1]


def gscale(k, x):
    return k*x[0], k*x[1]


def gnorm(x):
    return x[0]**2+x[1]**2


def gram_permanent(rows):
    """Ryser inclusion-exclusion without polynomial expansions."""
    n = len(rows)
    matrix = []
    for left in rows:
        line = []
        for right in rows:
            val = ZERO
            for j in left.keys() & right.keys():
                val = gadd(val, gmul(left[j], gconj(right[j])))
            line.append(val)
        matrix.append(line)
    total = ZERO
    for mask in range(1 << n):
        indices = [j for j in range(n) if (mask >> j) & 1]
        term = UNIT
        for line in matrix:
            val = ZERO
            for j in indices:
                val = gadd(val, line[j])
            term = gmul(term, val)
        total = gadd(total, gscale((-1)**(n-len(indices)), term))
    return total


def forms(rows, d):
    poly = {(0,)*d: UNIT}
    for row in rows:
        new = {}
        for alpha, z in poly.items():
            for i, coeff in row.items():
                mon = alpha[:i]+(alpha[i]+1,)+alpha[i+1:]
                new[mon] = gadd(new.get(mon, ZERO), gmul(z, coeff))
        poly = {a: c for a, c in new.items() if c != ZERO}
    return poly


def mfact(alpha):
    result = 1
    for v in alpha:
        result *= factorial(v)
    return result


def squared(poly):
    return sum(gnorm(z)*mfact(alpha) for alpha, z in poly.items())


def splits(alpha):
    if not alpha:
        yield (), ()
        return
    for first, second in splits(alpha[1:]):
        for i in range(alpha[0]+1):
            yield (i,)+first, (alpha[0]-i,)+second


def derivative_levels(poly, m):
    """Compute both traces of C_j^* C_j with square roots cancelled."""
    columns = [{} for _ in range(m+1)]
    weights = {}
    for nu, coeff in poly.items():
        z = gscale(mfact(nu), coeff)
        for alpha, beta in splits(nu):
            columns[sum(beta)].setdefault(beta, []).append((alpha, z))
            for k in (alpha, beta):
                if k not in weights:
                    weights[k] = mfact(k)
    for level in columns:
        gram = {}
        for beta, entries in level.items():
            # Accumulate the upper triangle of the row Gram. Retain the
            # common row factorials until taking the squared modulus.
            for i, (alpha, z) in enumerate(entries):
                az = (z[0]//weights[beta], -z[1]//weights[beta])
                require(gscale(weights[beta], az) == gconj(z),
                        "column factorial is not an exact divisor")
                for other, y in entries[i:]:
                    if other < alpha:
                        key, term = (other, alpha), gconj(gmul(az, y))
                    else:
                        key, term = (alpha, other), gmul(az, y)
                    gram[key] = gadd(gram.get(key, ZERO), term)
        trace = 0
        norm = F(0)
        for (alpha, other), z in gram.items():
            if alpha == other:
                require(not z[1] and not z[0] % weights[alpha], "diagonal normalization")
                trace += z[0]//weights[alpha]
            norm += F((1+int(alpha != other))*gnorm(z),
                      weights[alpha]*weights[other])
        yield trace, norm


def polynomial_cases(audit):
    require(gram_permanent([]) == UNIT, "empty permanent")
    zero_case = [{0: UNIT}, {}]
    require(gram_permanent(zero_case) == ZERO and forms(zero_case, 2) == {},
            "zero-vector case")
    dense = [{0: UNIT}, {0: UNIT, 1: UNIT}, {0: UNIT, 1: IUNIT}]
    require([squared(forms(dense*k, 2)) for k in range(1, 6)] ==
            [12, 2784, 2747520, 7111618560, 38083239936000],
            "binary norm fixture")
    cases = [("diagonal", 8, [{i: UNIT} for i in range(8)]),
             ("parallel", 1, [{0: UNIT} for i in range(8)]),
             ("binary", 2, dense),
             ("singular", 3, dense+[{1: (1, -1), 2: UNIT}, {2: IUNIT}]*2)]
    for m in (7, 8, 9):
        # The first m-4 rows are coordinate vectors and the final four
        # form a triangular extension. Each new coordinate has pivot 2.
        h = m-4
        rows = [{i: UNIT} for i in range(h)]
        for j in range(4):
            rows.append({h+j: (2, 0), j % h: IUNIT if j == 0 else UNIT,
                         (j+1) % h: (1, -1) if j == 1 else UNIT})
        cases.append(("triangular "+str(m), m, rows))
    for label, d, rows in cases:
        m = len(rows)
        poly = forms(rows, d)
        P = squared(poly)
        total = squared(forms(rows*2, d))
        require(gram_permanent(rows) == (P, 0), label+" norm versus permanent")
        contributions = []
        for j, (trace, norm) in enumerate(derivative_levels(poly, m)):
            require(trace == P*comb(m, j), label+" trace normalization")
            require(norm >= P**2*comb(m, j), label+" derivative trace square")
            contributions.append(norm)
            audit.count("derivative_levels")
        require(contributions == contributions[::-1], label+" complementary contractions")
        require(sum(contributions) == total, label+" adjoint expansion")
        require((total == 2**m*P**2) == (label == "diagonal"),
                label+" strict square case")
        if label == "triangular 8":
            audit.reject("degree three | remove one support contraction",
                         equal, total, sum(contributions)-contributions[3])
            audit.reject("degree three | use its binomial lower bound as equality",
                         equal, contributions[3], comb(8, 3)*P**2)
            audit.reject("first center | replace repeated factorial by the order factorial",
                         equal, F(total, 2**m), F(total, factorial(m)))
        audit.count("polynomial_families")


def small_exponents(audit):
    """Endpoint minima and the conversion from a radial to a ray bound."""
    check = audit.identity
    s, u, a, b, r, t, x = variables("s u a b rho t alpha")
    half = F(1, 2)
    tau = (s+2)*(s+1)**-1
    rho = s*(s+1)**-1
    check("retained positive term", r*half+(a-half)*(a+b),
          a*(a+b)+(r-a-b)*half,
          ("remove the mixed product", a*a+(r-a-b)*half))
    # c/(2 rho) >= A u/(u+h). Here h=s+3, A=h/(4(s+2)).
    h = s+3
    A = h*(4*(s+2))**-1
    def base(v):
        return A*v*(v+h)**-1
    def inner(v):
        return base(v)+(s-v)*(12*tau)**-1
    def outer(v):
        return base(v)-(1+(1-s)*v**-1)*F(1,12)
    left = s*(12*tau)**-1
    delta = (s**4+4*s**3-5*s+3)*(12*(s+2)*(s*s+5*s+5))**-1
    check("inner concavity", base(u).diff("u").diff("u"),
          -2*A*h*(u+h)**-3, ("reverse curvature", 2*A*h*(u+h)**-3))
    # The factored gaps are nonnegative on their respective intervals.
    v = Expr("v")
    check("inner chord gap", base(u)-u*base(v)*v**-1,
          A*u*(v-u)*((u+h)*(v+h))**-1,
          ("reverse the order of the radii", A*u*(u-v)*((u+h)*(v+h))**-1))
    gap = (u-v)*(A*h*((u+h)*(v+h))**-1+(1-s)*(12*u*v)**-1)
    check("outer increasing difference", outer(u)-outer(v), gap,
          ("erase the varying correction", base(u)-base(v)))
    check("inner left endpoint", inner(Expr(0)), left,
          ("zero left endpoint", 0))
    check("inner right endpoint", inner(tau), delta+(12*tau)**-1,
          ("use the smaller exterior value", delta))
    check("limiting coefficient branch", rho*left*s**-2, (12*(s+2))**-1,
          ("carry an extra inverse exponent", (12*s*(s+2))**-1))
    # Near zero the second branch is larger. At zero its unscaled
    # value is 1/40, whereas the first branch vanishes.
    require(F(3,12*2*5) == F(1,40) and F(1,12*2) == F(1,24),
            "limits at the origin")
    require(formal_coefficient(F(1,1000)) == F(1000,12*2001),
            "small branch at one thousandth")
    k = Expr("C")
    check("ray coefficient conversion", x*t**-1*(t*x)*k, x**2*k,
          ("retain a single weight", x*k))
    check("large ray coefficient", x**2*(12*(t*x)**2)**-1,
          (12*t*t)**-1, ("keep an extra weight squared", x**2*(12*t*t)**-1))
    for j in range(1, 50):
        p = F(j,50)
        mass, cut = p*(p+1)**-1, (p+2)*(p+1)**-1
        right = (p+3)*(4*(p*p+5*p+5))**-1-(3+p-p*p)*(12*(p+2))**-1
        end = p*(12*cut)**-1
        require(right > 0 and end > 0, "positive endpoint margins")
        require(p*p*formal_coefficient(p) == mass*min(right, end), "endpoint minimum")
        audit.count("small_endpoint_pairs")
    audit.reject("small exponent | use the large coefficient at the origin",
                 equal, formal_coefficient(F(1,100)), F(10000,12))


def uniform_margin(audit):
    exponent, mass, root = variables("s rho x")
    half = F(1,2)
    budget = mass**2*(1-root)*(1-root**2)+half*mass*root**2
    split = mass**2*(1-root+root**3)+(half-mass)*mass*root**2
    audit.identity("radial compensation", budget, split,
                   ("omit the cubic term", split-mass**2*root**3))
    ratio = exponent*(1+exponent)**-1
    switch_radius = (2+exponent)*(1+exponent)**-1
    shape = exponent**2+5*exponent+5
    endpoint = (ratio*F(1,4)+(half-ratio)*(exponent+3)*(2*shape)**-1
                -(1+(1-exponent)*switch_radius**-1)*F(1,12))
    numerator = exponent**5+8*exponent**4+19*exponent**3+10*exponent**2-8*exponent+3
    audit.identity("uniform switch", endpoint*12*(exponent+1)*(exponent+2)*shape,
                   numerator, ("reverse the linear sign", numerator+16*exponent))
    audit.identity("small coefficient", 4*(1+exponent+exponent**2)-3*(1+exponent)**2,
                   (1-exponent)**2, ("move the double zero", (1+exponent)**2))
    audit.identity("large coefficient", (10*mass-3)*(1-mass+mass**2)-6*mass**2,
                   (2*mass-1)*(5*mass**2-7*mass+3),
                   ("shift the endpoint", (mass-1)*(5*mass**2-7*mass+3)))
    audit.identity("uniform change of variables", ratio**2*(1-ratio+ratio**2)**-1,
                   exponent**2*(1+exponent+exponent**2)**-1,
                   ("omit the linear term", exponent**2*(1+exponent**2)**-1))


def euler_transform(audit):
    """Transform the rising series equation to the falling one."""
    a, b, q, g, gp, gpp = variables("a b q G Gp Gpp")
    h, v = 1+a+b, 1-q
    # Divide Q, Q', Q'' by the common prefactor (1-q)^h.
    f1 = gp-h*g*v**-1
    f2 = gpp-2*h*gp*v**-1+h*(h-1)*g*v**-2
    rising = q*v*gpp+(1-(3+a+b)*q)*gp-(1+a)*(1+b)*g
    falling = q*v*f2+(1+(a+b-1)*q)*f1-a*b*g
    audit.identity("Euler transformation of the pair equation", falling, rising,
                   ("discard the second product derivative", rising+2*q*h*gp),
                   ("reverse the exponent shift", rising+2*q*gp))
    j, s = variables("j s")
    audit.identity("falling coefficient recurrence",
                   j*(j-1)-(a+b-1)*j+a*b, (j-a)*(j-b),
                   ("use rising binomials", (j+a)*(j+b)))
    audit.identity("inverse shift and falling deficit", 1-(s-j)*s**-1, j*s**-1,
                   ("postpone the shift by one", (j-1)*s**-1))


def boundary_cases(audit):
    """Both failures of a uniform inverse-square estimate."""
    euler_transform(audit)
    s = F(1,10)
    deficit = 2*(1-s*(2*s)**-1)
    lo, hi = trigamma_bounds(1+2*s)
    lo1, hi1 = trigamma_bounds(1+s)
    lower, upper = 4*lo-2*hi1, 4*hi-2*lo1
    old = deficit*(12*s*s)**-1
    require(deficit == 1 and coefficient(s)*deficit < lower <= upper < 8
            and 8 < old == F(25,3), "coincident pair separation")
    audit.reject("coincident pair | extend inverse square to one tenth",
                 require, upper >= old)
    audit.reject("coincident pair | count each deficit as one", equal, deficit, 2)
    audit.count("boundary_separations")

    s, q = F(1,100), F(1,2)
    cap = 1+s*s*q*(1-q)**-1
    curvature_cap = 4*q*(1-q)**-1
    floor = q*(6*s*cap)**-1
    require(curvature_cap == 4 < floor == F(250000,30003),
            "full rank rational separation")
    # Direct falling coefficients and their first two derivatives.
    b, bp, bpp, shifted = F(1), F(0), F(0), F(1)
    moment, deficit_num = F(1), F(0)
    for j in range(1, 81):
        k = F(1,j)
        v = s-j+1
        b, bp, bpp = k*v*b, k*(b+v*bp), k*(2*bp+v*bpp)
        shifted *= k*(s-j)
        require(s*shifted == (s-j)*b, "falling inverse shift")
        require(abs(b) <= s*k and abs(bp) <= 1 and abs(bpp) <= j-1,
                "falling coefficient bounds")
        require(abs(2*(bp*bp+b*bpp)) <= 4, "square derivative bound")
        moment += b*b*q**j
        deficit_num += (b*b-b*shifted)*q**j
        require(1 <= moment <= cap and deficit_num >= s*q,
                "partial falling sums")
        audit.count("falling_terms")
    # Independently enclose the actual curvature and deficits by the
    # positive rising series, including its infinite tails.
    lower, deficits, _, _, upper = pair_bounds(s, q)
    dlo, dhi = deficits[0]
    require(deficits[0] == deficits[1] and 2*coefficient(s)*dhi < lower
            and lower <= upper <= curvature_cap < floor <= dlo*(6*s*s)**-1,
            "full rank pair interval separation")
    require(F(1153,1000) < lower <= upper < F(1154,1000)
            and F(68,10000) < dlo <= dhi < F(69,10000), "full rank enclosure")
    audit.count("worked_enclosures")
    audit.reject("full rank pair | extend inverse square to one hundredth",
                 require, upper >= dlo*(6*s*s)**-1)
    audit.reject("full rank pair | remove the inverse shift from the lower bound",
                 equal, floor, q*(6*cap)**-1)
    audit.count("boundary_separations")


def eye(m):
    return [[int(i == j) for j in range(m)] for i in range(m)]


def inverse(matrix):
    """Gauss-Jordan elimination for real positive definite matrices."""
    m = len(matrix)
    unit = eye(m)
    table = [list(map(F, x+y)) for x, y in zip(matrix, unit)]
    for i in range(m):
        pivot = table[i][i]
        require(pivot > 0, "positive pivot in precision matrix")
        table[i] = [v*pivot**-1 for v in table[i]]
        for j in range(m):
            if i != j:
                c = table[j][i]
                table[j] = [x-c*y for x, y in zip(table[j], table[i])]
    result = [row[m:] for row in table]
    require(product_matrix(matrix, result) == unit, "inverse matrix product")
    return result


def shift(matrix, a):
    return [[x+(a if i == j else 0) for j, x in enumerate(row)]
            for i, row in enumerate(matrix)]


def column_sum(N, i):
    return sum(row[i] for row in N)


def contraction(N, h):
    return sum(column_sum(N, i)*x for i, x in enumerate(h))


def euler_entry(H, N, h, i, j):
    """Entry j of -H N E_ii h, for comparison with differentiation."""
    return -sum(H[j][k]*N[k][i] for k in range(len(N)))*h[i]


@dataclass(frozen=True)
class Dual:
    """u + v epsilon, with Gaussian rational coefficients and epsilon^2 = 0."""
    value: tuple
    tangent: tuple = (F(0), F(0))

    def __add__(self, other):
        other = dual(other)
        return Dual(gadd(self.value, other.value),
                    gadd(self.tangent, other.tangent))

    __radd__ = __add__

    def __neg__(self):
        return Dual(gscale(-1, self.value), gscale(-1, self.tangent))

    def __sub__(self, other):
        return self + (-dual(other))

    def __mul__(self, other):
        other = dual(other)
        return Dual(gmul(self.value, other.value),
                    gadd(gmul(self.tangent, other.value),
                         gmul(self.value, other.tangent)))

    __rmul__ = __mul__

    def reciprocal(self):
        require(self.value != ZERO, "zero constant term in dual reciprocal")
        inv = gscale(F(gnorm(self.value))**-1, gconj(self.value))
        return Dual(inv, gscale(-1, gmul(gmul(inv, inv), self.tangent)))


def dual(x):
    return x if isinstance(x, Dual) else Dual((F(x), F(0)))


def dual_inverse(matrix):
    # The perturbed matrix need not be Hermitian. Use all four entries.
    (p, q), (r, s) = matrix
    scale = (p*s-q*r).reciprocal()
    result = [[s*scale, -q*scale], [-r*scale, p*scale]]
    unit = [list(map(dual, row)) for row in eye(2)]
    require(product_matrix(matrix, result) == unit, "complex dual inverse product")
    return result


def from_block(matrix):
    """Read the complex entries from the two left blocks of a real matrix."""
    m = len(matrix)//2
    return [[Dual((F(matrix[i][j]), F(matrix[i+m][j]))) for j in range(m)]
            for i in range(m)]


def complex_scaling(audit):
    # Realify a Hermitian matrix with off-diagonal entry (3+4i)/10.
    def block(re, im):
        return [x+[-v for v in y] for x, y in zip(re, im)] + [
            y+x for x, y in zip(re, im)]
    def transpose(mat):
        return [list(v) for v in zip(*mat)]
    def sandwich(left, mid, right):
        return product_matrix(product_matrix(left, mid), right)
    x, y = F(3,10), F(4,10)
    M = block([[1, x], [x, 1]], [[0, y], [-y, 0]])
    Z = block([[1, 0], [0, 3]], [[2, 0], [0, -1]])
    Zinv = block([[F(1,5), 0], [0, F(3,10)]], [[F(-2,5), 0], [0, F(1,10)]])
    require(product_matrix(Z, Zinv) == eye(4), "complex coordinate inverse")
    prec = inverse(M)
    N = sandwich(transpose(Z), prec, Z)
    require(inverse(N) == sandwich(Zinv, M, transpose(Zinv)),
            "complex covariance under output scaling")
    # Apply the real matrix to (1,1,0,0)^T. The two imaginary parts
    # have opposite signs. Swapping Z and its adjoint changes the sum.
    total = lambda mat: sum(row[0]+row[1] for row in mat[:2])
    wrong = sandwich(Z, prec, transpose(Z))
    require(N[0][3] != 0 and total(N) != total(wrong), "nonreal scaling fixture")
    audit.reject("complex scaling | interchange the two diagonal factors",
                 equal, total(N), total(wrong))
    audit.count("complex_scalings")
    diagonal = from_block(Z)
    return [diagonal[i][i] for i in range(2)], from_block(prec), N


def complex_euler(audit, z, precision, block_N):
    """Differentiate directly, using real block inverses for the base values."""
    m = len(z)
    N = from_block(block_N)
    zbar = [Dual(gconj(x.value)) for x in z]
    directions = []
    for i in range(m):
        # Perturb only the holomorphic coordinate. Evaluate the quadratic
        # form as zbar^T (precision z), independently of the scaled matrix.
        w = z.copy()
        w[i] = Dual(z[i].value, z[i].value)
        energy = sum(b*sum(p*x for p, x in zip(row, w))
                     for b, row in zip(zbar, precision))
        require(energy.tangent == column_sum(N, i).value,
                "Euler derivative of quadratic form")
        perturbed = [[zbar[j]*precision[j][k]*w[k] for k in range(m)]
                     for j in range(m)]
        require([[Dual(x.value) for x in row] for row in perturbed] == N,
                "complex diagonal scaling versus block product")
        dN = [[x.tangent for x in row] for row in perturbed]
        require(dN == [[x.value if k == i else ZERO for k, x in enumerate(row)]
                       for row in N], "Euler derivative N E_ii")
        directions.append(perturbed)
        if i == 0:
            audit.reject("quadratic Euler derivative | use the row sum",
                         require, energy.tangent == sum(N[i]).value)
            left = [[x.value if j == i else ZERO for x in row]
                    for j, row in enumerate(N)]
            audit.reject("matrix Euler derivative | use E_ii N instead of N E_ii",
                         require, dN == left)

    for a in (F(1,4), F(1), F(7,2)):
        H = from_block(inverse(shift(block_N, a)))
        h = list(map(sum, H))
        d = [H[i][i].value[0] for i in range(m)]
        prod = product_matrix(H, N)
        for i in range(m):
            require(H[i][i] == dual(d[i]) and 0 < d[i] < (gnorm(z[i].value)+a)**-1,
                    "complex strict harmonic Jensen")
            require(prod[i][i] == dual(1-a*d[i]), "complex Euler diagonal multiplier")
        require(any(x.value[1] for x in h), "nonreal resolvent action")
        lhs = contraction(N, h)
        rhs = dual(m)-a*sum(h)
        require(lhs.value[1] == 0 and lhs == rhs,
                "complex directional resolvent identity")
        gap = sum(gnorm((x-p).value) for x, p in zip(h, d))
        require(2*sum(p*x.value[0] for p, x in zip(d, h)) ==
                sum(p*p for p in d)+sum(gnorm(x.value) for x in h)-gap,
                "Hermitian polarization")
        if a == F(1,4):
            wrong = sum(sum(row)*x for row, x in zip(N, h))
            audit.reject("directional resolvent | contract the row sums",
                         require, wrong == rhs)
        for i, perturbed in enumerate(directions):
            resolvent = dual_inverse(shift(perturbed, a))
            require([[Dual(x.value) for x in row] for row in resolvent] == H,
                    "dual resolvent versus block inverse")
            dh = [sum(row).tangent for row in resolvent]
            require(dh == [euler_entry(H, N, h, i, j).value for j in range(m)],
                    "full Euler derivative of h")
            require(dh[i] == ((a*d[i]-1)*h[i]).value, "Euler derivative of h_i")
            if i == 0 and a == F(1,4):
                transposed = list(zip(*N))
                audit.reject("Euler coordinate | transpose N in -(H N)_ii h_i",
                             require, dh[i] == euler_entry(H, transposed, h, i, i).value)
            audit.count("complex_euler_directions")
        audit.count("complex_resolvent_matrices")


def resolvent_cases(audit):
    """Pointwise matrix relations, then the algebra after integration."""
    orders = (2, 3, 4, 5, 8, 10, 13)
    for m, sign in product(orders, (-1,1)):
        M = [[F(1) if i == j else F(sign*(-1)**(i+j),m)
              for j in range(m)] for i in range(m)]
        z = [F(3*i+2,i+1)*(-1)**(i//2) for i in range(m)]
        precision = inverse(M)
        N = [[precision[i][j]*z[i]*z[j] for j in range(m)] for i in range(m)]
        cov = inverse(N)
        require(all(cov[i][i] == z[i]**-2 for i in range(m)),
                "diagonal of inverse scaled precision")
        for a in (F(1,4), F(1), F(7,2)):
            H = inverse(shift(N, a))
            h = list(map(sum, H))
            d = [H[i][i] for i in range(m)]
            require(all(0 < w < (x*x+a)**-1 for w, x in zip(d,z)),
                    "strict harmonic Jensen")
            lhs = contraction(N, h)
            require(lhs == m-a*sum(h), "directional resolvent identity")
            dh = 2*sum(x*y for x,y in zip(d,h))
            require(dh == sum(x*x+y*y-(x-y)**2 for x,y in zip(d,h)),
                    "resolvent polarization")
            for i in range(m):
                deriv = euler_entry(H, N, h, i, i)
                require(deriv == (a*d[i]-1)*h[i], "real Euler simplification")
            if m == 2 and sign == 1 and a == 1:
                audit.reject("harmonic Jensen | replace strictness by equality",
                             equal, d[0], (z[0]**2+a)**-1)
                audit.reject("resolvent | change the shift sign",
                             equal, lhs, m+a*sum(h))
                audit.reject("polarization | omit the difference norm",
                             equal, dh, sum(x*x+y*y for x,y in zip(d,h)))
                audit.reject("Euler coordinate | drop the identity term",
                             equal, deriv, a*d[-1]*h[-1])
            audit.count("resolvent_matrices")
    fixture = complex_scaling(audit)

    # The data here are formal variables, not sampled expectations.
    for a,s,kp,k0p,diff,gap in product((F(1,4), F(1), F(3)), repeat=6):
        d0 = -k0p
        d = d0-diff
        k0 = (10-a*d0)*(s+a)**-1
        k = (10-a*F(1,2)*(d-kp-gap))*(s+a)**-1
        require((s+a)*(k-k0)-a*F(1,2)*(kp-k0p) == a*F(1,2)*(diff+gap),
                "subtracted differential equation")
        audit.count("formal_ode_samples")

    a, s, k, kp, k0, k0p, d, d0, gap, m = variables("a s K Kp K0 K0p D D0 W m")
    half = F(1,2)
    lhs = (s+a)*(k-k0)-a*half*(kp-k0p)
    rhs = a*half*(d0-d+gap)
    original = (s+a)*k+a*half*(d-kp-gap)-m
    reference = (s+a)*k0+a*half*(d0-k0p)-m
    audit.identity("subtracted resolvent equation", original-reference, lhs-rhs,
                   ("reverse the derivative", lhs+a*(kp-k0p)-rhs),
                   ("drop the polarization gap", lhs-rhs+a*half*gap))
    audit.identity("integrating factor derivative", (kp-k0p)-2*(1+s*a**-1)*(k-k0),
                   -2*lhs*a**-1, ("reverse monotonicity", 2*lhs*a**-1))
    x = Expr("x")
    audit.identity("spectral Jensen curvature", (x*(1+a*x)**-1).diff("x").diff("x"),
                   -2*a*(1+a*x)**-3, ("use a convex transform", 2*a*(1+a*x)**-3))
    # On 1/2 <= a <= 1 <= b <= 2, integrate in a over length 1/2.
    require(F(1,2)*F(1,2) == F(1,4) and 2*(2-F(1,2)) <= 4,
            "resolvent gap rectangle")
    complex_euler(audit, *fixture)


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--mode", default="standard",
                        choices=("quick", "standard", "full", "neg_controls",
                                 "selfcheck", "all"))
    parser.parse_args()
    audit = Audit()
    for check in (calculus, scalar_estimates, weak_form, switch,
                  real_cases, cycle_cases, padded_pairs, polynomial_cases):
        check(audit)
    require(len(audit.mutations) == 102, "control count for the first eight groups")
    for check in (small_exponents, boundary_cases, resolvent_cases, uniform_margin):
        check(audit)
    print(json.dumps(audit.finish(), ensure_ascii=True, sort_keys=True,
                     separators=(",", ":")))


if __name__ == "__main__":
    main()
