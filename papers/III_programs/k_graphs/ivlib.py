"""Outward-rounded helpers on top of mpmath.iv.  Points are exact: Python ints, floats (dyadic) or Fractions."""
from mpmath import iv
from fractions import Fraction
from math import comb
iv.prec = 80
def I(x):
    """enclosure of an exact number"""
    if isinstance(x, Fraction): return iv.mpf(x.numerator)/iv.mpf(x.denominator)
    return iv.mpf(x)                       # int/float: exact at 80 bits
def hull(x, y): return iv.mpf([x.a, y.b])  # x <= y
def pw(x, p):
    """x^p for interval x with x.a > 0 and interval p"""
    assert x.a > 0
    return iv.exp(p*iv.log(x))
def pw_up(xhi, p):
    """interval whose upper end bounds x^p for all 0 <= x <= xhi (p > 0, increasing in x)"""
    if xhi.b <= 0: return iv.mpf(0)
    return pw(iv.mpf(xhi.b), p)
def le(x, y): return x.b <= y.a            # certified x <= y
def lt(x, y): return x.b < y.a
def F1(k, p, a, b):
    """(k-1)! F_{k,p} at an interval a in (0,1) with b enclosing 1-a, natural extension"""
    s = iv.mpf(0)
    for j in range(k):
        if j == k-1 and j % 2 == 0: continue
        s += comb(k-1, j)*a**(k-1-j)*b**j*pw(a if j % 2 else b, p)
    return s
