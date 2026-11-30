"""Small positive cycles (COLLATZ_NOTES section 50): the exact finite check.
For u = 1..5000 and m from the least m with 2^m > 3^u up to three more, tests the sharp
inequality 2^(m-1)(2^m - 3^u) < 2^(m-u)(3^u - 2^u) (strict: ceiling reading; non-strict:
bit-length reading) and the weakened form, then enumerates every x in each surviving window.
Written by the independent reviewer.
"""
from fractions import Fraction
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def Tm(x,m):
    for _ in range(m): x=T(x)
    return x
print("Example30 T^8(242)=",Tm(242,8), "ceil log2 242=",(241).bit_length())
# Step 8: for each u, all m with 2^m>3^u up to m0+3; test sharp inequality
# strict (ceil convention): 2^(m-1)(2^m-3^u) < 2^(m-u)(3^u-2^u)
# nonstrict (bit-length convention): <=
passS=[];passN=[];weak=[]
for u in range(1,5001):
    p3=3**u; m0=p3.bit_length()  # least m with 2^m>3^u (3^u not power of 2)
    assert 2**m0>p3 and 2**(m0-1)<p3
    for m in range(m0,m0+4):
        L=2**(m-1)*(2**m-p3); R=2**(m-u)*(p3-2**u)
        if L<R: passS.append((u,m))
        if L<=R: passN.append((u,m))
        # weak step-4 form: 2^m-3^u < 2^(1-u)3^u  <=> 2^(u-1)(2^m-3^u) < 3^u
        if 2**(u-1)*(2**m-p3) < p3: weak.append((u,m))
print("sharp strict passes:",passS)
print("sharp nonstrict passes:",passN)
print("weak step4 passes:",weak)
for (u,m) in set(passN)|set(weak):
    lo=2**(m-1); hi=(2**(m-u)*(3**u-2**u))//(2**m-3**u)
    sols=[x for x in range(max(1,lo),hi+1) if Tm(x,m)==x]
    print((u,m),"x range",lo,hi,"cycles:",sols)
