"""The run chain (COLLATZ_NOTES section 45): checks the run equation and the
rules for the odd cofactors m along every path from odd starts below 20,000,
and prints the runs of 27.
"""
# Run decomposition: odd x, x+1 = 2^d m (m odd): d odd steps climb to 3^d m - 1, then h halvings
# to the next odd x' = (3^d m - 1)/2^h, x'+1 = 2^d' m'.  Run equation: 2^(h+d') m' = 3^d m + 2^h - 1.
def v2(n):
    k=0
    while n%2==0: n//=2; k+=1
    return k
def runs(x, stop):
    out=[]
    while x%2==1 and not stop(x):
        d=v2(x+1); m=(x+1)>>d
        top=3**d*m-1; h=v2(top); x2=top>>h
        out.append((x,d,m,h,x2)); x=x2
        if x==1: break
    return out
bad_eq=bad_mod4=bad_mod3=bad_tern=0; tot=0
for n in range(3,1_000_000,2):
    R=runs(n, lambda x, n=n: False)
    for i in range(len(R)-1):
        x,d,m,h,x2=R[i]; _,d2,m2,_,_=R[i+1]; tot+=1
        bad_eq += (2**(h+d2)*m2 != 3**d*m + 2**h - 1)
        bad_mod4 += ((h>=2) != (m%4 == (1 if d%2==0 else 3)))
        pred3 = 0 if h%2==0 else (1 if d2%2 else 2)
        bad_mod3 += (m2%3 != pred3)
        M=3**d; bad_tern += (m2 % M != ((2**h-1)*pow(2,-(h+d2),M)) % M)
    if n>20000: break
print("run links checked:",tot)
print("run equation 2^(h+d')m' = 3^d m + 2^h - 1 fails:",bad_eq)
print("rule 'at least two halvings exactly when m = (-1)^d mod 4' fails:",bad_mod4)
print("rule 'm' mod 3 = 0 if h even; 1 if h odd and d' odd; 2 if h odd and d' even' fails:",bad_mod3)
print("rule 'last d ternary digits of m' fixed by h and d' alone' fails:",bad_tern)
print("27 to 1, runs (x, d, m, h):",[(x,d,m,h) for x,d,m,h,_ in runs(27, lambda x: False)][:14])
