"""Order budget (COLLATZ_NOTES section 47): for each digit length B, the longest run
of odd steps that starts after a number has read all its own B digits.
"""
# Order supplied by a number vs order manufactured by the arithmetic.
# One-digit step T: every step reads exactly one binary digit. A number with B digits fixes its
# first B steps (any pattern is possible: 2^B - 1 gives a run of B odd steps).
# After step B the steps read digits made by the multiplications by 3. For each digit length B,
# the longest run of odd steps that STARTS after step B, over every odd number with B digits.
T=lambda x: x//2 if x%2==0 else (3*x+1)//2
best={}
for B in range(3,22):
    mx=(0,None,None)
    for n in range(2**(B-1)+1, 2**B, 2):
        x=n; t=0; run=0; start=0
        while x!=1:
            if x%2:
                if run==0: start=t
                run+=1
                if start>=B and run>mx[0]: mx=(run,n,start)
            else: run=0
            x=T(x); t+=1
    best[B]=mx
    print(f"B={B:2d}: own order up to a run of {B}; longest run made later: {mx[0]:2d} (n={mx[1]}, starting at step {mx[2]})")
