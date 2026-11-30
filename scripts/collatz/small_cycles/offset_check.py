import random
def T(x): return x//2 if x%2==0 else (3*x+1)//2
bad=0;eq=0
for m in range(1,17):
  for v in range(1<<m):
    O=0;u=0
    for j in range(m):
      if v>>j&1: O=3*O+(1<<j); u+=1
    B=(1<<(m-u))*(3**u-2**u)
    if O>B: bad+=1
    if O==B and u>0:
      eq+=1; assert v==((1<<m)-1)^((1<<(m-u))-1)  # all odd last
print("bound violations",bad,"equality cases",eq)
# cycle identity check: 2^m T^m(x) = 3^u x + O for random x
for _ in range(20000):
  x=random.randrange(1,10**12); m=random.randrange(1,60); y=x;O=0;u=0
  for j in range(m):
    if y&1: O=3*O+(1<<j); u+=1
    y=T(y)
  assert (1<<m)*y==3**u*x+O
print("identity ok")
