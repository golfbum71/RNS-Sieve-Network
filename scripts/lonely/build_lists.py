"""Build the hard 21-runner test fields (20 speeds measured from the target).

Writes fields21.txt (one field per line: "20 s1 ... s20", speeds measured from the
target, never 0) and fields21_groups.txt (the group of each line). Needs the
compiled scanner ./lonely_scan (for screening the random pool) and
climb_results.txt (output of ./climb, kept here because rand() differs between
systems).
"""
import math, random, subprocess

def lcm_upto(n):
    L = 1
    for j in range(2, n + 1):
        L = L * j // math.gcd(L, j)
    return L

def random_pool(count=20000, seed=2026):
    """Random fields of 21 positive speeds, target among them; keep only fields whose
    speed differences have no common factor, multiply to a multiple of every number up
    to 21 (Rosenfeld's filter), and include a multiple of each number 2..21."""
    random.seed(seed)
    L = lcm_upto(21)
    pool = []
    while len(pool) < count:
        top = random.choice([40, 60, 80, 120, 200])
        sp = random.sample(range(1, top + 1), 21)
        t = random.choice(sp)
        rel = [v - t for v in sp if v != t]
        g = 0
        for x in rel:
            g = math.gcd(g, x)
        if g != 1:
            continue
        p = 1
        for x in rel:
            p *= abs(x)
        if p % L:
            continue
        if any(all(x % j for x in rel) for j in range(2, 22)):
            continue
        pool.append(rel)
    return pool

def best_margin(line):
    return float(line.split("best=")[1].split()[0])

def main():
    base = list(range(1, 21))
    sets = []
    for i in range(20):                      # one speed of 1..20 changed
        for x in range(21, 101):
            sets.append(("one change", base[:i] + base[i + 1:] + [x]))
    random.seed(7)                           # two speeds changed, random sample
    seen = set()
    while len(seen) < 3000:
        i, j = sorted(random.sample(range(20), 2))
        x, y = random.sample(range(21, 101), 2)
        key = (i, j, min(x, y), max(x, y))
        if key in seen:
            continue
        seen.add(key)
        sets.append(("two changes", [b for k, b in enumerate(base) if k not in (i, j)] + [x, y]))
    for line in open("climb_results.txt"):   # hill-climb results
        sets.append(("climb", list(map(int, line.split("#")[0].split()[1:]))))
    pool = random_pool()                     # 50 hardest random fields at denominators up to 150
    text = "".join("20 " + " ".join(map(str, s)) + "\n" for s in pool)
    res = subprocess.run(["./lonely_scan", "150"], input=text, capture_output=True,
                         text=True, check=True).stdout.splitlines()
    for i in sorted(range(len(res)), key=lambda i: best_margin(res[i]))[:50]:
        sets.append(("random hard", pool[i]))
    with open("fields21.txt", "w") as f, open("fields21_groups.txt", "w") as g:
        for tag, s in sets:
            f.write("20 " + " ".join(map(str, s)) + "\n")
            g.write(tag + "\n")
    print(len(sets), "fields")

if __name__ == "__main__":
    main()
