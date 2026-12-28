"""Summarize fields21_results.txt: which kind of time solves each field."""
import sys
res = open(sys.argv[1] if len(sys.argv) > 1 else "fields21_results.txt").read().splitlines()
grp = open("fields21_groups.txt").read().splitlines()
fields = open("fields21.txt").read().splitlines()
def found(line, key):
    return not (key + "=0/0") in line
unsolved = [i for i, l in enumerate(res)
            if not (found(l, "prime") or found(l, "field") or found(l, "team"))]
print("fields:", len(res), " unsolved by all three kinds:", len(unsolved))
for i in unsolved:
    print("  UNSOLVED:", fields[i])
for g in ["one change", "two changes", "climb", "random hard"]:
    idx = [i for i in range(len(res)) if grp[i] == g]
    print(f"{g}: {len(idx)} fields; prime {sum(found(res[i],'prime') for i in idx)}, "
          f"team {sum(found(res[i],'team') for i in idx)}, field-size {sum(found(res[i],'field') for i in idx)}")
for i, l in enumerate(res):
    if not found(l, "prime"):
        print("no prime time:", fields[i], "->", l)
