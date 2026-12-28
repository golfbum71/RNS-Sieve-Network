# Lonely Runner scripts (ThreeKindTimes, 21 runners)

Computer checks of Geo's combined method (node
[`ThreeKindTimes`](../../docs/nodes/ThreeKindTimes.md)) on hard fields of 21
runners, run 2026-12-28. Each field is checked exactly, in whole numbers, so a
lonely time found is a lonely time. A field is one specific set of speeds: these
checks are evidence for the open statement `three_kinds_cover`, not a proof of it.

Speeds are never 0. A field of 21 positive speeds is entered as the 20 speeds
minus the target's speed (the test only uses those differences), so the field
1, 2, ..., 21 with the target at 21 is entered as 1, 2, ..., 20.

## Files

| File | What it is |
|---|---|
| `lonely_scan.c` | Scanner. For each field, tries every reduced time k/m with m up to the bound and reports the first lonely time of each kind: prime denominator, field-size denominator (21), team (two runners at the same place), and the time with the most room |
| `climb.c` | Hill-climb: changes one or two speeds at a time and keeps a change only if the field's best lonely time gets tighter (searches toward barely-lonely fields) |
| `climb_results.txt` | The six hill-climb results used (kept here because `rand()` differs between systems) |
| `build_lists.py` | Builds `fields21.txt` and `fields21_groups.txt` (4,656 fields) |
| `summarize.py` | Counts, per group, the fields each kind solves, and lists any field no kind solves |
| `fields21.txt`, `fields21_groups.txt`, `fields21_results.txt` | The fields, their groups, and the scanner output at denominators up to 1,500 |

## How to run

```
gcc -O3 -o lonely_scan lonely_scan.c
gcc -O3 -o climb climb.c                     # optional: ./climb 90 40 15000 11
python3 build_lists.py                       # uses ./lonely_scan to screen the random pool
./lonely_scan 1500 < fields21.txt > fields21_results.txt   # about 9 minutes
python3 summarize.py
```

## The fields

| Group | Fields | How chosen |
|---|---|---|
| one change | 1,600 | speeds 1 to 20 with one speed replaced by any value from 21 to 100 |
| two changes | 3,000 | speeds 1 to 20 with two speeds replaced (random sample) |
| climb | 6 | hill-climb results |
| random hard | 50 | hardest of 20,000 random fields of 21 positive speeds up to 200 passing Rosenfeld's filter (the speed differences multiply to a multiple of every number up to 21, and every number from 2 to 21 divides one of them), ranked by how little room their best lonely time has |

Also checked before this list: all 1,114 fields with one speed of 1 to 20 sped
up by a whole factor up to 59; none is tight, all solved by a prime time.

## Results (denominators up to 1,500)

- No field is left unsolved by the three kinds.
- Prime times solve every field but one: the tight field 1, ..., 21 (target at
  21), lonely only at the 12 times k/21 with k sharing no factor with 21. There
  no prime time and no team time works; the field-size time 1/21 does.
- The hardest fields that are not tight have only 2/41 of a lap of room at their
  best time, for example target at 1 with others at 2 to 21 but 19 replaced by 37
  (lonely at 16/41), and target at 1 with others at 2 to 20 and 41 (lonely at 2/41);
  both are solved by prime times.
- The hill-climb, run toward the tightest field, returned the tight field itself.
