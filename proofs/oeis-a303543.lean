import OMAStatements.S_oeis_a303543

/-!
Disproof of OEIS A303543 (Zhi-Wei Sun, Apr 25 2018):
Not every integer `n > 1` can be written as `a ^ 2 + b ^ 2 + catalan k + catalan m` with `0 < k, m`.

We exhibit an explicit 431-digit counterexample `N` satisfying `1 < N < catalan 723` and `N % 4 = 3`.
By monotonicity of `catalan`, any representation satisfies `1 ≤ k < 723` and `1 ≤ m < 723`.
If both `catalan k` and `catalan m` are divisible by `4`, then `N - (catalan k + catalan m) ≡ 3 (mod 4)`,
which cannot be a sum of two squares. Hence at least one of `catalan k, catalan m` lies among the
53 values in `1..722` not divisible by `4`. For every resulting pair `(x, y)`, the remainder
`m = N - (x + y)` either satisfies `m % 4 = 3` or has odd valuation at an explicit prime `q ≡ 3 (mod 4)`
from a certified table of 144 primes `≤ 5783`.
-/

-- Credit: @DevinWatson

namespace OMA.Proof_oeis_a303543

private def targetN : ℕ :=
  31092274517986209532665997654146839005615954707057294151112306683861756399740150267087131940332638060429597584070735695441333302771196011590554968917870470360925453928372762625103682946729823400785175093219638425916941680860296142686482746109064427948941725077366912438405571033493875269449908238212099543115932579658430903186879562534370141880390830772655179229673713178223593031839628892435281999942642451425172289575928488902995

private def fastPrimes : List ℕ :=
[
  3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139, 151
]

private def witPrimes : List ℕ :=
[
  3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103,
  107, 127, 131, 139, 151, 163, 167, 179, 191, 199, 211, 223, 227, 239,
  251, 263, 271, 283, 307, 311, 331, 347, 359, 367, 379, 383, 419, 431,
  439, 443, 463, 467, 479, 487, 491, 499, 503, 523, 547, 563, 571, 587,
  599, 607, 619, 631, 643, 647, 659, 683, 691, 719, 727, 739, 743, 751,
  787, 811, 823, 827, 839, 859, 863, 883, 887, 907, 911, 919, 947, 967,
  971, 983, 991, 1019, 1031, 1039, 1051, 1063, 1087, 1091, 1103, 1123, 1151, 1163,
  1171, 1187, 1223, 1231, 1259, 1279, 1283, 1291, 1303, 1307, 1319, 1327, 1367, 1423,
  1427, 1447, 1471, 1483, 1487, 1511, 1523, 1543, 1559, 1567, 1571, 1699, 1783, 1823,
  1879, 1931, 2083, 2099, 2143, 2239, 2399, 2423, 2879, 2939, 2971, 3023, 3299, 3847,
  4219, 4567, 5099, 5783
]

private def remRows : List (List ℕ × List (ℕ × ℕ)) :=
[
  ([], [(967, 0), (1091, 0), (491, 0), (3847, 0), (947, 0), (683, 0), (1823, 0), (631, 0), (1187, 0), (223, 0), (223, 0), (223, 0), (163, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (251, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (223, 0), (419, 0), (419, 0), (419, 0), (419, 0)]),
  ([31], [(967, 0), (727, 0), (659, 0), (523, 0), (839, 0), (1367, 0), (383, 0), (307, 0), (647, 0), (1823, 0), (467, 0), (1031, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (239, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (239, 0)]),
  ([], [(1307, 0), (1291, 0), (431, 0), (607, 0), (2423, 0), (659, 0), (883, 0), (1559, 0), (1487, 0), (2879, 0), (5099, 0), (811, 0), (607, 0), (751, 0), (887, 0), (443, 0), (2939, 0), (1487, 0), (1783, 0), (1291, 0), (1303, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (311, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (503, 0), (503, 0), (503, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0), (379, 0)]),
  ([7], [(1039, 0), (787, 0), (719, 0), (919, 0), (907, 0), (1087, 0), (599, 0), (1879, 0), (1471, 0), (911, 0), (619, 0), (1471, 0), (1223, 0), (499, 0), (467, 0), (179, 0), (1559, 0), (1511, 0), (1163, 0), (2879, 0), (719, 0), (5099, 0), (4567, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (347, 0), (347, 0), (347, 0), (347, 0), (347, 0), (347, 0), (347, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (347, 0), (347, 0), (347, 0), (347, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0), (251, 0)]),
  ([3, 7], [(1291, 0), (983, 0), (467, 0), (3299, 0), (863, 0), (1051, 0), (1543, 0), (191, 0), (191, 0), (191, 0), (191, 0), (191, 0), (191, 0), (191, 0), (191, 0), (191, 0), (191, 0), (191, 0), (191, 0), (191, 0), (191, 0), (3, 1), (191, 0), (191, 0), (191, 0), (191, 0), (191, 0), (191, 0), (191, 0), (191, 0), (359, 0), (251, 0)]),
  ([3, 11], [(787, 0), (3023, 0), (1879, 0), (859, 0), (1103, 0), (647, 0), (283, 0), (1031, 0), (1319, 0), (2971, 0), (1931, 0), (547, 0), (2879, 0), (347, 0), (443, 0), (359, 0), (2939, 0), (307, 0), (307, 0), (379, 0), (223, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (463, 0), (463, 0), (463, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0), (307, 0)]),
  ([11, 83], [(263, 0), (887, 0), (991, 0), (359, 0), (419, 0), (1087, 0), (419, 0), (227, 0), (547, 0), (1151, 0), (967, 0), (491, 0), (1259, 0), (1543, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (311, 0), (2423, 0), (431, 0), (431, 0)]),
  ([11, 103], [(1091, 0), (607, 0), (971, 0), (571, 0), (647, 0), (1091, 0), (571, 0), (691, 0), (503, 0), (5783, 0), (823, 0), (3299, 0), (1171, 0), (631, 0), (911, 0), (4219, 0), (659, 0), (1879, 0), (971, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (331, 0), (331, 0), (331, 0), (331, 0), (331, 0), (331, 0), (331, 0), (223, 0), (331, 0), (331, 0), (479, 0), (479, 0), (311, 0), (479, 0), (479, 0), (479, 0), (479, 0), (479, 0), (479, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (331, 0), (331, 0), (331, 0), (331, 0), (331, 0), (331, 0), (331, 0), (331, 0), (331, 0), (331, 0), (331, 0), (331, 0), (331, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0), (179, 0)]),
  ([7, 19], [(491, 0), (659, 0), (359, 0), (859, 0), (811, 0), (991, 0), (727, 0), (3847, 0), (971, 0), (719, 0), (911, 0), (947, 0), (359, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (211, 0), (211, 0), (211, 0), (211, 0), (211, 0), (211, 0), (211, 0), (163, 0), (211, 0), (211, 0), (211, 0), (211, 0), (211, 0), (199, 0), (211, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (167, 0), (479, 0), (743, 0), (743, 0), (743, 0), (743, 0)]),
  ([3, 19, 23], [(919, 0), (571, 0), (239, 0), (1063, 0), (1051, 0), (5783, 0), (2099, 0), (1423, 0), (479, 0), (1171, 0), (919, 0), (1471, 0), (1123, 0), (1163, 0), (5099, 0), (563, 0), (523, 0), (523, 0)]),
  ([3, 19, 23], [(947, 0), (883, 0), (383, 0), (1427, 0), (823, 0), (2239, 0), (331, 0), (467, 0), (2423, 0), (587, 0), (691, 0), (463, 0), (1283, 0), (227, 0), (227, 0), (227, 0), (227, 0), (227, 0), (227, 0), (227, 0), (227, 0), (439, 0)]),
  ([3, 11, 19, 23], [(683, 0), (619, 0), (1567, 0), (251, 0), (211, 0), (1063, 0), (739, 0), (1931, 0)]),
  ([3, 7, 11, 23], [(1823, 0), (1487, 0), (1151, 0), (647, 0), (727, 0), (1367, 0), (883, 0), (1571, 0)]),
  ([3, 43, 83], [(1187, 0), (811, 0), (827, 0), (547, 0), (239, 0), (1423, 0), (683, 0), (619, 0), (839, 0), (1019, 0), (643, 0), (1231, 0), (1427, 0), (1823, 0), (823, 0), (1447, 0), (491, 0), (2971, 0), (1279, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (367, 0), (751, 0), (751, 0), (751, 0), (367, 0), (367, 0), (367, 0)]),
  ([7, 11, 19, 31, 43], [(523, 0), (5783, 0), (643, 0), (587, 0), (587, 0), (587, 0), (179, 0), (587, 0), (587, 0)]),
  ([7, 19, 31, 43], [(431, 0), (1571, 0), (211, 0), (211, 0), (211, 0), (211, 0), (211, 0), (199, 0), (211, 0), (263, 0), (263, 0), (263, 0), (263, 0), (263, 0), (263, 0), (263, 0)]),
  ([7, 19, 43], [(1019, 0), (907, 0), (4567, 0), (2399, 0), (599, 0), (179, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0), (599, 0)]),
  ([7, 19, 23, 43, 67], [(1031, 0), (3847, 0), (2083, 0), (263, 0), (1031, 0)]),
  ([7, 11, 23, 43, 67], [(839, 0), (1699, 0), (739, 0)]),
  ([3, 7, 67], [(1283, 0), (631, 0), (443, 0), (983, 0), (643, 0), (2143, 0), (1523, 0), (2099, 0), (1559, 0), (467, 0), (487, 0), (487, 0), (487, 0), (487, 0), (487, 0), (487, 0), (487, 0), (487, 0), (487, 0), (487, 0), (487, 0), (487, 0), (739, 0), (739, 0), (739, 0)]),
  ([11, 23, 67, 107], [(719, 0), (1487, 0), (947, 0), (659, 0), (2239, 0), (743, 0), (271, 0), (271, 0), (271, 0), (271, 0), (271, 0), (271, 0), (271, 0), (379, 0), (271, 0), (271, 0), (163, 0), (271, 0), (271, 0)]),
  ([11, 23, 67, 107], [(1091, 0), (463, 0), (239, 0), (1523, 0), (431, 0), (2399, 0), (283, 0), (283, 0), (283, 0), (283, 0), (283, 0), (283, 0), (283, 0), (283, 0), (283, 0), (283, 0)]),
  ([3, 11, 23, 43, 67, 107], [(271, 0)]),
  ([3, 7, 19, 23, 43, 107], []),
  ([3, 11, 19, 43, 107], [(2939, 0), (863, 0), (683, 0), (683, 0), (683, 0)]),
  ([3, 7, 11, 43, 107], [(1483, 0), (1511, 0), (691, 0), (691, 0), (691, 0), (691, 0)]),
  ([3, 7, 11, 107], [(3299, 0), (5783, 0), (383, 0), (199, 0), (163, 0), (163, 0), (163, 0), (439, 0), (439, 0), (439, 0)]),
  ([3, 7, 11, 19, 23, 43, 67], []),
  ([3, 7, 11, 19, 23, 67], [(1091, 0)]),
  ([3, 7, 19, 23, 67], [(479, 0), (523, 0)]),
  ([3, 7, 19, 23, 67, 131], [(1307, 0)]),
  ([3, 23], [(263, 0), (191, 0), (643, 0), (859, 0), (163, 0), (163, 0), (163, 0), (163, 0), (163, 0), (163, 0), (199, 0), (199, 0), (199, 0), (199, 0), (199, 0), (199, 0), (163, 0), (163, 0)]),
  ([3, 19], [(571, 0), (1783, 0), (263, 0), (191, 0), (211, 0), (1699, 0), (2239, 0), (347, 0), (271, 0), (331, 0), (163, 0), (163, 0), (163, 0), (163, 0), (163, 0), (163, 0), (163, 0), (199, 0), (199, 0), (199, 0), (199, 0), (199, 0), (199, 0), (199, 0), (587, 0), (163, 0)]),
  ([3, 7, 23, 43], [(223, 0), (863, 0), (379, 0), (1567, 0), (163, 0), (163, 0), (163, 0), (163, 0), (199, 0)]),
  ([3, 7, 11, 19, 67, 107], [(199, 0), (199, 0)]),
  ([7, 19, 43, 67], [(3023, 0), (307, 0), (311, 0), (331, 0), (2143, 0), (179, 0), (163, 0), (163, 0), (163, 0), (163, 0), (163, 0), (499, 0), (499, 0), (499, 0), (499, 0), (499, 0), (499, 0), (163, 0), (163, 0), (499, 0)]),
  ([7, 19, 43, 47, 67], [(2083, 0), (307, 0), (2083, 0), (1103, 0), (643, 0), (1483, 0), (163, 0), (163, 0), (163, 0), (163, 0), (163, 0), (499, 0)]),
  ([3, 7, 19, 67], [(251, 0), (1567, 0), (163, 0), (163, 0), (163, 0), (163, 0), (499, 0), (499, 0)]),
  ([3, 7, 11, 19, 67, 83], [(1123, 0), (263, 0), (499, 0), (499, 0)]),
  ([3, 7, 19, 67], [(919, 0), (307, 0), (1319, 0), (607, 0), (163, 0), (499, 0), (499, 0), (499, 0), (547, 0)]),
  ([7, 11, 19, 23, 107], [(4219, 0), (199, 0), (163, 0), (163, 0), (163, 0), (163, 0), (499, 0), (787, 0), (787, 0)]),
  ([3, 7, 19, 23, 43, 107], []),
  ([3, 7, 11, 19, 23, 67, 107], [(379, 0), (2971, 0)]),
  ([3, 7, 11, 23, 43, 67, 107], [(263, 0)]),
  ([3, 19, 23, 67, 107], [(311, 0)]),
  ([11, 23, 43, 67, 107], [(563, 0), (199, 0), (199, 0), (199, 0), (199, 0), (199, 0)]),
  ([11, 23, 43, 67, 107], [(523, 0), (199, 0), (199, 0), (199, 0), (199, 0), (199, 0), (199, 0), (199, 0), (199, 0), (199, 0)]),
  ([3, 7, 11, 23, 67, 107], [(563, 0)]),
  ([3, 7, 23, 67, 107], [(563, 0), (263, 0), (199, 0)]),
  ([3, 7, 19, 23, 67, 107, 151], [(443, 0)]),
  ([3, 7, 19, 23, 43], [(827, 0), (1327, 0), (491, 0), (1087, 0), (199, 0)]),
  ([3, 7, 11, 19, 67], [(199, 0), (199, 0), (1447, 0), (199, 0)]),
  ([3, 7, 19, 23, 43, 67, 107], [])
]

-- ============================================================================
-- Section 1: Sum-of-two-squares obstructions
-- ============================================================================

private lemma not_sum_two_sq_of_mod_four {m : ℕ} (hm : m % 4 = 3) (a b : ℕ) :
    a ^ 2 + b ^ 2 ≠ m := by
  intro h
  have ha : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
    rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; ring_nf; omega
    · right; ring_nf; omega
  have hb : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
    rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; ring_nf; omega
    · right; ring_nf; omega
  omega

private lemma prime_dvd_of_dvd_sq_add_sq {q a b : ℕ} (hq : q.Prime) (hq3 : q % 4 = 3)
    (h : q ∣ a ^ 2 + b ^ 2) : q ∣ a ∧ q ∣ b := by
  have : Fact q.Prime := ⟨hq⟩
  have hzero : ((a : ZMod q) ^ 2 + (b : ZMod q) ^ 2) = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff (a ^ 2 + b ^ 2) q).mpr h
    simpa [Nat.cast_add, Nat.cast_pow] using hz
  have hb : q ∣ b := by
    by_contra hnb
    have hbz : (b : ZMod q) ≠ 0 := by
      intro h0
      exact hnb ((ZMod.natCast_eq_zero_iff b q).mp h0)
    have hsq : IsSquare (-1 : ZMod q) := by
      refine ⟨(a : ZMod q) * (b : ZMod q)⁻¹, ?_⟩
      have h1 : (a : ZMod q) ^ 2 = -((b : ZMod q) ^ 2) := eq_neg_of_add_eq_zero_left hzero
      have hb2 : (b : ZMod q) ^ 2 ≠ 0 := pow_ne_zero 2 hbz
      calc
        (-1 : ZMod q) = -((b : ZMod q) ^ 2) * ((b : ZMod q) ^ 2)⁻¹ := by
          rw [neg_mul, mul_inv_cancel₀ hb2]
        _ = (a : ZMod q) ^ 2 * ((b : ZMod q) ^ 2)⁻¹ := by rw [← h1]
        _ = ((a : ZMod q) * (b : ZMod q)⁻¹) * ((a : ZMod q) * (b : ZMod q)⁻¹) := by
          rw [sq, sq, mul_inv]; ring
    have hne : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hsq
    exact hne hq3
  have ha2 : q ∣ a ^ 2 := by
    have hb2 : q ∣ b ^ 2 := dvd_trans hb (dvd_pow_self b (by norm_num))
    exact (Nat.dvd_add_left hb2).mp h
  exact ⟨hq.dvd_of_dvd_pow ha2, hb⟩

private lemma not_sum_two_sq_of_odd_prime_pow {q : ℕ} (hq : q.Prime) (hq3 : q % 4 = 3) :
    ∀ {k m : ℕ}, q ^ (2 * k + 1) ∣ m → ¬ q ^ (2 * k + 2) ∣ m →
      ∀ a b : ℕ, a ^ 2 + b ^ 2 ≠ m := by
  intro k
  induction k with
  | zero =>
    intro m hdvd hndvd a b heq
    subst heq
    have hq1 : q ∣ a ^ 2 + b ^ 2 := by simpa using hdvd
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := prime_dvd_of_dvd_sq_add_sq hq hq3 hq1
    apply hndvd
    refine ⟨a' ^ 2 + b' ^ 2, ?_⟩
    ring
  | succ k ih =>
    intro m hdvd hndvd a b heq
    subst heq
    have hq1 : q ∣ a ^ 2 + b ^ 2 := dvd_trans (dvd_pow_self q (by omega)) hdvd
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := prime_dvd_of_dvd_sq_add_sq hq hq3 hq1
    have hfac : (q * a') ^ 2 + (q * b') ^ 2 = q ^ 2 * (a' ^ 2 + b' ^ 2) := by ring
    have hq2pos : 0 < q ^ 2 := pow_pos hq.pos 2
    rw [hfac] at hdvd hndvd
    have h1 : q ^ (2 * k + 1) ∣ a' ^ 2 + b' ^ 2 := by
      have he1 : q ^ (2 * (k + 1) + 1) = q ^ 2 * q ^ (2 * k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [he1] at hdvd
      exact (mul_dvd_mul_iff_left (Nat.ne_of_gt hq2pos)).mp hdvd
    have h2 : ¬ q ^ (2 * k + 2) ∣ a' ^ 2 + b' ^ 2 := by
      intro hc
      apply hndvd
      have he2 : q ^ (2 * (k + 1) + 2) = q ^ 2 * q ^ (2 * k + 2) := by
        rw [← pow_add]; congr 1; omega
      rw [he2]
      exact mul_dvd_mul_left (q ^ 2) hc
    exact ih h1 h2 a' b' rfl

-- ============================================================================
-- Section 2: Certified primality of the 144 witness primes (q ≡ 3 mod 4)
-- ============================================================================

private def noDivisorsFrom : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | q, d, fuel + 1 =>
    if d * d > q then true
    else if q % d == 0 then false
    else noDivisorsFrom q (d + 1) fuel

private def isPrime3Mod4 (q : ℕ) : Bool :=
  (q ≥ 3) && (q % 4 == 3) && noDivisorsFrom q 2 q

private lemma noDivisorsFrom_sound {q : ℕ} :
    ∀ fuel d : ℕ, 2 ≤ d → noDivisorsFrom q d fuel = true →
      q ≤ d + fuel → ∀ m : ℕ, d ≤ m → m * m ≤ q → ¬ m ∣ q := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd _ hle m hdm hmq
    have : m ≥ 2 := by omega
    nlinarith
  | succ fuel ih =>
    intro d hd hcheck hle m hdm hmq
    unfold noDivisorsFrom at hcheck
    split at hcheck
    · next hgt => nlinarith
    · split at hcheck
      · simp at hcheck
      · next hnd =>
        rcases eq_or_lt_of_le hdm with rfl | hlt
        · intro hdiv
          apply hnd
          exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdiv)
        · exact ih (d + 1) (by omega) hcheck (by omega) m (by omega) hmq

private lemma isPrime3Mod4_sound {q : ℕ} (h : isPrime3Mod4 q = true) :
    q.Prime ∧ q % 4 = 3 := by
  unfold isPrime3Mod4 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hq3, hmod4⟩, hnd⟩ := h
  refine ⟨?_, hmod4⟩
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun m hm2 hmq hdiv => ?_⟩
  by_cases hsq : m * m ≤ q
  · exact noDivisorsFrom_sound q 2 (by omega) hnd (by omega) m hm2 hsq hdiv
  · obtain ⟨r, hr⟩ := hdiv
    have hr2 : 2 ≤ r := by
      rcases r with _ | _ | r
      · simp at hr; omega
      · simp at hr; omega
      · omega
    have hrsq : r * r ≤ q := by nlinarith
    exact noDivisorsFrom_sound q 2 (by omega) hnd (by omega) r hr2 hrsq ⟨m, by linarith⟩

set_option maxRecDepth 20000 in
private lemma witPrimes_all_valid : ∀ q ∈ witPrimes, q.Prime ∧ q % 4 = 3 := by
  have hall : witPrimes.all isPrime3Mod4 = true := by decide
  intro q hq
  exact isPrime3Mod4_sound (List.all_eq_true.mp hall q hq)

private lemma fastPrimes_subset : ∀ q ∈ fastPrimes, q ∈ witPrimes := by
  have hsub : fastPrimes.all (fun q => witPrimes.contains q) = true := by decide
  intro q hq
  simpa [List.contains_iff_mem] using List.all_eq_true.mp hsub q hq

-- ============================================================================
-- Section 3: Exact Catalan recurrence, list construction, and upper bound
-- ============================================================================

private lemma catalan_succ_mul (k : ℕ) :
    (k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
  have h1 := succ_mul_catalan_eq_centralBinom (k + 1)
  have h2 := succ_mul_catalan_eq_centralBinom k
  have h3 := Nat.succ_mul_centralBinom_succ k
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
  calc
    (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * (k + 1).centralBinom := by rw [h1]
    _ = 2 * (2 * k + 1) * k.centralBinom := h3
    _ = 2 * (2 * k + 1) * ((k + 1) * catalan k) := by rw [← h2]
    _ = (k + 1) * (2 * (2 * k + 1) * catalan k) := by ring

private lemma catalan_succ_eq (k : ℕ) :
    catalan (k + 1) = (2 * (2 * k + 1) * catalan k) / (k + 2) := by
  rw [← catalan_succ_mul k, Nat.mul_div_cancel_left _ (by omega)]

private lemma catalan_le_succ (k : ℕ) : catalan k ≤ catalan (k + 1) := by
  have h := catalan_succ_mul k
  nlinarith

private lemma catalan_mono {a b : ℕ} (hab : a ≤ b) : catalan a ≤ catalan b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (catalan_le_succ _)

private def catStep (k v : ℕ) : ℕ := (2 * (2 * k + 1) * v) / (k + 2)

private def buildCat : ℕ → ℕ → ℕ → List ℕ
  | _, _, 0 => []
  | k, v, n + 1 => v :: buildCat (k + 1) (catStep k v) n

private lemma buildCat_mem :
    ∀ n k v : ℕ, v = catalan k → ∀ j : ℕ, j < n → catalan (k + j) ∈ buildCat k v n := by
  intro n
  induction n with
  | zero => intro _ _ _ _ hj; omega
  | succ n ih =>
    intro k v hv j hj
    unfold buildCat
    cases j with
    | zero => simp [hv]
    | succ j' =>
      apply List.mem_cons_of_mem
      have hstep : catStep k v = catalan (k + 1) := by
        unfold catStep; rw [hv, ← catalan_succ_eq]
      have h1 := ih (k + 1) (catStep k v) hstep j' (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1

private def catNth : ℕ → ℕ → ℕ → ℕ
  | _, v, 0 => v
  | k, v, n + 1 => catNth (k + 1) (catStep k v) n

private lemma catNth_eq :
    ∀ n k v : ℕ, v = catalan k → catNth k v n = catalan (k + n) := by
  intro n
  induction n with
  | zero => intro k v hv; simpa [catNth] using hv
  | succ n ih =>
    intro k v hv
    unfold catNth
    have hstep : catStep k v = catalan (k + 1) := by
      unfold catStep; rw [hv, ← catalan_succ_eq]
    have h1 := ih (k + 1) (catStep k v) hstep
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1

private def catList : List ℕ := buildCat 1 1 722

private def non0Cats : List ℕ := catList.filter (fun v => v % 4 != 0)

set_option maxRecDepth 20000 in
private lemma targetN_lt_catalan_723 : targetN < catalan 723 := by
  have h : catNth 1 1 722 = catalan 723 := by
    simpa using catNth_eq 722 1 1 (by simp [catalan_one])
  rw [← h]
  decide

private lemma targetN_mod4 : targetN % 4 = 3 := by decide

private lemma catalan_mem_catList {k : ℕ} (hk1 : 0 < k) (hk2 : k < 723) :
    catalan k ∈ catList := by
  have h := buildCat_mem 722 1 1 (by simp [catalan_one]) (k - 1) (by omega)
  simpa [catList, show 1 + (k - 1) = k by omega] using h

-- ============================================================================
-- Section 4: Pairwise verification (19 fast primes + tiny 1,162-entry table)
-- ============================================================================

private def checkFast (m : ℕ) (ps : List ℕ) : Bool :=
  ps.any (fun q => (m % q == 0) && (m % (q * q) != 0))

private lemma checkFast_sound {m : ℕ} {ps : List ℕ}
    (hps : ∀ q ∈ ps, q ∈ witPrimes) (h : checkFast m ps = true) (a b : ℕ) :
    a ^ 2 + b ^ 2 ≠ m := by
  unfold checkFast at h
  rw [List.any_eq_true] at h
  obtain ⟨q, hqmem, hcond⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
  obtain ⟨hqp, hq3⟩ := witPrimes_all_valid q (hps q hqmem)
  have hd1 : q ^ (2 * 0 + 1) ∣ m := by simpa using Nat.dvd_of_mod_eq_zero hcond.1
  have hd2 : ¬ q ^ (2 * 0 + 2) ∣ m := by
    intro hdiv
    apply hcond.2
    have hsq : q ^ (2 * 0 + 2) = q * q := by ring
    rw [hsq] at hdiv
    exact Nat.mod_eq_zero_of_dvd hdiv
  exact not_sum_two_sq_of_odd_prime_pow hqp hq3 hd1 hd2 a b

private def checkRow (x : ℕ) (pref : List ℕ) : List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => true
  | y :: restY, wits =>
    let s := x + y
    if targetN < s then
      checkRow x pref restY wits
    else
      let m := targetN - s
      if m % 4 == 3 then
        checkRow x pref restY wits
      else if checkFast m pref then
        checkRow x pref restY wits
      else if checkFast m fastPrimes then
        checkRow x pref restY wits
      else
        match wits with
        | [] => false
        | (q, k) :: restW =>
          witPrimes.contains q &&
          (m % (q ^ (2 * k + 1)) == 0) &&
          (m % (q ^ (2 * k + 2)) != 0) &&
          checkRow x pref restY restW

private lemma checkRow_sound (x : ℕ) (pref : List ℕ)
    (hpref : ∀ q ∈ pref, q ∈ witPrimes) :
    ∀ (ys : List ℕ) (wits : List (ℕ × ℕ)), checkRow x pref ys wits = true →
      ∀ y ∈ ys, ∀ a b : ℕ, targetN ≠ a ^ 2 + b ^ 2 + x + y := by
  intro ys
  induction ys with
  | nil => intro _ _ _ hmem; simp at hmem
  | cons y0 restY ih =>
    intro wits hcheck y hy a b heq
    unfold checkRow at hcheck
    simp only [List.mem_cons] at hy
    by_cases hgt : targetN < x + y0
    · simp only [hgt, ite_true] at hcheck
      rcases hy with rfl | hy'
      · omega
      · exact ih wits hcheck y hy' a b heq
    · simp only [hgt, ite_false] at hcheck
      by_cases hm4 : (targetN - (x + y0)) % 4 = 3
      · simp only [beq_iff_eq.mpr hm4, ite_true] at hcheck
        rcases hy with rfl | hy'
        · exact not_sum_two_sq_of_mod_four hm4 a b (by omega)
        · exact ih wits hcheck y hy' a b heq
      · have hbeq : ((targetN - (x + y0)) % 4 == 3) = false := beq_false_of_ne hm4
        simp only [hbeq, Bool.false_eq_true, ite_false] at hcheck
        by_cases hf1 : checkFast (targetN - (x + y0)) pref = true
        · simp only [hf1, ite_true] at hcheck
          rcases hy with rfl | hy'
          · exact checkFast_sound hpref hf1 a b (by omega)
          · exact ih wits hcheck y hy' a b heq
        · have hf1' : checkFast (targetN - (x + y0)) pref = false := Bool.eq_false_iff.mpr hf1
          simp only [hf1', Bool.false_eq_true, ite_false] at hcheck
          by_cases hf2 : checkFast (targetN - (x + y0)) fastPrimes = true
          · simp only [hf2, ite_true] at hcheck
            rcases hy with rfl | hy'
            · exact checkFast_sound fastPrimes_subset hf2 a b (by omega)
            · exact ih wits hcheck y hy' a b heq
          · have hf2' : checkFast (targetN - (x + y0)) fastPrimes = false := Bool.eq_false_iff.mpr hf2
            simp only [hf2', Bool.false_eq_true, ite_false] at hcheck
            cases wits with
            | nil => simp at hcheck
            | cons w restW =>
              rcases w with ⟨q, k⟩
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcheck
              obtain ⟨⟨⟨hqmem, hdvd⟩, hndvd⟩, hrest⟩ := hcheck
              rcases hy with rfl | hy'
              · have hqin : q ∈ witPrimes := by simpa [List.contains_iff_mem] using hqmem
                obtain ⟨hqp, hq3⟩ := witPrimes_all_valid q hqin
                have hd1 : q ^ (2 * k + 1) ∣ targetN - (x + y) := Nat.dvd_of_mod_eq_zero hdvd
                have hd2 : ¬ q ^ (2 * k + 2) ∣ targetN - (x + y) := by
                  intro hdiv
                  exact hndvd (Nat.mod_eq_zero_of_dvd hdiv)
                exact not_sum_two_sq_of_odd_prime_pow hqp hq3 hd1 hd2 a b (by omega)
              · exact ih restW hrest y hy' a b heq

private def checkRows (ys : List ℕ) : List ℕ → List (List ℕ × List (ℕ × ℕ)) → Bool
  | [], _ => true
  | _, [] => false
  | x :: restX, (pref, wits) :: restR =>
    pref.all (fun q => witPrimes.contains q) &&
    checkRow x pref ys wits &&
    checkRows ys restX restR

private lemma checkRows_sound (ys : List ℕ) :
    ∀ (xs : List ℕ) (rows : List (List ℕ × List (ℕ × ℕ))), checkRows ys xs rows = true →
      ∀ x ∈ xs, ∀ y ∈ ys, ∀ a b : ℕ, targetN ≠ a ^ 2 + b ^ 2 + x + y := by
  intro xs
  induction xs with
  | nil => intro _ _ _ hmem; simp at hmem
  | cons x0 restX ih =>
    intro rows hcheck x hx y hy a b
    cases rows with
    | nil => simp [checkRows] at hcheck
    | cons r restR =>
      rcases r with ⟨pref, wits⟩
      unfold checkRows at hcheck
      simp only [Bool.and_eq_true] at hcheck
      obtain ⟨⟨hpref, hrow⟩, hrest⟩ := hcheck
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · have hp : ∀ q ∈ pref, q ∈ witPrimes := by
          intro q hq
          simpa [List.contains_iff_mem] using List.all_eq_true.mp hpref q hq
        exact checkRow_sound x pref hp ys wits hrow y hy a b
      · exact ih restR hrest x hx' y hy a b

-- Split the 53 non0Cats rows into 4 chunks so each kernel check stays small and fast!
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private lemma check_chunk0 :
    checkRows catList (non0Cats.take 14) (remRows.take 14) = true := by decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private lemma check_chunk1 :
    checkRows catList ((non0Cats.drop 14).take 14) ((remRows.drop 14).take 14) = true := by decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private lemma check_chunk2 :
    checkRows catList ((non0Cats.drop 28).take 14) ((remRows.drop 28).take 14) = true := by decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private lemma check_chunk3 :
    checkRows catList (non0Cats.drop 42) (remRows.drop 42) = true := by decide

private lemma non0_all_bad {x y : ℕ} (hx : x ∈ non0Cats) (hy : y ∈ catList) (a b : ℕ) :
    targetN ≠ a ^ 2 + b ^ 2 + x + y := by
  have hsplit : non0Cats =
      non0Cats.take 14 ++ (non0Cats.drop 14).take 14 ++
      (non0Cats.drop 28).take 14 ++ non0Cats.drop 42 := by
    have h1 : non0Cats.take 14 ++ non0Cats.drop 14 = non0Cats := List.take_append_drop 14 non0Cats
    have h2 : (non0Cats.drop 14).take 14 ++ (non0Cats.drop 14).drop 14 = non0Cats.drop 14 :=
      List.take_append_drop 14 (non0Cats.drop 14)
    have h3 : (non0Cats.drop 28).take 14 ++ (non0Cats.drop 28).drop 14 = non0Cats.drop 28 :=
      List.take_append_drop 14 (non0Cats.drop 28)
    rw [List.drop_drop] at h2 h3
    simp only [List.append_assoc]
    rw [show 14 + 14 = 28 by rfl] at h2
    rw [show 28 + 14 = 42 by rfl] at h3
    rw [h3, h2, h1]
  rw [hsplit] at hx
  simp only [List.mem_append] at hx
  rcases hx with ((hx0 | hx1) | hx2) | hx3
  · exact checkRows_sound catList _ _ check_chunk0 x hx0 y hy a b
  · exact checkRows_sound catList _ _ check_chunk1 x hx1 y hy a b
  · exact checkRows_sound catList _ _ check_chunk2 x hx2 y hy a b
  · exact checkRows_sound catList _ _ check_chunk3 x hx3 y hy a b

private lemma targetN_not_rep :
    ¬ ∃ a b k m : ℕ, 0 < k ∧ 0 < m ∧ a ^ 2 + b ^ 2 + catalan k + catalan m = targetN := by
  rintro ⟨a, b, k, m, hk0, hm0, h⟩
  have hlt := targetN_lt_catalan_723
  have hk_lt : k < 723 := by
    by_contra hge
    have := catalan_mono (show 723 ≤ k by omega)
    omega
  have hm_lt : m < 723 := by
    by_contra hge
    have := catalan_mono (show 723 ≤ m by omega)
    omega
  have hk_mem : catalan k ∈ catList := catalan_mem_catList hk0 hk_lt
  have hm_mem : catalan m ∈ catList := catalan_mem_catList hm0 hm_lt
  by_cases hkm4 : catalan k % 4 = 0 ∧ catalan m % 4 = 0
  · have hm4 : (targetN - (catalan k + catalan m)) % 4 = 3 := by
      have := targetN_mod4
      omega
    exact not_sum_two_sq_of_mod_four hm4 a b (by omega)
  · by_cases hk4 : catalan k % 4 ≠ 0
    · have hkn : catalan k ∈ non0Cats := by
        unfold non0Cats
        rw [List.mem_filter]
        exact ⟨hk_mem, bne_iff_ne.mpr hk4⟩
      exact non0_all_bad hkn hm_mem a b h.symm
    · have hm4 : catalan m % 4 ≠ 0 := by omega
      have hmn : catalan m ∈ non0Cats := by
        unfold non0Cats
        rw [List.mem_filter]
        exact ⟨hm_mem, bne_iff_ne.mpr hm4⟩
      exact non0_all_bad hmn hk_mem a b (by linarith)

end OMA.Proof_oeis_a303543

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a303543.main) := by
  intro hmain
  have h1 : 1 < OMA.Proof_oeis_a303543.targetN := by decide
  exact OMA.Proof_oeis_a303543.targetN_not_rep (hmain OMA.Proof_oeis_a303543.targetN h1)
