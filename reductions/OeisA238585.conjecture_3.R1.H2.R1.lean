import OMAReductions.R_OeisA238585_conjecture_3_R1

-- Reduction OeisA238585.conjecture_3.R1.H2.R1 of step OeisA238585.conjecture_3.R1.H2
-- Credit: @wesleyfei1

/-!
The interval 101 through 384 is certified by an indexed prime table and
an explicit witness for every index. Prime table blocks are checked by
trial division. Each witness is checked against the product of the trial
primes congruent to 1 modulo 4, using the primitive sum-of-squares criterion.
For larger indices the two remaining cases are distinguished by the square
of the larger prime modulo 5.
-/

namespace OMA.R_OeisA238585_conjecture_3_R1_H2_R1

private def pTable : Array ℕ := #[
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
  67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
  157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
  467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593,
  599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
  709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
  829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953,
  967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
  1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213,
  1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321,
  1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481,
  1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601,
  1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733,
  1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
  1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017,
  2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143,
  2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297,
  2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
  2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593,
  2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713,
  2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851,
  2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011,
  3019, 3023, 3037, 3041, 3049, 3061, 3067
]

private def pWitness : Array ℕ := #[
  2, 17, 13, 11, 3, 2, 13, 2, 5, 3, 2, 2, 71, 5, 5, 13, 43, 5,
  11, 3, 13, 5, 2, 47, 3, 3, 5, 3, 5, 23, 3, 2, 3, 23, 37, 3,
  17, 2, 5, 19, 73, 3, 2, 2, 5, 7, 2, 5, 3, 17, 17, 3, 2, 13,
  41, 7, 13, 13, 11, 3, 11, 2, 2, 3, 41, 2, 3, 2, 3, 17, 7, 13,
  3, 17, 5, 13, 11, 31, 13, 3, 2, 5, 11, 5, 11, 3, 2, 2, 11, 73,
  5, 5, 19, 3, 5, 11, 7, 41, 5, 5, 5, 3, 2, 7, 31, 5, 11, 5,
  19, 5, 17, 7, 11, 17, 37, 3, 5, 37, 2, 11, 11, 5, 7, 2, 23, 7,
  13, 3, 2, 3, 5, 3, 43, 11, 13, 5, 43, 23, 5, 3, 2, 37, 2, 43,
  47, 5, 5, 31, 5, 5, 13, 3, 17, 3, 2, 13, 3, 2, 2, 13, 17, 5,
  3, 17, 5, 13, 59, 11, 2, 5, 7, 17, 2, 5, 5, 29, 5, 5, 13, 3,
  13, 11, 11, 11, 5, 7, 13, 11, 13, 3, 7, 13, 11, 5, 5, 7, 5, 5,
  19, 2, 13, 11, 3, 2, 13, 89, 11, 3, 37, 5, 13, 47, 5, 29, 2, 5,
  13, 5, 53, 3, 11, 5, 31, 2, 29, 83, 11, 5, 5, 5, 13, 17, 3, 13,
  11, 11, 13, 13, 5, 41, 5, 11, 5, 67, 2, 7, 3, 13, 11, 29, 89, 2,
  31, 5, 37, 5, 13, 13, 5, 11, 13, 11, 13, 3, 5, 11, 2, 5, 3, 11,
  7, 2, 19, 5, 11, 7, 11, 13, 3, 5, 5, 2, 5, 11
]

private def primeBit (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (n.sqrt - 1)).all (fun d ↦ decide (¬ d ∣ n))

private theorem primeBit_iff (n : ℕ) : primeBit n = true ↔ n.Prime := by
  have hmem (d : ℕ) : d ∈ List.range' 2 (n.sqrt - 1) ↔ 2 ≤ d ∧ d ≤ n.sqrt := by
    rw [List.mem_range'_1]
    omega
  simp [primeBit, List.all_eq_true, hmem, Nat.prime_def_le_sqrt, and_imp]

private def calculatedPrimes (B : ℕ) : List ℕ :=
  (List.range B).filter primeBit

private theorem calculatedPrimes_eq_sort (B : ℕ) :
    calculatedPrimes B = (Nat.primesBelow B).sort := by
  have hs : (calculatedPrimes B).toFinset = Nat.primesBelow B := by
    ext x
    simp [calculatedPrimes, Nat.primesBelow, primeBit_iff]
  rw [← hs]
  symm
  apply (List.toFinset_sort (· ≤ ·) (List.nodup_range.filter _)).mpr
  exact List.pairwise_le_range.filter _

private def primeSegment (s len : ℕ) : List ℕ := (List.range' s len).filter primeBit

private theorem primeSegment_append (s a b : ℕ) :
    primeSegment s (a + b) = primeSegment s a ++ primeSegment (s + a) b := by
  unfold primeSegment
  have h : List.range' s (a + b) = List.range' s a ++ List.range' (s + a) b :=
    List.range'_eq_append_iff.mpr ⟨a, Nat.le_add_right .., rfl, by simp⟩
  rw [h, List.filter_append]

private def primeBlock_0 : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
  67, 71, 73, 79, 83, 89
]

set_option maxRecDepth 10000 in
private theorem primeBlock_0_ok : primeSegment 0 96 = primeBlock_0 := by decide +kernel

private def primeBlock_96 : List ℕ := [
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
  191
]

set_option maxRecDepth 10000 in
private theorem primeBlock_96_ok : primeSegment 96 96 = primeBlock_96 := by decide +kernel

private def primeBlock_192 : List ℕ := [
  193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283
]

set_option maxRecDepth 10000 in
private theorem primeBlock_192_ok : primeSegment 192 96 = primeBlock_192 := by decide +kernel

private def primeBlock_288 : List ℕ := [
  293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383
]

set_option maxRecDepth 10000 in
private theorem primeBlock_288_ok : primeSegment 288 96 = primeBlock_288 := by decide +kernel

private def primeBlock_384 : List ℕ := [
  389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479
]

set_option maxRecDepth 10000 in
private theorem primeBlock_384_ok : primeSegment 384 96 = primeBlock_384 := by decide +kernel

private def primeBlock_480 : List ℕ := [
  487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571
]

set_option maxRecDepth 10000 in
private theorem primeBlock_480_ok : primeSegment 480 96 = primeBlock_480 := by decide +kernel

private def primeBlock_576 : List ℕ := [
  577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661
]

set_option maxRecDepth 10000 in
private theorem primeBlock_576_ok : primeSegment 576 96 = primeBlock_576 := by decide +kernel

private def primeBlock_672 : List ℕ := [
  673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761
]

set_option maxRecDepth 10000 in
private theorem primeBlock_672_ok : primeSegment 672 96 = primeBlock_672 := by decide +kernel

private def primeBlock_768 : List ℕ := [
  769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863
]

set_option maxRecDepth 10000 in
private theorem primeBlock_768_ok : primeSegment 768 96 = primeBlock_768 := by decide +kernel

private def primeBlock_864 : List ℕ := [
  877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953
]

set_option maxRecDepth 10000 in
private theorem primeBlock_864_ok : primeSegment 864 96 = primeBlock_864 := by decide +kernel

private def primeBlock_960 : List ℕ := [
  967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051
]

set_option maxRecDepth 10000 in
private theorem primeBlock_960_ok : primeSegment 960 96 = primeBlock_960 := by decide +kernel

private def primeBlock_1056 : List ℕ := [
  1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151
]

set_option maxRecDepth 10000 in
private theorem primeBlock_1056_ok : primeSegment 1056 96 = primeBlock_1056 := by decide +kernel

private def primeBlock_1152 : List ℕ := [
  1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237
]

set_option maxRecDepth 10000 in
private theorem primeBlock_1152_ok : primeSegment 1152 96 = primeBlock_1152 := by decide +kernel

private def primeBlock_1248 : List ℕ := [
  1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327
]

set_option maxRecDepth 10000 in
private theorem primeBlock_1248_ok : primeSegment 1248 96 = primeBlock_1248 := by decide +kernel

private def primeBlock_1344 : List ℕ := [
  1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439
]

set_option maxRecDepth 10000 in
private theorem primeBlock_1344_ok : primeSegment 1344 96 = primeBlock_1344 := by decide +kernel

private def primeBlock_1440 : List ℕ := [
  1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531
]

set_option maxRecDepth 10000 in
private theorem primeBlock_1440_ok : primeSegment 1440 96 = primeBlock_1440 := by decide +kernel

private def primeBlock_1536 : List ℕ := [
  1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627
]

set_option maxRecDepth 10000 in
private theorem primeBlock_1536_ok : primeSegment 1536 96 = primeBlock_1536 := by decide +kernel

private def primeBlock_1632 : List ℕ := [
  1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723
]

set_option maxRecDepth 10000 in
private theorem primeBlock_1632_ok : primeSegment 1632 96 = primeBlock_1632 := by decide +kernel

private def primeBlock_1728 : List ℕ := [
  1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823
]

set_option maxRecDepth 10000 in
private theorem primeBlock_1728_ok : primeSegment 1728 96 = primeBlock_1728 := by decide +kernel

private def primeBlock_1824 : List ℕ := [
  1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913
]

set_option maxRecDepth 10000 in
private theorem primeBlock_1824_ok : primeSegment 1824 96 = primeBlock_1824 := by decide +kernel

private def primeBlock_1920 : List ℕ := [
  1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011
]

set_option maxRecDepth 10000 in
private theorem primeBlock_1920_ok : primeSegment 1920 96 = primeBlock_1920 := by decide +kernel

private def primeBlock_2016 : List ℕ := [
  2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111
]

set_option maxRecDepth 10000 in
private theorem primeBlock_2016_ok : primeSegment 2016 96 = primeBlock_2016 := by decide +kernel

private def primeBlock_2112 : List ℕ := [
  2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207
]

set_option maxRecDepth 10000 in
private theorem primeBlock_2112_ok : primeSegment 2112 96 = primeBlock_2112 := by decide +kernel

private def primeBlock_2208 : List ℕ := [
  2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297
]

set_option maxRecDepth 10000 in
private theorem primeBlock_2208_ok : primeSegment 2208 96 = primeBlock_2208 := by decide +kernel

private def primeBlock_2304 : List ℕ := [
  2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399
]

set_option maxRecDepth 10000 in
private theorem primeBlock_2304_ok : primeSegment 2304 96 = primeBlock_2304 := by decide +kernel

private def primeBlock_2400 : List ℕ := [
  2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477
]

set_option maxRecDepth 10000 in
private theorem primeBlock_2400_ok : primeSegment 2400 96 = primeBlock_2400 := by decide +kernel

private def primeBlock_2496 : List ℕ := [
  2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591
]

set_option maxRecDepth 10000 in
private theorem primeBlock_2496_ok : primeSegment 2496 96 = primeBlock_2496 := by decide +kernel

private def primeBlock_2592 : List ℕ := [
  2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687
]

set_option maxRecDepth 10000 in
private theorem primeBlock_2592_ok : primeSegment 2592 96 = primeBlock_2592 := by decide +kernel

private def primeBlock_2688 : List ℕ := [
  2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777
]

set_option maxRecDepth 10000 in
private theorem primeBlock_2688_ok : primeSegment 2688 96 = primeBlock_2688 := by decide +kernel

private def primeBlock_2784 : List ℕ := [
  2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879
]

set_option maxRecDepth 10000 in
private theorem primeBlock_2784_ok : primeSegment 2784 96 = primeBlock_2784 := by decide +kernel

private def primeBlock_2880 : List ℕ := [
  2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971
]

set_option maxRecDepth 10000 in
private theorem primeBlock_2880_ok : primeSegment 2880 96 = primeBlock_2880 := by decide +kernel

private def primeBlock_2976 : List ℕ := [
  2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067
]

set_option maxRecDepth 10000 in
private theorem primeBlock_2976_ok : primeSegment 2976 96 = primeBlock_2976 := by decide +kernel

private theorem primeFrom_2976 : primeSegment 2976 96 = primeBlock_2976 := by
  exact primeBlock_2976_ok

private theorem primeFrom_2880 : primeSegment 2880 192 = primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 192 = 96 + 96 by decide, primeSegment_append, primeBlock_2880_ok]
  exact congrArg (primeBlock_2880 ++ ·) primeFrom_2976

private theorem primeFrom_2784 : primeSegment 2784 288 = primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 288 = 96 + 192 by decide, primeSegment_append, primeBlock_2784_ok]
  exact congrArg (primeBlock_2784 ++ ·) primeFrom_2880

private theorem primeFrom_2688 : primeSegment 2688 384 = primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 384 = 96 + 288 by decide, primeSegment_append, primeBlock_2688_ok]
  exact congrArg (primeBlock_2688 ++ ·) primeFrom_2784

private theorem primeFrom_2592 : primeSegment 2592 480 = primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 480 = 96 + 384 by decide, primeSegment_append, primeBlock_2592_ok]
  exact congrArg (primeBlock_2592 ++ ·) primeFrom_2688

private theorem primeFrom_2496 : primeSegment 2496 576 = primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 576 = 96 + 480 by decide, primeSegment_append, primeBlock_2496_ok]
  exact congrArg (primeBlock_2496 ++ ·) primeFrom_2592

private theorem primeFrom_2400 : primeSegment 2400 672 = primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 672 = 96 + 576 by decide, primeSegment_append, primeBlock_2400_ok]
  exact congrArg (primeBlock_2400 ++ ·) primeFrom_2496

private theorem primeFrom_2304 : primeSegment 2304 768 = primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 768 = 96 + 672 by decide, primeSegment_append, primeBlock_2304_ok]
  exact congrArg (primeBlock_2304 ++ ·) primeFrom_2400

private theorem primeFrom_2208 : primeSegment 2208 864 = primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 864 = 96 + 768 by decide, primeSegment_append, primeBlock_2208_ok]
  exact congrArg (primeBlock_2208 ++ ·) primeFrom_2304

private theorem primeFrom_2112 : primeSegment 2112 960 = primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 960 = 96 + 864 by decide, primeSegment_append, primeBlock_2112_ok]
  exact congrArg (primeBlock_2112 ++ ·) primeFrom_2208

private theorem primeFrom_2016 : primeSegment 2016 1056 = primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 1056 = 96 + 960 by decide, primeSegment_append, primeBlock_2016_ok]
  exact congrArg (primeBlock_2016 ++ ·) primeFrom_2112

private theorem primeFrom_1920 : primeSegment 1920 1152 = primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 1152 = 96 + 1056 by decide, primeSegment_append, primeBlock_1920_ok]
  exact congrArg (primeBlock_1920 ++ ·) primeFrom_2016

private theorem primeFrom_1824 : primeSegment 1824 1248 = primeBlock_1824 ++ primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 1248 = 96 + 1152 by decide, primeSegment_append, primeBlock_1824_ok]
  exact congrArg (primeBlock_1824 ++ ·) primeFrom_1920

private theorem primeFrom_1728 : primeSegment 1728 1344 = primeBlock_1728 ++ primeBlock_1824 ++ primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 1344 = 96 + 1248 by decide, primeSegment_append, primeBlock_1728_ok]
  exact congrArg (primeBlock_1728 ++ ·) primeFrom_1824

private theorem primeFrom_1632 : primeSegment 1632 1440 = primeBlock_1632 ++ primeBlock_1728 ++ primeBlock_1824 ++ primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 1440 = 96 + 1344 by decide, primeSegment_append, primeBlock_1632_ok]
  exact congrArg (primeBlock_1632 ++ ·) primeFrom_1728

private theorem primeFrom_1536 : primeSegment 1536 1536 = primeBlock_1536 ++ primeBlock_1632 ++ primeBlock_1728 ++ primeBlock_1824 ++ primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 1536 = 96 + 1440 by decide, primeSegment_append, primeBlock_1536_ok]
  exact congrArg (primeBlock_1536 ++ ·) primeFrom_1632

private theorem primeFrom_1440 : primeSegment 1440 1632 = primeBlock_1440 ++ primeBlock_1536 ++ primeBlock_1632 ++ primeBlock_1728 ++ primeBlock_1824 ++ primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 1632 = 96 + 1536 by decide, primeSegment_append, primeBlock_1440_ok]
  exact congrArg (primeBlock_1440 ++ ·) primeFrom_1536

private theorem primeFrom_1344 : primeSegment 1344 1728 = primeBlock_1344 ++ primeBlock_1440 ++ primeBlock_1536 ++ primeBlock_1632 ++ primeBlock_1728 ++ primeBlock_1824 ++ primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 1728 = 96 + 1632 by decide, primeSegment_append, primeBlock_1344_ok]
  exact congrArg (primeBlock_1344 ++ ·) primeFrom_1440

private theorem primeFrom_1248 : primeSegment 1248 1824 = primeBlock_1248 ++ primeBlock_1344 ++ primeBlock_1440 ++ primeBlock_1536 ++ primeBlock_1632 ++ primeBlock_1728 ++ primeBlock_1824 ++ primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 1824 = 96 + 1728 by decide, primeSegment_append, primeBlock_1248_ok]
  exact congrArg (primeBlock_1248 ++ ·) primeFrom_1344

private theorem primeFrom_1152 : primeSegment 1152 1920 = primeBlock_1152 ++ primeBlock_1248 ++ primeBlock_1344 ++ primeBlock_1440 ++ primeBlock_1536 ++ primeBlock_1632 ++ primeBlock_1728 ++ primeBlock_1824 ++ primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 1920 = 96 + 1824 by decide, primeSegment_append, primeBlock_1152_ok]
  exact congrArg (primeBlock_1152 ++ ·) primeFrom_1248

private theorem primeFrom_1056 : primeSegment 1056 2016 = primeBlock_1056 ++ primeBlock_1152 ++ primeBlock_1248 ++ primeBlock_1344 ++ primeBlock_1440 ++ primeBlock_1536 ++ primeBlock_1632 ++ primeBlock_1728 ++ primeBlock_1824 ++ primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 2016 = 96 + 1920 by decide, primeSegment_append, primeBlock_1056_ok]
  exact congrArg (primeBlock_1056 ++ ·) primeFrom_1152

private theorem primeFrom_960 : primeSegment 960 2112 = primeBlock_960 ++ primeBlock_1056 ++ primeBlock_1152 ++ primeBlock_1248 ++ primeBlock_1344 ++ primeBlock_1440 ++ primeBlock_1536 ++ primeBlock_1632 ++ primeBlock_1728 ++ primeBlock_1824 ++ primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 2112 = 96 + 2016 by decide, primeSegment_append, primeBlock_960_ok]
  exact congrArg (primeBlock_960 ++ ·) primeFrom_1056

private theorem primeFrom_864 : primeSegment 864 2208 = primeBlock_864 ++ primeBlock_960 ++ primeBlock_1056 ++ primeBlock_1152 ++ primeBlock_1248 ++ primeBlock_1344 ++ primeBlock_1440 ++ primeBlock_1536 ++ primeBlock_1632 ++ primeBlock_1728 ++ primeBlock_1824 ++ primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 2208 = 96 + 2112 by decide, primeSegment_append, primeBlock_864_ok]
  exact congrArg (primeBlock_864 ++ ·) primeFrom_960

private theorem primeFrom_768 : primeSegment 768 2304 = primeBlock_768 ++ primeBlock_864 ++ primeBlock_960 ++ primeBlock_1056 ++ primeBlock_1152 ++ primeBlock_1248 ++ primeBlock_1344 ++ primeBlock_1440 ++ primeBlock_1536 ++ primeBlock_1632 ++ primeBlock_1728 ++ primeBlock_1824 ++ primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 2304 = 96 + 2208 by decide, primeSegment_append, primeBlock_768_ok]
  exact congrArg (primeBlock_768 ++ ·) primeFrom_864

private theorem primeFrom_672 : primeSegment 672 2400 = primeBlock_672 ++ primeBlock_768 ++ primeBlock_864 ++ primeBlock_960 ++ primeBlock_1056 ++ primeBlock_1152 ++ primeBlock_1248 ++ primeBlock_1344 ++ primeBlock_1440 ++ primeBlock_1536 ++ primeBlock_1632 ++ primeBlock_1728 ++ primeBlock_1824 ++ primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 2400 = 96 + 2304 by decide, primeSegment_append, primeBlock_672_ok]
  exact congrArg (primeBlock_672 ++ ·) primeFrom_768

private theorem primeFrom_576 : primeSegment 576 2496 = primeBlock_576 ++ primeBlock_672 ++ primeBlock_768 ++ primeBlock_864 ++ primeBlock_960 ++ primeBlock_1056 ++ primeBlock_1152 ++ primeBlock_1248 ++ primeBlock_1344 ++ primeBlock_1440 ++ primeBlock_1536 ++ primeBlock_1632 ++ primeBlock_1728 ++ primeBlock_1824 ++ primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 2496 = 96 + 2400 by decide, primeSegment_append, primeBlock_576_ok]
  exact congrArg (primeBlock_576 ++ ·) primeFrom_672

private theorem primeFrom_480 : primeSegment 480 2592 = primeBlock_480 ++ primeBlock_576 ++ primeBlock_672 ++ primeBlock_768 ++ primeBlock_864 ++ primeBlock_960 ++ primeBlock_1056 ++ primeBlock_1152 ++ primeBlock_1248 ++ primeBlock_1344 ++ primeBlock_1440 ++ primeBlock_1536 ++ primeBlock_1632 ++ primeBlock_1728 ++ primeBlock_1824 ++ primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 2592 = 96 + 2496 by decide, primeSegment_append, primeBlock_480_ok]
  exact congrArg (primeBlock_480 ++ ·) primeFrom_576

private theorem primeFrom_384 : primeSegment 384 2688 = primeBlock_384 ++ primeBlock_480 ++ primeBlock_576 ++ primeBlock_672 ++ primeBlock_768 ++ primeBlock_864 ++ primeBlock_960 ++ primeBlock_1056 ++ primeBlock_1152 ++ primeBlock_1248 ++ primeBlock_1344 ++ primeBlock_1440 ++ primeBlock_1536 ++ primeBlock_1632 ++ primeBlock_1728 ++ primeBlock_1824 ++ primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 2688 = 96 + 2592 by decide, primeSegment_append, primeBlock_384_ok]
  exact congrArg (primeBlock_384 ++ ·) primeFrom_480

private theorem primeFrom_288 : primeSegment 288 2784 = primeBlock_288 ++ primeBlock_384 ++ primeBlock_480 ++ primeBlock_576 ++ primeBlock_672 ++ primeBlock_768 ++ primeBlock_864 ++ primeBlock_960 ++ primeBlock_1056 ++ primeBlock_1152 ++ primeBlock_1248 ++ primeBlock_1344 ++ primeBlock_1440 ++ primeBlock_1536 ++ primeBlock_1632 ++ primeBlock_1728 ++ primeBlock_1824 ++ primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 2784 = 96 + 2688 by decide, primeSegment_append, primeBlock_288_ok]
  exact congrArg (primeBlock_288 ++ ·) primeFrom_384

private theorem primeFrom_192 : primeSegment 192 2880 = primeBlock_192 ++ primeBlock_288 ++ primeBlock_384 ++ primeBlock_480 ++ primeBlock_576 ++ primeBlock_672 ++ primeBlock_768 ++ primeBlock_864 ++ primeBlock_960 ++ primeBlock_1056 ++ primeBlock_1152 ++ primeBlock_1248 ++ primeBlock_1344 ++ primeBlock_1440 ++ primeBlock_1536 ++ primeBlock_1632 ++ primeBlock_1728 ++ primeBlock_1824 ++ primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 2880 = 96 + 2784 by decide, primeSegment_append, primeBlock_192_ok]
  exact congrArg (primeBlock_192 ++ ·) primeFrom_288

private theorem primeFrom_96 : primeSegment 96 2976 = primeBlock_96 ++ primeBlock_192 ++ primeBlock_288 ++ primeBlock_384 ++ primeBlock_480 ++ primeBlock_576 ++ primeBlock_672 ++ primeBlock_768 ++ primeBlock_864 ++ primeBlock_960 ++ primeBlock_1056 ++ primeBlock_1152 ++ primeBlock_1248 ++ primeBlock_1344 ++ primeBlock_1440 ++ primeBlock_1536 ++ primeBlock_1632 ++ primeBlock_1728 ++ primeBlock_1824 ++ primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 2976 = 96 + 2880 by decide, primeSegment_append, primeBlock_96_ok]
  exact congrArg (primeBlock_96 ++ ·) primeFrom_192

private theorem primeFrom_0 : primeSegment 0 3072 = primeBlock_0 ++ primeBlock_96 ++ primeBlock_192 ++ primeBlock_288 ++ primeBlock_384 ++ primeBlock_480 ++ primeBlock_576 ++ primeBlock_672 ++ primeBlock_768 ++ primeBlock_864 ++ primeBlock_960 ++ primeBlock_1056 ++ primeBlock_1152 ++ primeBlock_1248 ++ primeBlock_1344 ++ primeBlock_1440 ++ primeBlock_1536 ++ primeBlock_1632 ++ primeBlock_1728 ++ primeBlock_1824 ++ primeBlock_1920 ++ primeBlock_2016 ++ primeBlock_2112 ++ primeBlock_2208 ++ primeBlock_2304 ++ primeBlock_2400 ++ primeBlock_2496 ++ primeBlock_2592 ++ primeBlock_2688 ++ primeBlock_2784 ++ primeBlock_2880 ++ primeBlock_2976 := by
  rw [show 3072 = 96 + 2976 by decide, primeSegment_append, primeBlock_0_ok]
  exact congrArg (primeBlock_0 ++ ·) primeFrom_96

set_option maxRecDepth 12000 in
private theorem pTable_ok : (Nat.primesBelow 3072).sort.toArray = pTable := by
  rw [← calculatedPrimes_eq_sort, calculatedPrimes, List.range_eq_range']
  change (primeSegment 0 3072).toArray = pTable
  rw [primeFrom_0]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem nth_eq_table {i : ℕ} (hi : i < 384) :
    Nat.nth Nat.Prime i = pTable.getD i 0 := by
  let Q := fun v : ℕ ↦ v < 3072 ∧ v.Prime
  have hfinite : (Set.ofPred Q).Finite := (Set.finite_lt_nat 3072).subset fun _ h ↦ h.1
  have hfset : hfinite.toFinset = Nat.primesBelow 3072 := by
    ext v
    simp [Nat.primesBelow, Q]
  have hsize : i < pTable.size := hi.trans_le (by decide)
  rw [← pTable_ok, List.size_toArray, Finset.length_sort,
      Nat.primesBelow_card_eq_primeCounting'] at hsize
  let v := Nat.nth Nat.Prime i
  have hv : v < 3072 := Nat.nth_lt_of_lt_count hsize
  have hcount : Nat.count Q v = Nat.count Nat.Prime v := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_range, Q]
    constructor
    · exact fun h ↦ ⟨h.1, h.2.2⟩
    · exact fun h ↦ ⟨h.1, h.1.trans hv, h.2⟩
  have hnth := Nat.nth_count (p := Q) (n := v) ⟨hv, Nat.prime_nth_prime i⟩
  rw [hcount, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hnth
  change v = _
  rw [← hnth, Nat.nth_eq_getD_sort hfinite, hfset, ← pTable_ok]
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

-- Product of the trial primes below 3072 from the verified prime table.
private def splitProduct : ℕ := 17904058442553852233816480135989493974937400728575429208336853795173494006058412478573073979903492997916853219348438473086598633139170106020684812526310567801510982109929617081351636150136965820318070168003618400127106915351657916657617377722404253322652844430367791403262516124189883172911464362997679933363208071781034462154860686356437467601280457575450201802360766928220489604551785149085884986583886528409401588780653209480782027962452324080713427288386150679166560294415502318359280217217616843015180739023825818796442520461948868632703205662052039389781168901564622471262126676289487470064037394827790289734514659535036324245265618360177865

set_option maxRecDepth 12000 in
private theorem splitProduct_ok : (pTable.toList.filter (fun q ↦ q % 4 == 1)).prod = splitProduct := by
  decide +kernel

private theorem dvd_splitProduct {q : ℕ} (hq : q.Prime) (hql : q < 3072) (hqr : q % 4 = 1) :
    q ∣ splitProduct := by
  have hqTable : q ∈ pTable.toList := by
    rw [← pTable_ok]
    simpa using Nat.mem_primesBelow.mpr ⟨hql, hq⟩
  have hmem : q ∈ pTable.toList.filter (fun q ↦ q % 4 == 1) := by
    simp [hqTable, hqr]
  rw [← splitProduct_ok]
  let t := pTable.toList.filter (fun q ↦ q % 4 == 1)
  have hm : q ∈ (↑t : Multiset ℕ) := Multiset.mem_coe.mpr hmem
  simpa only [Multiset.prod_coe] using (Multiset.dvd_prod hm)

private def splitBit (v : ℕ) : Bool :=
  decide (v < 3072 ^ 2) && decide (Nat.Coprime splitProduct v)

private theorem splitBit_sound {v : ℕ} (h : splitBit v = true) :
    ¬ 5 ∣ v ∧ ∀ q : ℕ, q ≤ v.sqrt → q.Prime → q % 4 = 1 → 5 < q → ¬ q ∣ v := by
  simp only [splitBit, Bool.and_eq_true, decide_eq_true_eq] at h
  have hno {q : ℕ} (hq : q.Prime) (hql : q < 3072) (hqr : q % 4 = 1) : ¬ q ∣ v := by
    intro hd
    have hg := Nat.dvd_gcd (dvd_splitProduct hq hql hqr) hd
    rw [h.2.gcd_eq_one] at hg
    exact hq.not_dvd_one hg
  exact ⟨hno (by decide) (by decide) (by decide), fun _ hqle hq hqr _ ↦
    hno hq (hqle.trans_lt (Nat.sqrt_lt'.mpr h.1)) hqr⟩

private def checkedAt (n : ℕ) : Bool :=
  let p := pWitness.getD (n - 101) 0
  decide (p < n) && primeBit p &&
    splitBit ((pTable.getD (n - 1) 0) ^ 2 + (pTable.getD (p - 1) 0 - 1) ^ 2)

set_option maxRecDepth 16000 in
private theorem check_101 : (List.range' 101 36).all checkedAt = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem check_137 : (List.range' 137 36).all checkedAt = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem check_173 : (List.range' 173 36).all checkedAt = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem check_209 : (List.range' 209 36).all checkedAt = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem check_245 : (List.range' 245 36).all checkedAt = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem check_281 : (List.range' 281 36).all checkedAt = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem check_317 : (List.range' 317 36).all checkedAt = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem check_353 : (List.range' 353 32).all checkedAt = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem checkAll : (List.range' 101 284).all checkedAt = true := by
  have h : List.range' 101 284 =
    List.range' 101 36 ++
    List.range' 137 36 ++
    List.range' 173 36 ++
    List.range' 209 36 ++
    List.range' 245 36 ++
    List.range' 281 36 ++
    List.range' 317 36 ++
    List.range' 353 32 := by rfl
  rw [h]
  simp only [List.all_append, check_101, check_137, check_173, check_209, check_245, check_281, check_317, check_353, Bool.and_true]

/-- Odd inert primes cannot divide the norm at a legitimate index pair. -/
theorem norm_divisor_not_three_mod_four {a b q : ℕ} (ha : a.Prime) (hb : 0 < b) (hba : b < a)
    (hq : q.Prime) (hdvd : q ∣ a ^ 2 + b ^ 2) : q % 4 ≠ 3 := by
  have : Fact q.Prime := ⟨hq⟩
  have hsum := (ZMod.natCast_eq_zero_iff _ q).2 hdvd
  push_cast at hsum
  have hbq : (b : ZMod q) ≠ 0 := by
    intro hzero
    have hbd : q ∣ b := (ZMod.natCast_eq_zero_iff _ q).1 hzero
    rw [hzero, zero_pow two_ne_zero, add_zero] at hsum
    have haz : (a : ZMod q) = 0 := Classical.byContradiction fun h ↦ (pow_ne_zero 2 h) hsum
    have had : q ∣ a := (ZMod.natCast_eq_zero_iff _ q).1 haz
    rcases (Nat.dvd_prime ha).1 had with h | h
    · exact hq.ne_one h
    · exact hba.not_ge (h ▸ Nat.le_of_dvd hb hbd)
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (a : ZMod q)) hbq (by linear_combination hsum)

/-- For a primitive odd norm, the only possible trial prime divisors apart from
5 are the primes congruent to 1 modulo 4 and larger than 5. -/
theorem norm_prime_of_small_split_test {a b : ℕ} (ha : a.Prime) (hao : Odd a)
    (hb : 0 < b) (hba : b < a) (hbe : Even b) (h5 : ¬ 5 ∣ a ^ 2 + b ^ 2)
    (hcheck : ∀ q : ℕ, q ≤ Nat.sqrt (a ^ 2 + b ^ 2) → q.Prime → q % 4 = 1 → 5 < q →
      ¬ q ∣ a ^ 2 + b ^ 2) : (a ^ 2 + b ^ 2).Prime := by
  by_contra hn
  let N := a ^ 2 + b ^ 2
  have hN : 1 < N := (one_lt_pow₀ ha.one_lt (by decide : (2 : ℕ) ≠ 0)).trans_le (Nat.le_add_right ..)
  let q := N.minFac
  have hq : q.Prime := Nat.minFac_prime hN.ne'
  have hqN : q ∣ N := Nat.minFac_dvd _
  have hqs : q ≤ N.sqrt := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hn)
  have hNo : Odd N := hao.pow.add_even (hbe.pow_of_ne_zero two_ne_zero)
  have hq2 : q ≠ 2 := by
    intro hq2
    have hEven : Even N := even_iff_two_dvd.mpr (hq2 ▸ hqN)
    exact (Nat.not_even_iff_odd.mpr hNo) hEven
  have hmod := norm_divisor_not_three_mod_four ha hb hba hq hqN
  obtain ⟨w, hw⟩ := hq.odd_of_ne_two hq2
  have hq1 : q % 4 = 1 := by omega
  have hq5 : q ≠ 5 := by
    intro h
    exact h5 (h ▸ hqN)
  have hqgt : 5 < q := by have := hq.two_le; omega
  exact hcheck q hqs hq hq1 hqgt hqN

private theorem norm_test_at_indices {n p : ℕ} (hn : 100 < n) (hpn : p < n) (hp : p.Prime)
    (h5 : ¬ 5 ∣ Nat.nth Nat.Prime (n - 1) ^ 2 + (Nat.nth Nat.Prime (p - 1) - 1) ^ 2)
    (hcheck : ∀ q : ℕ,
      q ≤ Nat.sqrt (Nat.nth Nat.Prime (n - 1) ^ 2 + (Nat.nth Nat.Prime (p - 1) - 1) ^ 2) →
      q.Prime → q % 4 = 1 → 5 < q →
      ¬ q ∣ Nat.nth Nat.Prime (n - 1) ^ 2 + (Nat.nth Nat.Prime (p - 1) - 1) ^ 2) :
    Nat.Prime (Nat.nth Nat.Prime (n - 1) ^ 2 + (Nat.nth Nat.Prime (p - 1) - 1) ^ 2) := by
  let a := Nat.nth Nat.Prime (n - 1)
  let b := Nat.nth Nat.Prime (p - 1)
  have ha := Nat.prime_nth_prime (n - 1)
  have hb := Nat.prime_nth_prime (p - 1)
  have hal := Nat.add_two_le_nth_prime (n - 1)
  have hbl := Nat.add_two_le_nth_prime (p - 1)
  have hp2 := hp.two_le
  have hab : b < a := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : p - 1 < n - 1)
  have hao : Odd a := ha.odd_of_ne_two (by omega)
  have hbe : Even (b - 1) := by
    obtain ⟨x, hx⟩ := hb.odd_of_ne_two (by omega)
    refine ⟨x, ?_⟩
    omega
  exact norm_prime_of_small_split_test ha hao (by omega) (by omega) hbe h5 hcheck

private theorem nthPrime_square_mod_five (n : ℕ) (hn : 384 < n) :
    Nat.nth Nat.Prime (n - 1) ^ 2 % 5 = 1 ∨ Nat.nth Nat.Prime (n - 1) ^ 2 % 5 = 4 := by
  let a := Nat.nth Nat.Prime (n - 1)
  have ha : a.Prime := Nat.prime_nth_prime _
  have hl : n - 1 + 2 ≤ a := Nat.add_two_le_nth_prime _
  have h5 : a % 5 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime ha).mp ((Nat.dvd_iff_mod_eq_zero).mpr h) with hm | hm <;> omega
  have hlt := Nat.mod_lt a (by decide : 0 < 5)
  change a ^ 2 % 5 = 1 ∨ a ^ 2 % 5 = 4
  rw [pow_two, Nat.mul_mod a a 5]
  interval_cases h : a % 5 <;> simp_all

private theorem no_five_of_residue_one {a b : ℕ} (h : a ^ 2 % 5 = 1) (hb : b ^ 2 % 5 ≠ 4) :
    ¬ 5 ∣ a ^ 2 + b ^ 2 := by
  intro hd
  have hlt := Nat.mod_lt (b ^ 2) (by decide : 0 < 5)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h] at hd
  omega

private theorem no_five_of_residue_four {a b : ℕ} (h : a ^ 2 % 5 = 4) (hb : b ^ 2 % 5 ≠ 1) :
    ¬ 5 ∣ a ^ 2 + b ^ 2 := by
  intro hd
  have hlt := Nat.mod_lt (b ^ 2) (by decide : 0 < 5)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h] at hd
  omega

/-- The previously uncovered indices up to 384, with the indexing and all
witness primality checks verified by the kernel. -/
theorem bounded_witnesses (n : ℕ) (hn : 100 < n) (hn' : n ≤ 384) :
    ∃ p : ℕ, p < n ∧ p.Prime ∧
      Nat.Prime (Nat.nth Nat.Prime (n - 1) ^ 2 + (Nat.nth Nat.Prime (p - 1) - 1) ^ 2) := by
  let p := pWitness.getD (n - 101) 0
  have hm : n ∈ List.range' 101 284 := by
    rw [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp checkAll n hm
  change (decide (p < n) && primeBit p &&
    splitBit ((pTable.getD (n - 1) 0) ^ 2 + (pTable.getD (p - 1) 0 - 1) ^ 2)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, primeBit_iff] at h
  obtain ⟨⟨hpn, hp⟩, hv⟩ := h
  rw [← nth_eq_table (by omega : n - 1 < 384), ← nth_eq_table (by omega : p - 1 < 384)] at hv
  obtain ⟨h5, htest⟩ := splitBit_sound hv
  exact ⟨p, hpn, hp, norm_test_at_indices hn hpn hp h5 htest⟩

/-- The tail where the bigger prime has square congruent to 1 modulo 5.
The smaller square may not be 4 modulo 5. Trial divisors skip the inert
primes and the separately handled 2 and 5. -/
def H1 : Prop := ∀ n : ℕ, 384 < n →
  let a := Nat.nth Nat.Prime (n - 1)
  a ^ 2 % 5 = 1 → ∃ p : ℕ, p < n ∧ p.Prime ∧
    let b := Nat.nth Nat.Prime (p - 1) - 1
    let v := a ^ 2 + b ^ 2
    b ^ 2 % 5 ≠ 4 ∧ ∀ q : ℕ, q ≤ Nat.sqrt v → q.Prime → q % 4 = 1 → 5 < q → ¬ q ∣ v

/-- The tail where the bigger prime has square congruent to 4 modulo 5.
The smaller square may not be 1 modulo 5. -/
def H2 : Prop := ∀ n : ℕ, 384 < n →
  let a := Nat.nth Nat.Prime (n - 1)
  a ^ 2 % 5 = 4 → ∃ p : ℕ, p < n ∧ p.Prime ∧
    let b := Nat.nth Nat.Prime (p - 1) - 1
    let v := a ^ 2 + b ^ 2
    b ^ 2 % 5 ≠ 1 ∧ ∀ q : ℕ, q ≤ Nat.sqrt v → q.Prime → q % 4 = 1 → 5 < q → ¬ q ∣ v

theorem main : H1 → H2 → OMA.R_OeisA238585_conjecture_3_R1.H2 := by
  intro caseOne caseFour n hn
  by_cases hbound : n ≤ 384
  · exact bounded_witnesses n hn hbound
  have hbig : 384 < n := lt_of_not_ge hbound
  rcases nthPrime_square_mod_five n hbig with h | h
  · obtain ⟨p, hpn, hp, hb, hcheck⟩ := caseOne n hbig h
    exact ⟨p, hpn, hp, norm_test_at_indices hn hpn hp (no_five_of_residue_one h hb) hcheck⟩
  · obtain ⟨p, hpn, hp, hb, hcheck⟩ := caseFour n hbig h
    exact ⟨p, hpn, hp, norm_test_at_indices hn hpn hp (no_five_of_residue_four h hb) hcheck⟩

end OMA.R_OeisA238585_conjecture_3_R1_H2_R1
