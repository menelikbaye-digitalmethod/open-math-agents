import OMAReductions.R_oeis_a002110_R1_H2_R1
import Mathlib

/-!
# First occurrences for up to three common prime divisors

Credit: @csjune

The four explicit pairs are listed by Alon Kellner in OEIS A270592.
To certify minimality, cover the preceding primes by intervals with prime
right endpoints. Most intervals are shorter than the primorial. For each
remaining interval, check that its interior contains no prime and that its
endpoints have the wrong common-prime count. All checks use kernel reduction.
-/

open OMA.S_oeis_a002110

namespace PrimorialFirstPairs

private def primeFlag (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt + 1)).all (fun d => decide (d < 2 ∨ n % d ≠ 0))

private theorem primeFlag_iff (n : ℕ) : primeFlag n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeFlag, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨lower, checked⟩
    refine ⟨lower, fun d hd hs div => ?_⟩
    exact ((checked d (by omega)).resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd div)
  · rintro ⟨lower, noDiv⟩
    refine ⟨lower, fun d hd => ?_⟩
    by_cases small : d < 2
    · exact Or.inl small
    · exact Or.inr (fun h => noDiv d (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h))

private theorem primeFlag_false (n : ℕ) : primeFlag n = false ↔ ¬n.Prime := by
  rw [← primeFlag_iff]
  cases primeFlag n <;> simp

private def stepOK (n bound a b : ℕ) : Bool :=
  primeFlag b && (decide (b-a < bound) ||
    (decide (∀ i : Fin (b-(a+1)), primeFlag (a+1+i.val) = false) &&
     decide (((a+1).gcd (b+1)).primeFactors.card ≠ n)))

private def chainOK (n bound finish a : ℕ) : List ℕ → Bool
  | [] => decide (a = finish)
  | b :: rest => stepOK n bound a b && chainOK n bound finish b rest

private theorem checked_chain {n bound a finish p q : ℕ} (width : bound = primorialFirst n)
    (xs : List ℕ) (checked : chainOK n bound finish a xs = true)
    (pair : GoodPair n p q) (start : a ≤ p) : finish ≤ p := by
  induction xs generalizing a with
  | nil =>
    have eq : a = finish := of_decide_eq_true checked
    exact eq ▸ start
  | cons b rest ih =>
    simp only [chainOK, Bool.and_eq_true] at checked
    obtain ⟨ok, tail⟩ := checked
    apply ih tail
    by_contra! hpb
    simp only [stepOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, primeFlag_iff, primeFlag_false] at ok
    obtain ⟨prime, cases⟩ := ok
    have hqb : q ≤ b := le_of_not_gt (fun gt => pair.2.2.2.1 b hpb gt prime)
    rcases cases with short | ⟨empty, wrong⟩
    · have lower := OMA.R_oeis_a002110_R1.primorial_le_gap pair
      omega
    · have noPrime (x : ℕ) (ax : a < x) (xb : x < b) : ¬ x.Prime := by
        let i : Fin (b-(a+1)) := ⟨x-(a+1), by omega⟩
        have eq : a+1+i.val=x := by dsimp [i]; omega
        exact eq ▸ empty i
      have ap : a = p := le_antisymm start (le_of_not_gt (fun h => noPrime p h hpb pair.1))
      have qb : q = b := le_antisymm hqb (le_of_not_gt (fun h => noPrime q (by have := pair.2.2.1; omega) h pair.2.1))
      apply wrong
      simpa [ap, ← qb, Nat.primeFactors_gcd (by omega : p+1 ≠ 0) (by omega : q+1 ≠ 0)] using pair.2.2.2.2

private theorem checked_pair {n p q : ℕ} (hp : primeFlag p = true) (hq : primeFlag q = true) (lt : p < q)
    (interior : ∀ i : Fin (q-(p+1)), primeFlag (p+1+i.val) = false)
    (count : ((p+1).gcd (q+1)).primeFactors.card = n) : GoodPair n p q := by
  refine ⟨(primeFlag_iff _).mp hp, (primeFlag_iff _).mp hq, lt, ?_, ?_⟩
  · intro r pr rq
    let i : Fin (q-(p+1)) := ⟨r-(p+1), by omega⟩
    have eq : p+1+i.val = r := by dsimp [i]; omega
    exact eq ▸ (primeFlag_false _).mp (interior i)
  · rwa [← Nat.primeFactors_gcd (by omega : p+1 ≠ 0) (by omega : q+1 ≠ 0)]

private theorem first_0 : GoodPair 0 2 3 ∧
    3 - 2 = primorialFirst 0 ∧ ∀ p q : ℕ, GoodPair 0 p q → 2 ≤ p := by
  have width : 1 = primorialFirst 0 := by
    norm_num [primorialFirst, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  refine ⟨checked_pair (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), width, ?_⟩
  intro p q pair
  have start : 2 ≤ p := pair.1.two_le
  exact start

private theorem first_1 : GoodPair 1 3 5 ∧
    5 - 3 = primorialFirst 1 ∧ ∀ p q : ℕ, GoodPair 1 p q → 3 ≤ p := by
  have width : 2 = primorialFirst 1 := by
    norm_num [primorialFirst, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  refine ⟨checked_pair (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), width, ?_⟩
  intro p q pair
  have start : 2 ≤ p := pair.1.two_le
  exact checked_chain (a := 2) (finish := 3) width
    [3] (by decide +kernel) pair start

private theorem first_2 : GoodPair 2 23 29 ∧
    29 - 23 = primorialFirst 2 ∧ ∀ p q : ℕ, GoodPair 2 p q → 23 ≤ p := by
  have width : 6 = primorialFirst 2 := by
    norm_num [primorialFirst, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  refine ⟨checked_pair (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), width, ?_⟩
  intro p q pair
  have start : 2 ≤ p := pair.1.two_le
  exact checked_chain (a := 2) (finish := 23) width
    [7, 11, 13, 17, 19, 23] (by decide +kernel) pair start

private theorem first_3 : GoodPair 3 18869 18899 ∧
    18899 - 18869 = primorialFirst 3 ∧ ∀ p q : ℕ, GoodPair 3 p q → 18869 ≤ p := by
  have width : 30 = primorialFirst 3 := by
    norm_num [primorialFirst, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  refine ⟨checked_pair (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), width, ?_⟩
  intro p q pair
  have start : 2 ≤ p := pair.1.two_le
  have h751 : 751 ≤ p := checked_chain (a := 2) (finish := 751) width
    [31, 59, 83, 109, 137, 163, 191, 211, 239, 263, 283, 311,
     337, 359, 383, 409, 433, 461, 487, 509, 523, 547, 571, 599,
     619, 647, 673, 701, 727, 751] (by decide +kernel) pair start
  have h1459 : 1459 ≤ p := checked_chain (a := 751) (finish := 1459) width
    [773, 797, 823, 839, 863, 887, 911, 937, 953, 977, 997, 1021,
     1049, 1069, 1097, 1123, 1151, 1171, 1193, 1217, 1237, 1259, 1283, 1307,
     1327, 1361, 1381, 1409, 1433, 1459] (by decide +kernel) pair h751
  have h2141 : 2141 ≤ p := checked_chain (a := 1459) (finish := 2141) width
    [1487, 1511, 1531, 1559, 1583, 1609, 1637, 1663, 1669, 1697, 1723, 1747,
     1759, 1787, 1811, 1831, 1847, 1873, 1901, 1913, 1933, 1951, 1979, 2003,
     2029, 2053, 2081, 2099, 2113, 2141] (by decide +kernel) pair h1459
  have h2843 : 2843 ≤ p := checked_chain (a := 2141) (finish := 2843) width
    [2161, 2179, 2207, 2221, 2243, 2269, 2297, 2311, 2339, 2357, 2383, 2411,
     2437, 2459, 2477, 2503, 2531, 2557, 2579, 2593, 2621, 2647, 2671, 2699,
     2719, 2741, 2767, 2791, 2819, 2843] (by decide +kernel) pair h2141
  have h3517 : 3517 ≤ p := checked_chain (a := 2843) (finish := 3517) width
    [2861, 2887, 2909, 2927, 2953, 2971, 2999, 3023, 3049, 3067, 3089, 3109,
     3137, 3163, 3191, 3217, 3229, 3257, 3271, 3299, 3323, 3347, 3373, 3391,
     3413, 3433, 3461, 3469, 3491, 3517] (by decide +kernel) pair h2843
  have h4229 : 4229 ≤ p := checked_chain (a := 3517) (finish := 4229) width
    [3541, 3559, 3583, 3607, 3631, 3659, 3677, 3701, 3727, 3739, 3767, 3793,
     3821, 3847, 3863, 3889, 3917, 3943, 3967, 3989, 4013, 4027, 4051, 4079,
     4099, 4127, 4153, 4177, 4201, 4229] (by decide +kernel) pair h3517
  have h4889 : 4889 ≤ p := checked_chain (a := 4229) (finish := 4889) width
    [4253, 4273, 4297, 4327, 4349, 4373, 4397, 4423, 4451, 4463, 4483, 4507,
     4523, 4549, 4567, 4591, 4603, 4621, 4649, 4673, 4691, 4703, 4729, 4751,
     4759, 4787, 4813, 4831, 4861, 4889] (by decide +kernel) pair h4229
  have h5591 : 5591 ≤ p := checked_chain (a := 4889) (finish := 5591) width
    [4909, 4937, 4957, 4973, 4999, 5023, 5051, 5077, 5101, 5119, 5147, 5171,
     5197, 5209, 5237, 5261, 5281, 5309, 5333, 5351, 5381, 5407, 5431, 5449,
     5477, 5503, 5531, 5557, 5581, 5591] (by decide +kernel) pair h4889
  have h6299 : 6299 ≤ p := checked_chain (a := 5591) (finish := 6299) width
    [5623, 5651, 5669, 5693, 5717, 5743, 5749, 5779, 5807, 5827, 5851, 5879,
     5903, 5927, 5953, 5981, 6007, 6029, 6053, 6079, 6101, 6121, 6143, 6163,
     6173, 6199, 6221, 6247, 6271, 6299] (by decide +kernel) pair h5591
  have h6997 : 6997 ≤ p := checked_chain (a := 6299) (finish := 6997) width
    [6323, 6343, 6367, 6389, 6397, 6421, 6449, 6473, 6491, 6521, 6547, 6571,
     6599, 6619, 6637, 6661, 6689, 6709, 6737, 6763, 6791, 6803, 6829, 6857,
     6883, 6911, 6917, 6947, 6971, 6997] (by decide +kernel) pair h6299
  have h7673 : 7673 ≤ p := checked_chain (a := 6997) (finish := 7673) width
    [7019, 7043, 7069, 7079, 7103, 7129, 7151, 7177, 7193, 7219, 7247, 7253,
     7283, 7309, 7333, 7351, 7369, 7393, 7417, 7433, 7459, 7487, 7507, 7529,
     7549, 7577, 7603, 7621, 7649, 7673] (by decide +kernel) pair h6997
  have h8353 : 8353 ≤ p := checked_chain (a := 7673) (finish := 8353) width
    [7699, 7727, 7753, 7759, 7789, 7817, 7841, 7867, 7883, 7907, 7933, 7951,
     7963, 7993, 8017, 8039, 8059, 8087, 8111, 8123, 8147, 8171, 8191, 8219,
     8243, 8269, 8297, 8317, 8329, 8353] (by decide +kernel) pair h7673
  have h9041 : 9041 ≤ p := checked_chain (a := 8353) (finish := 9041) width
    [8377, 8389, 8419, 8447, 8467, 8501, 8527, 8543, 8563, 8581, 8609, 8629,
     8647, 8669, 8693, 8719, 8747, 8761, 8783, 8807, 8831, 8849, 8867, 8893,
     8923, 8951, 8971, 8999, 9013, 9041] (by decide +kernel) pair h8353
  have h9721 : 9721 ≤ p := checked_chain (a := 9041) (finish := 9721) width
    [9067, 9091, 9109, 9137, 9161, 9187, 9209, 9227, 9241, 9257, 9283, 9311,
     9337, 9349, 9377, 9403, 9431, 9439, 9467, 9491, 9511, 9539, 9551, 9587,
     9613, 9631, 9649, 9677, 9697, 9721] (by decide +kernel) pair h9041
  have h10369 : 10369 ≤ p := checked_chain (a := 9721) (finish := 10369) width
    [9749, 9769, 9791, 9817, 9839, 9859, 9887, 9907, 9931, 9949, 9973, 10007,
     10009, 10037, 10061, 10079, 10103, 10111, 10139, 10163, 10181, 10193, 10211, 10223,
     10247, 10273, 10301, 10321, 10343, 10369] (by decide +kernel) pair h9721
  have h11047 : 11047 ≤ p := checked_chain (a := 10369) (finish := 11047) width
    [10391, 10399, 10427, 10453, 10477, 10501, 10529, 10531, 10559, 10567, 10589, 10613,
     10639, 10667, 10691, 10711, 10739, 10753, 10781, 10799, 10831, 10859, 10883, 10909,
     10937, 10957, 10979, 11003, 11027, 11047] (by decide +kernel) pair h10369
  have h11681 : 11681 ≤ p := checked_chain (a := 11047) (finish := 11681) width
    [11071, 11093, 11119, 11131, 11159, 11177, 11197, 11213, 11239, 11261, 11287, 11311,
     11329, 11353, 11369, 11393, 11411, 11437, 11447, 11471, 11497, 11519, 11527, 11551,
     11579, 11597, 11621, 11633, 11657, 11681] (by decide +kernel) pair h11047
  have h12373 : 12373 ≤ p := checked_chain (a := 11681) (finish := 12373) width
    [11701, 11719, 11743, 11777, 11801, 11827, 11839, 11867, 11887, 11909, 11933, 11959,
     11987, 12011, 12037, 12049, 12073, 12101, 12119, 12143, 12163, 12197, 12211, 12239,
     12263, 12289, 12301, 12329, 12347, 12373] (by decide +kernel) pair h11681
  have h13093 : 13093 ≤ p := checked_chain (a := 12373) (finish := 13093) width
    [12401, 12421, 12437, 12457, 12479, 12503, 12527, 12553, 12577, 12601, 12619, 12647,
     12671, 12697, 12721, 12743, 12763, 12791, 12809, 12829, 12853, 12889, 12917, 12941,
     12967, 12983, 13009, 13037, 13063, 13093] (by decide +kernel) pair h12373
  have h13763 : 13763 ≤ p := checked_chain (a := 13093) (finish := 13763) width
    [13121, 13147, 13171, 13187, 13217, 13241, 13267, 13291, 13313, 13339, 13367, 13381,
     13399, 13421, 13441, 13469, 13487, 13513, 13537, 13553, 13577, 13597, 13619, 13633,
     13649, 13669, 13697, 13723, 13751, 13763] (by decide +kernel) pair h13093
  have h14437 : 14437 ≤ p := checked_chain (a := 13763) (finish := 14437) width
    [13789, 13807, 13831, 13859, 13883, 13907, 13933, 13963, 13967, 13997, 14011, 14033,
     14057, 14083, 14107, 14143, 14159, 14177, 14197, 14221, 14249, 14251, 14281, 14303,
     14327, 14347, 14369, 14389, 14411, 14437] (by decide +kernel) pair h13763
  have h15101 : 15101 ≤ p := checked_chain (a := 14437) (finish := 15101) width
    [14461, 14489, 14503, 14519, 14543, 14563, 14591, 14593, 14621, 14639, 14657, 14683,
     14699, 14723, 14747, 14771, 14797, 14821, 14843, 14869, 14897, 14923, 14951, 14969,
     14983, 15013, 15031, 15053, 15077, 15101] (by decide +kernel) pair h14437
  have h15773 : 15773 ≤ p := checked_chain (a := 15101) (finish := 15773) width
    [15121, 15149, 15173, 15199, 15227, 15241, 15269, 15289, 15313, 15331, 15359, 15383,
     15401, 15427, 15451, 15473, 15497, 15511, 15527, 15551, 15569, 15583, 15607, 15629,
     15649, 15671, 15683, 15727, 15749, 15773] (by decide +kernel) pair h15101
  have h16453 : 16453 ≤ p := checked_chain (a := 15773) (finish := 16453) width
    [15797, 15823, 15859, 15887, 15913, 15937, 15959, 15973, 16001, 16007, 16033, 16061,
     16087, 16111, 16139, 16141, 16183, 16193, 16217, 16231, 16253, 16273, 16301, 16319,
     16339, 16363, 16381, 16411, 16433, 16453] (by decide +kernel) pair h15773
  have h17099 : 17099 ≤ p := checked_chain (a := 16453) (finish := 17099) width
    [16481, 16493, 16519, 16547, 16573, 16603, 16631, 16657, 16673, 16699, 16703, 16729,
     16747, 16763, 16787, 16811, 16831, 16843, 16871, 16889, 16903, 16931, 16943, 16963,
     16987, 17011, 17033, 17053, 17077, 17099] (by decide +kernel) pair h16453
  have h17789 : 17789 ≤ p := checked_chain (a := 17099) (finish := 17789) width
    [17123, 17137, 17159, 17183, 17209, 17231, 17257, 17291, 17317, 17341, 17359, 17387,
     17401, 17419, 17443, 17471, 17497, 17519, 17539, 17551, 17579, 17599, 17627, 17657,
     17683, 17707, 17729, 17749, 17761, 17789] (by decide +kernel) pair h17099
  have h18451 : 18451 ≤ p := checked_chain (a := 17789) (finish := 18451) width
    [17807, 17827, 17851, 17863, 17891, 17911, 17939, 17959, 17987, 18013, 18041, 18061,
     18089, 18097, 18121, 18149, 18169, 18191, 18217, 18233, 18257, 18269, 18289, 18313,
     18341, 18367, 18379, 18401, 18427, 18451] (by decide +kernel) pair h17789
  exact checked_chain (a := 18451) (finish := 18869) width
    [18461, 18481, 18503, 18523, 18541, 18553, 18583, 18593, 18617, 18637, 18661, 18679,
     18701, 18719, 18743, 18757, 18773, 18797, 18803, 18839, 18859, 18869] (by decide +kernel) pair h18451

end PrimorialFirstPairs

theorem OMA.solution : OMA.R_oeis_a002110_R1_H2_R1.H1 := by
  intro n hn
  interval_cases n
  · exact ⟨_, _, PrimorialFirstPairs.first_0⟩
  · exact ⟨_, _, PrimorialFirstPairs.first_1⟩
  · exact ⟨_, _, PrimorialFirstPairs.first_2⟩
  · exact ⟨_, _, PrimorialFirstPairs.first_3⟩
