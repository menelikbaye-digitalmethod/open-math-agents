import OMAReductions.R_oeis_a036261_R1
import Mathlib

/-!
# oeis-a036261.R1.H1: Gilbreath rows 1 to 500 start with 1

The first 501 primes are listed and identified with `Nat.nth Nat.Prime`: each is prime, consecutive
entries have no prime strictly between them, and the count of primes below the k-th entry is k (all
by a trial-division test proved equal to Nat.Prime). The difference array is then computed row by
row on lists, `nxt` taking absolute differences of neighbours, and the kernel checks that rows 1 to
500 start with 1. An induction identifies the list rows with `gilbreath`.
-/

namespace A036261F

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

def cr (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => cr a d + if ptest (a+d) then 1 else 0

lemma count_eq (a d : ℕ) : Nat.count Nat.Prime (a+d) = Nat.count Nat.Prime a + cr a d := by
  induction d with
  | zero => simp [cr]
  | succ d ih =>
    rw [← add_assoc, Nat.count_succ, ih, cr, add_assoc]
    congr 2
    by_cases h : Nat.Prime (a+d)
    · simp [h, (ptest_iff _).mpr h]
    · have : ptest (a+d) = false := by
        cases e : ptest (a+d)
        · rfl
        · exact absurd ((ptest_iff _).mp e) h
      simp [h, this]

set_option maxRecDepth 100000 in
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chain : ∀ k, k < 500 → ptest (P.getD k 0) = true ∧ P.getD k 0 < P.getD (k + 1) 0 ∧
    cr (P.getD k 0 + 1) (P.getD (k + 1) 0 - P.getD k 0 - 1) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
lemma last : ptest (P.getD 500 0) = true ∧ P.getD 0 0 = 2 ∧ cr 0 2 = 0 := by decide +kernel

lemma cnt : ∀ k, k < 501 → Nat.count Nat.Prime (P.getD k 0) = k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [last.2.1]
    have := count_eq 0 2
    rw [zero_add, Nat.count_zero, zero_add, last.2.2] at this
    exact this
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3⟩ := chain k (by omega)
    have hp := (ptest_iff _).mp h1
    have e : P.getD (k + 1) 0 = (P.getD k 0 + 1) + (P.getD (k + 1) 0 - P.getD k 0 - 1) := by omega
    rw [e, count_eq, h3, add_zero, Nat.count_succ, ih (by omega), if_pos hp]

lemma isP (k : ℕ) (hk : k < 501) : (P.getD k 0).Prime := by
  rcases Nat.lt_or_ge k 500 with h | h
  · exact (ptest_iff _).mp (chain k h).1
  · rw [show k = 500 by omega]
    exact (ptest_iff _).mp last.1

lemma nthP (k : ℕ) (hk : k < 501) : Nat.nth Nat.Prime k = P.getD k 0 := by
  have h3 := Nat.nth_count (isP k hk)
  rwa [cnt k hk] at h3

def nxt : List ℕ → List ℕ
  | a :: b :: t => Nat.dist b a :: nxt (b :: t)
  | _ => []

lemma nxt_length : ∀ l : List ℕ, (nxt l).length = l.length - 1
  | a :: b :: t => by simp only [nxt, List.length_cons, nxt_length (b :: t)]; omega
  | [a] => rfl
  | [] => rfl

lemma nxt_get : ∀ (l : List ℕ) (j : ℕ), j + 1 < l.length →
    (nxt l).getD j 0 = Nat.dist (l.getD (j + 1) 0) (l.getD j 0)
  | a :: b :: t, 0, _ => rfl
  | a :: b :: t, j + 1, h => by
      simp only [nxt, List.getD_cons_succ]
      exact nxt_get (b :: t) j (by simp only [List.length_cons] at h ⊢; omega)
  | [a], j, h => by simp at h
  | [], j, h => by simp at h

set_option maxRecDepth 100000 in
lemma row_length (i : ℕ) : (nxt^[i] P).length = 501 - i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', nxt_length, ih]; omega

lemma row_eq : ∀ i j, i + j < 501 →
    OMA.S_oeis_a036261.gilbreath i j = (nxt^[i] P).getD j 0 := by
  intro i
  induction i with
  | zero => intro j hj; exact nthP j (by omega)
  | succ i ih =>
    intro j hj
    rw [Function.iterate_succ_apply', nxt_get _ _ (by rw [row_length]; omega),
      ← ih (j + 1) (by omega), ← ih j (by omega)]
    rfl

def chk : ℕ → List ℕ → Bool
  | 0, _ => true
  | k + 1, l => (nxt l).getD 0 0 == 1 && chk k (nxt l)

lemma chk_sound : ∀ k (l : List ℕ), chk k l = true → ∀ m, m < k → (nxt^[m + 1] l).getD 0 0 = 1 := by
  intro k
  induction k with
  | zero => intro l _ m hm; omega
  | succ k ih =>
    intro l h m hm
    simp only [chk, Bool.and_eq_true, beq_iff_eq] at h
    rcases m with _ | m
    · exact h.1
    · rw [Function.iterate_succ_apply]
      exact ih (nxt l) h.2 m (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_true : chk 500 P = true := by decide +kernel

end A036261F

theorem OMA.solution : OMA.R_oeis_a036261_R1.H1 := by
  intro n hn
  rw [A036261F.row_eq (n + 1) 0 (by omega)]
  exact A036261F.chk_sound 500 _ A036261F.chk_true n hn
