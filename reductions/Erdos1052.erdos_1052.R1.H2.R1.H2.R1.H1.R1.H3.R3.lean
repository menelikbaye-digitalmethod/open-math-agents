import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1

-- uses note #195115
-- This extends the singleton Fermat-layer analysis of jaredsaintaubin (PR 40490).
-- Known factors of Fermat numbers are from Keller's tables. The certificates
-- below verify the primality and divisibility assertions used in each chain.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (core_setup)

-- The two small prime factors 3 and 5 are already supplied by 5+1 and 19+1.
-- No other simple prime in P can supply either one a second time.
lemma prime_support {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) :
    ∃ P : Finset ℕ,
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2 ^ padicValNat 2 n + 1 → p ∉ S → p ∈ P) ∧
      (∀ p q : ℕ, p ∈ P → q.Prime → q ≠ 2 → q ∣ p + 1 → q ∉ S → q ∈ P) ∧
      (∀ p ∈ P, 3 ∣ p + 1 → p = 5) ∧
      (∀ p ∈ P, 5 ∣ p + 1 → p = 19) ∧
      (∀ p ∈ P, p < 152 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31) := by
  obtain ⟨_, hlarge, K, K', P, hP, hK, _, E, hmem⟩ := core_setup hn hS hadm hprod h2
  obtain ⟨edge, seed, unique_parent, _⟩ := facts hP hK E
  have outside (p : ℕ) (hp : p < 2100) : p ∉ S := fun h => (hlarge p h).not_gt hp
  have five := (hmem 5).mpr ⟨by decide, by decide, h5, outside 5 (by decide)⟩
  have nineteen := (hmem 19).mpr ⟨by decide, by decide, h19, outside 19 (by decide)⟩
  exact ⟨P, fun p hp hodd hd h => seed p hp hodd h hd,
    fun p q hp hq hodd hd h => edge q hq hodd h p hp hd,
    fun p hp hd => unique_parent 3 (by decide) (by decide) (outside 3 (by decide))
      p hp 5 five hd (by decide),
    fun p hp hd => unique_parent 5 (by decide) (by decide) (outside 5 (by decide))
      p hp 19 nineteen hd (by decide),
    fun p hp hlt => hsmall p (hP p hp).1 ((hmem p).mp hp).2.2.1 hlt⟩

lemma fermat_factor_large {k p : ℕ} (hk : 1 < k) (hp : p.Prime)
    (hd : p ∣ Nat.fermatNumber k) : 5 < p := by
  obtain ⟨b, hb⟩ := Nat.fermat_primeFactors_one_lt k p hk hp hd
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
    exact hp.ne_one hb
  have hmul := Nat.mul_le_mul_right (2 ^ (k + 2)) (show 1 ≤ b by omega)
  have hpow : 8 ≤ (2 : ℕ) ^ (k + 2) :=
    (show 8 ≤ (2 : ℕ) ^ 3 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [one_mul] at hmul
  omega

lemma fermat_two_mod_three {k : ℕ} (hk : 1 ≤ k) : Nat.fermatNumber k % 3 = 2 := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have h : (2 : ℕ) ^ (2 ^ (i + 1)) % 3 = 1 := by
    rw [pow_succ', pow_mul, Nat.pow_mod]
    norm_num
  unfold Nat.fermatNumber
  omega

lemma fermat_dvd_seed {a k t : ℕ} (ha : a = 2 ^ k * t) (ht : Odd t) :
    Nat.fermatNumber k ∣ 2 ^ a + 1 := by
  have h := ht.nat_add_dvd_pow_add_pow ((2 : ℕ) ^ (2 ^ k)) 1
  rwa [one_pow, ← pow_mul, ← ha] at h

lemma low_layer_residue {k t : ℕ} (hk : k < 6) (ht : Odd t)
    (h16 : 16 ∣ 2 ^ k * t) (h64 : (2 ^ k * t) % 64 ≠ 32) :
    (2 ^ k * t) % 32 = 16 := by
  obtain ⟨v, rfl⟩ := ht
  interval_cases k <;> norm_num only [Nat.reducePow, one_mul] at h16 h64 ⊢ <;> omega

lemma odd_multiple_of_remainder {a d : ℕ} (h : a % (2 * d) = d) :
    a = d * (2 * (a / (2 * d)) + 1) := by
  have he := Nat.div_add_mod a (2 * d)
  rw [h] at he
  linarith

-- Modular powering keeps even the checks for the highest layers small.
lemma divides_fermat_of_residue {q k : ℕ} (h : (2 : ZMod q) ^ (2 ^ k : ℕ) = -1) :
    q ∣ Nat.fermatNumber k := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  unfold Nat.fermatNumber
  push_cast
  rw [h, neg_add_cancel]

-- The individual factor of the admissibility product already bounds the size
-- of the entire set. This gives a uniform bound in each fixed Fermat layer.
lemma cardinal_bound {S : Finset ℕ} {p : ℕ} (hp : p ∈ S)
    (hs : ∀ q ∈ S, S.card + 3 ≤ q)
    (hprod : ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    2101 * (S.card + 3) ≤ 4 * (p + 1) := by
  have hle (q : ℕ) (hq : q ∈ S) : (S.card : ℚ) + 3 ≤ q := by exact_mod_cast hs q hq
  have hcard : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
  have hone (q : ℕ) (hq : q ∈ S) : 1 ≤ ((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)) := by
    have := hle q hq
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hsub : ({p} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hp
  have h := Finset.prod_le_prod_of_subset_of_one_le
    (f := fun q : ℕ => ((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) hsub
    (fun q hq => (hone q (hsub hq)).trans' (by norm_num)) (fun q hq _ => hone q hq)
  rw [Finset.prod_singleton] at h
  have hlim := h.trans hprod
  have := hle p hp
  rw [div_le_iff₀ (by linarith)] at hlim
  exact_mod_cast (show 2101 * ((S.card : ℚ) + 3) ≤ 4 * ((p : ℚ) + 1) by linarith)

-- Every prime certified here is checked by Lucas' theorem in Mathlib.
lemma certify_prime {p a : ℕ} (fs : List (ℕ × ℕ))
    (hprod : (fs.map (fun f => f.1 ^ f.2)).prod = p - 1)
    (hprimes : ∀ f ∈ fs, Nat.Prime f.1) (hall : (a : ZMod p) ^ (p - 1) = 1)
    (htest : ∀ f ∈ fs, (a : ZMod p) ^ ((p - 1) / f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) hall
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨v, hv, hqv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hv
  exact (Nat.prime_dvd_prime_iff_eq hq (hprimes f hf)).mp (hq.dvd_of_dvd_pow hqv) ▸ htest f hf


lemma prime_274177 : Nat.Prime 274177 := by
  apply certify_prime (a := 5) [(2, 8), (3, 2), (7, 1), (17, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_137089 : Nat.Prime 137089 := by
  apply certify_prime (a := 11) [(2, 7), (3, 2), (7, 1), (17, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_6939437 : Nat.Prime 6939437 := by
  apply certify_prime (a := 2) [(2, 2), (7, 1), (139, 1), (1783, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_55515497 : Nat.Prime 55515497 := by
  apply certify_prime (a := 3) [(2, 3), (6939437, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by norm_num)
    · exact prime_6939437
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_733803839347 : Nat.Prime 733803839347 := by
  apply certify_prime (a := 2) [(2, 1), (3, 1), (2203, 1), (55515497, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_55515497
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply certify_prime (a := 21) [(2, 9), (3, 5), (5, 1), (12497, 1), (733803839347, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_733803839347
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_933019 : Nat.Prime 933019 := by
  apply certify_prime (a := 3) [(2, 1), (3, 1), (23, 1), (6761, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_1677019 : Nat.Prime 1677019 := by
  apply certify_prime (a := 2) [(2, 1), (3, 1), (7, 1), (39929, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_324942424281449593 : Nat.Prime 324942424281449593 := by
  apply certify_prime (a := 5) [(2, 3), (3, 1), (17, 1), (509, 1), (933019, 1), (1677019, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_933019
    · exact prime_1677019
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_407477800048937789623 : Nat.Prime 407477800048937789623 := by
  apply certify_prime (a := 3) [(2, 1), (3, 1), (11, 1), (19, 1), (324942424281449593, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_324942424281449593
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_876769 : Nat.Prime 876769 := by
  apply certify_prime (a := 7) [(2, 5), (3, 1), (9133, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_31618624099079 : Nat.Prime 31618624099079 := by
  apply certify_prime (a := 17) [(2, 1), (1789, 1), (10079, 1), (876769, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_876769
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_10608557 : Nat.Prime 10608557 := by
  apply certify_prime (a := 2) [(2, 2), (7, 1), (223, 1), (1699, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_100297 : Nat.Prime 100297 := by
  apply certify_prime (a := 13) [(2, 3), (3, 2), (7, 1), (199, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_1604753 : Nat.Prime 1604753 := by
  apply certify_prime (a := 3) [(2, 4), (100297, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by norm_num)
    · exact prime_100297
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_41723579 : Nat.Prime 41723579 := by
  apply certify_prime (a := 2) [(2, 1), (13, 1), (1604753, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_1604753
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_83447159 : Nat.Prime 83447159 := by
  apply certify_prime (a := 11) [(2, 1), (41723579, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by norm_num)
    · exact prime_41723579
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_25353082741699 : Nat.Prime 25353082741699 := by
  apply certify_prime (a := 2) [(2, 1), (3, 2), (16879, 1), (83447159, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_83447159
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_10948139 : Nat.Prime 10948139 := by
  apply certify_prime (a := 2) [(2, 1), (23, 1), (29, 2), (283, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_6130957841 : Nat.Prime 6130957841 := by
  apply certify_prime (a := 3) [(2, 4), (5, 1), (7, 1), (10948139, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_10948139
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_220714482277 : Nat.Prime 220714482277 := by
  apply certify_prime (a := 5) [(2, 2), (3, 2), (6130957841, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_6130957841
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_9243081088796207 : Nat.Prime 9243081088796207 := by
  apply certify_prime (a := 5) [(2, 1), (20939, 1), (220714482277, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_220714482277
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_1057372046781162536274034354686893329625329 : Nat.Prime 1057372046781162536274034354686893329625329 := by
  apply certify_prime (a := 11) [(2, 4), (3, 1), (8861, 1), (10608557, 1), (25353082741699, 1), (9243081088796207, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_10608557
    · exact prime_25353082741699
    · exact prime_9243081088796207
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_93461639715357977769163558199606896584051237541638188580280321 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 := by
  apply certify_prime (a := 43) [(2, 11), (3, 1), (5, 1), (7, 1), (13, 1), (31618624099079, 1), (1057372046781162536274034354686893329625329, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_31618624099079
    · exact prime_1057372046781162536274034354686893329625329
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_131032285291 : Nat.Prime 131032285291 := by
  apply certify_prime (a := 2) [(2, 1), (3, 2), (5, 1), (32363, 1), (44987, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_6813678835133 : Nat.Prime 6813678835133 := by
  apply certify_prime (a := 2) [(2, 2), (13, 1), (131032285291, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_131032285291
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_6487031809 : Nat.Prime 6487031809 := by
  apply certify_prime (a := 7) [(2, 14), (3, 2), (29, 1), (37, 1), (41, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_319489 : Nat.Prime 319489 := by
  apply certify_prime (a := 23) [(2, 13), (3, 1), (13, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_553309 : Nat.Prime 553309 := by
  apply certify_prime (a := 6) [(2, 2), (3, 1), (7, 2), (941, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_9959563 : Nat.Prime 9959563 := by
  apply certify_prime (a := 2) [(2, 1), (3, 2), (553309, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_553309
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_518411 : Nat.Prime 518411 := by
  apply certify_prime (a := 2) [(2, 1), (5, 1), (47, 1), (1103, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_2937316727 : Nat.Prime 2937316727 := by
  apply certify_prime (a := 5) [(2, 1), (2833, 1), (518411, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_518411
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_761145015334071629 : Nat.Prime 761145015334071629 := by
  apply certify_prime (a := 2) [(2, 2), (13, 1), (1439, 1), (3463, 1), (2937316727, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_2937316727
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_188107 : Nat.Prime 188107 := by
  apply certify_prime (a := 3) [(2, 1), (3, 1), (107, 1), (293, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_5613799 : Nat.Prime 5613799 := by
  apply certify_prime (a := 15) [(2, 1), (3, 1), (179, 1), (5227, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_643620696810643 : Nat.Prime 643620696810643 := by
  apply certify_prime (a := 2) [(2, 1), (3, 2), (127, 1), (50153, 1), (5613799, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_5613799
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_8717008205877092841673 : Nat.Prime 8717008205877092841673 := by
  apply certify_prime (a := 10) [(2, 3), (3, 2), (188107, 1), (643620696810643, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_188107
    · exact prime_643620696810643
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 := by
  apply certify_prime (a := 5) [(2, 16), (3, 3), (9959563, 1), (761145015334071629, 1), (8717008205877092841673, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_9959563
    · exact prime_761145015334071629
    · exact prime_8717008205877092841673
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_845309 : Nat.Prime 845309 := by
  apply certify_prime (a := 2) [(2, 2), (17, 1), (31, 1), (401, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_9661881871 : Nat.Prime 9661881871 := by
  apply certify_prime (a := 11) [(2, 1), (3, 2), (5, 1), (127, 1), (845309, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_845309
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_1715533 : Nat.Prime 1715533 := by
  apply certify_prime (a := 11) [(2, 2), (3, 1), (7, 1), (13, 1), (1571, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_603867617 : Nat.Prime 603867617 := by
  apply certify_prime (a := 3) [(2, 5), (11, 1), (1715533, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_1715533
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_1214251009 : Nat.Prime 1214251009 := by
  apply certify_prime (a := 7) [(2, 21), (3, 1), (193, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_825753601 : Nat.Prime 825753601 := by
  apply certify_prime (a := 23) [(2, 19), (3, 2), (5, 2), (7, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_2821517 : Nat.Prime 2821517 := by
  apply certify_prime (a := 2) [(2, 2), (449, 1), (1571, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_31065037602817 : Nat.Prime 31065037602817 := by
  apply certify_prime (a := 5) [(2, 19), (3, 1), (7, 1), (2821517, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_2821517
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_646730219521 : Nat.Prime 646730219521 := by
  apply certify_prime (a := 93) [(2, 21), (3, 2), (5, 1), (7, 1), (11, 1), (89, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_323365109761 : Nat.Prime 323365109761 := by
  apply certify_prime (a := 23) [(2, 20), (3, 2), (5, 1), (7, 1), (11, 1), (89, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_161682554881 : Nat.Prime 161682554881 := by
  apply certify_prime (a := 31) [(2, 19), (3, 2), (5, 1), (7, 1), (11, 1), (89, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_114689 : Nat.Prime 114689 := by
  apply certify_prime (a := 3) [(2, 14), (7, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_26017793 : Nat.Prime 26017793 := by
  apply certify_prime (a := 3) [(2, 16), (397, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_63766529 : Nat.Prime 63766529 := by
  apply certify_prime (a := 13) [(2, 16), (7, 1), (139, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_211153 : Nat.Prime 211153 := by
  apply certify_prime (a := 5) [(2, 4), (3, 1), (53, 1), (83, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_190274191361 : Nat.Prime 190274191361 := by
  apply certify_prime (a := 3) [(2, 14), (5, 1), (11, 1), (211153, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_211153
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_184511 : Nat.Prime 184511 := by
  apply certify_prime (a := 13) [(2, 1), (5, 1), (18451, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_369023 : Nat.Prime 369023 := by
  apply certify_prime (a := 5) [(2, 1), (184511, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by norm_num)
    · exact prime_184511
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_29521841 : Nat.Prime 29521841 := by
  apply certify_prime (a := 3) [(2, 4), (5, 1), (369023, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_369023
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_1256132134125569 : Nat.Prime 1256132134125569 := by
  apply certify_prime (a := 3) [(2, 14), (7, 2), (53, 1), (29521841, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_29521841
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide


-- When a singleton is possible its unique member z divides the Fermat number
-- and is 2 modulo 3. Each chain below would force a different repeated prime.
lemma no_singleton_layers {k z : ℕ} {P : Finset ℕ} (hk : 6 ≤ k) (hk' : k ≤ 19)
    (hz : z.Prime) (hzF : z ∣ Nat.fermatNumber k) (hz3 : z % 3 = 2)
    (seed : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ Nat.fermatNumber k → p ∈ P)
    (edge : ∀ p q : ℕ, p ∈ P → q.Prime → q ≠ 2 → q ≠ z → q ∣ p+1 → q ∈ P)
    (three : ∀ p ∈ P, 3 ∣ p+1 → p = 5) (five : ∀ p ∈ P, 5 ∣ p+1 → p = 19)
    (small : ∀ p ∈ P, p < 152 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31) :
    False := by
  obtain ⟨u, hu⟩ := Nat.fermat_primeFactors_one_lt k z (by omega) hz hzF
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
    exact hz.ne_one hu
  have hmul := Nat.mul_le_mul_right (2 ^ (k + 2)) (show 1 ≤ u by omega)
  have hpow : 256 ≤ (2 : ℕ) ^ (k + 2) :=
    (show 256 ≤ (2 : ℕ) ^ 8 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [one_mul] at hmul
  have hzbig : 256 < z := by omega
  clear hu hu0 hpow hmul u
  have off (p : ℕ) (h : p % 3 ≠ 2 ∨ ¬ p ∣ Nat.fermatNumber k) : p ≠ z := by
    rintro rfl
    exact h.elim (fun h => h hz3) (fun h => h hzF)
  have divides_block (d : ℕ) (hd : d ∣ Nat.fermatNumber k) (h3 : d % 3 = 2) : z ∣ d := by
    obtain ⟨p, hp, hpd, hp3⟩ := exists_prime_mod3 _ h3
    by_contra hzd
    have hne : p ≠ z := fun e => hzd (e ▸ hpd)
    have hlarge := fermat_factor_large (by omega : 1 < k) hp (hpd.trans hd)
    have he := three p (seed p hp (by omega) hne (hpd.trans hd)) (by omega)
    omega
  interval_cases k
  · have h0 := seed 274177 prime_274177 (by decide) (off _ (Or.inl (by decide)))
      (divides_fermat_of_residue (by norm_num only [Nat.reducePow]; reduce_mod_char))
    have h1 := edge _ 137089 h0 prime_137089 (by decide) (off _ (Or.inl (by decide))) (by decide)
    have he := five _ h1 (by decide)
    norm_num at he
  · have h0 := seed 5704689200685129054721 prime_5704689200685129054721 (by decide) (off _ (Or.inl (by decide)))
      (divides_fermat_of_residue (by norm_num only [Nat.reducePow]; reduce_mod_char))
    have h1 := edge _ 407477800048937789623 h0 prime_407477800048937789623 (by decide) (off _ (Or.inl (by decide))) (by decide)
    have hq := edge _ 59 h1 (by decide) (by decide) (by omega) (by decide)
    have he := small _ hq (by decide)
    norm_num at he
  · have h0 := seed 93461639715357977769163558199606896584051237541638188580280321 prime_93461639715357977769163558199606896584051237541638188580280321 (by decide) (off _ (Or.inl (by decide)))
      (divides_fermat_of_residue (by norm_num only [Nat.reducePow]; reduce_mod_char))
    have h1 := edge _ 6813678835133 h0 prime_6813678835133 (by decide) (off _ (Or.inr (by decide +kernel))) (by decide)
    have he := three _ h1 (by decide)
    norm_num at he
  · have hu := divides_block 2424833 (divides_fermat_of_residue (by norm_num only [Nat.reducePow]; reduce_mod_char)) (by decide)
    have hv := divides_block 7455602825647884208337395736200454918783366342657 (divides_fermat_of_residue (by norm_num only [Nat.reducePow]; reduce_mod_char)) (by decide)
    have h := Nat.dvd_gcd hu hv
    rw [show Nat.gcd 2424833 7455602825647884208337395736200454918783366342657 = 1 from by decide] at h
    exact hz.not_dvd_one h
  · have h0 := seed 6487031809 prime_6487031809 (by decide) (off _ (Or.inl (by decide)))
      (divides_fermat_of_residue (by norm_num only [Nat.reducePow]; reduce_mod_char))
    have he := five _ h0 (by decide)
    norm_num at he
  · have h0 := seed 319489 prime_319489 (by decide) (off _ (Or.inl (by decide)))
      (divides_fermat_of_residue (by norm_num only [Nat.reducePow]; reduce_mod_char))
    have hq := edge _ 43 h0 (by decide) (by decide) (by omega) (by decide)
    have he := small _ hq (by decide)
    norm_num at he
  · have hu := divides_block 114689 (divides_fermat_of_residue (by norm_num only [Nat.reducePow]; reduce_mod_char)) (by decide)
    have hv := divides_block 26017793 (divides_fermat_of_residue (by norm_num only [Nat.reducePow]; reduce_mod_char)) (by decide)
    have h := Nat.dvd_gcd hu hv
    rw [show Nat.gcd 114689 26017793 = 1 from by decide] at h
    exact hz.not_dvd_one h
  · have hu := divides_block 2710954639361 (divides_fermat_of_residue (by norm_num only [Nat.reducePow]; reduce_mod_char)) (by decide)
    have hv := divides_block 2663848877152141313 (divides_fermat_of_residue (by norm_num only [Nat.reducePow]; reduce_mod_char)) (by decide)
    have h := Nat.dvd_gcd hu hv
    rw [show Nat.gcd 2710954639361 2663848877152141313 = 1 from by decide] at h
    exact hz.not_dvd_one h
  · have h0 := seed 116928085873074369829035993834596371340386703423373313 prime_116928085873074369829035993834596371340386703423373313 (by decide) (off _ (Or.inl (by decide)))
      (divides_fermat_of_residue (by norm_num only [Nat.reducePow]; reduce_mod_char))
    have h1 := edge _ 9661881871 h0 prime_9661881871 (by decide) (off _ (Or.inl (by decide))) (by decide)
    have h2 := edge _ 603867617 h1 prime_603867617 (by decide) (off _ (Or.inr (by decide +kernel))) (by decide)
    have he := three _ h2 (by decide)
    norm_num at he
  · have h0 := seed 1214251009 prime_1214251009 (by decide) (off _ (Or.inl (by decide)))
      (divides_fermat_of_residue (by norm_num only [Nat.reducePow]; reduce_mod_char))
    have hq := edge _ 17 h0 (by decide) (by decide) (by omega) (by decide)
    have he := small _ hq (by decide)
    norm_num at he
  · have h0 := seed 825753601 prime_825753601 (by decide) (off _ (Or.inl (by decide)))
      (divides_fermat_of_residue (by norm_num only [Nat.reducePow]; reduce_mod_char))
    have hq := edge _ 113 h0 (by decide) (by decide) (by omega) (by decide)
    have he := small _ hq (by decide)
    norm_num at he
  · have h0 := seed 31065037602817 prime_31065037602817 (by decide) (off _ (Or.inl (by decide)))
      (divides_fermat_of_residue (by norm_num only [Nat.reducePow]; reduce_mod_char))
    have hq := edge _ 67 h0 (by decide) (by decide) (by omega) (by decide)
    have he := small _ hq (by decide)
    norm_num at he
  · have hu := divides_block 13631489 (divides_fermat_of_residue (by norm_num only [Nat.reducePow]; reduce_mod_char)) (by decide)
    have hv := divides_block 81274690703860512587777 (divides_fermat_of_residue (by norm_num only [Nat.reducePow]; reduce_mod_char)) (by decide)
    have h := Nat.dvd_gcd hu hv
    rw [show Nat.gcd 13631489 81274690703860512587777 = 1 from by decide] at h
    exact hz.not_dvd_one h
  · have h0 := seed 646730219521 prime_646730219521 (by decide) (off _ (Or.inl (by decide)))
      (divides_fermat_of_residue (by norm_num only [Nat.reducePow]; reduce_mod_char))
    have h1 := edge _ 323365109761 h0 prime_323365109761 (by decide) (off _ (Or.inl (by decide))) (by decide)
    have h2 := edge _ 161682554881 h1 prime_161682554881 (by decide) (off _ (Or.inl (by decide))) (by decide)
    have hq := edge _ 149 h2 (by decide) (by decide) (by omega) (by decide)
    have he := small _ hq (by decide)
    norm_num at he

-- The small-kernel branch avoids a full consecutive interval of Fermat layers.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n →
    S.card ≤ 1 →
    ((padicValNat 2 n % 32 = 16 ∧ S = {65537}) ∨
      (1048576 ∣ padicValNat 2 n ∧ ∀ z ∈ S, 4194304 ∣ z - 1)) →
    padicValNat 2 n ≤ A

-- In layer 12 five explicit prime squares are forced simultaneously.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n →
    2 ≤ S.card →
    (∀ k t p : ℕ, 1 < k → Odd t → padicValNat 2 n = 2 ^ k * t →
      p.Prime → p ∣ Nat.fermatNumber k → p % 3 = 2 →
      p ∈ S ∧ 2101 * (S.card + 3) ≤ 4 * (p + 1)) →
    (padicValNat 2 n % 8192 = 4096 →
      ({114689, 26017793, 63766529, 190274191361, 1256132134125569} : Finset ℕ) ⊆ S) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hsq S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h607
  by_cases hzero : padicValNat 2 n = 0
  · simp [hzero]
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (Nat.pos_of_ne_zero hzero)
  obtain ⟨P, seed, edge, three, five, small⟩ := prime_support hn hS hadm hprod h2 h5 h19 hsmall
  by_cases hc : S.card ≤ 1
  · apply (le_max_left A B).trans'
    apply hA n hn hsq S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h607 hc
    obtain ⟨k, t, ht, he⟩ := Nat.exists_eq_two_pow_mul_odd hzero
    by_cases low : k < 6
    · left
      have hr : padicValNat 2 n % 32 = 16 := by
        rw [he] at h16 h64 ⊢
        exact low_layer_residue low ht h16 h64
      have hrep : padicValNat 2 n = 2 ^ 4 * (2 * (padicValNat 2 n / 32) + 1) :=
        odd_multiple_of_remainder (d := 16) hr
      have hdiv := fermat_dvd_seed hrep (show Odd (2 * (padicValNat 2 n / 32) + 1) from ⟨_, rfl⟩)
      have hmem : 65537 ∈ S := by
        by_contra h
        have hp := seed 65537 (by norm_num) (by decide)
          ((show 65537 ∣ Nat.fermatNumber 4 by decide).trans hdiv) h
        exact (by decide : (65537 : ℕ) ≠ 5) (three _ hp (by decide))
      refine ⟨hr, Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hmem)⟩
      intro p hp
      exact Finset.mem_singleton.mpr (Finset.card_le_one_iff.mp hc hp hmem)
    have hge : 6 ≤ k := le_of_not_gt low
    have hk2 : 1 < k := lt_of_lt_of_le (by decide : 1 < 6) hge
    have hd := fermat_dvd_seed he ht
    obtain ⟨z, hzp, hzF, hz3⟩ := exists_prime_mod3 _ (fermat_two_mod_three hk2.le)
    have hzgt := fermat_factor_large hk2 hzp hzF
    have hzS : z ∈ S := by
      by_contra h
      have hodd := (lt_trans (by decide : 2 < 5) hzgt).ne'
      have hsucc : 3 ∣ z + 1 := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hz3])
      exact hzgt.ne' (three z (seed z hzp hodd (hzF.trans hd) h) hsucc)
    have outside (p : ℕ) (h : p ≠ z) : p ∉ S :=
      fun hp => h (Finset.card_le_one_iff.mp hc hp hzS)
    by_cases high : 20 ≤ k
    · right
      refine ⟨(pow_dvd_pow (2 : ℕ) high).trans ⟨t, he⟩, ?_⟩
      intro p hp
      have heq := Finset.card_le_one_iff.mp hc hp hzS
      rw [heq]
      obtain ⟨b, hb⟩ := Nat.fermat_primeFactors_one_lt k z hk2 hzp hzF
      apply (pow_dvd_pow (2 : ℕ) (Nat.add_le_add_right high 2)).trans
      exact ⟨b, by rw [hb, Nat.add_sub_cancel, mul_comm]⟩
    exfalso
    exact no_singleton_layers hge (Nat.le_of_lt_succ (lt_of_not_ge high)) hzp hzF hz3
      (fun p hp h2p ne hd' => seed p hp h2p (hd'.trans hd) (outside p ne))
      (fun p q hp hq h2q ne hd' => edge p q hp hq h2q hd' (outside q ne))
      three five small
  · apply (le_max_right A B).trans'
    apply hB n hn hsq S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h607 (lt_of_not_ge hc)
    · intro k t p hk ht he hp hF hp3
      have hgt := fermat_factor_large hk hp hF
      have hmem : p ∈ S := by
        by_contra h
        have hodd := (lt_trans (by decide : 2 < 5) hgt).ne'
        have hsucc : 3 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hp3])
        exact hgt.ne' (three p (seed p hp hodd (hF.trans (fermat_dvd_seed he ht)) h) hsucc)
      exact ⟨hmem, cardinal_bound hmem (fun q hq => (hadm q hq).2) hprod⟩
    intro hmod
    have he : padicValNat 2 n = 2 ^ 12 * (2 * (padicValNat 2 n / 8192) + 1) :=
      odd_multiple_of_remainder (d := 4096) hmod
    have hd := fermat_dvd_seed he (show Odd (2 * (padicValNat 2 n / 8192) + 1) from ⟨_, rfl⟩)
    have force (p : ℕ) (hp : p.Prime) (hbig : 5 < p) (hdiv : p ∣ Nat.fermatNumber 12)
        (hmod3 : 3 ∣ p + 1) : p ∈ S := by
      by_contra h
      have hodd := (lt_trans (by decide : 2 < 5) hbig).ne'
      exact hbig.ne' (three p (seed p hp hodd (hdiv.trans hd) h) hmod3)
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact force _ prime_114689 (by decide) (by decide +kernel) (by decide)
    · exact force _ prime_26017793 (by decide) (by decide +kernel) (by decide)
    · exact force _ prime_63766529 (by decide) (by decide +kernel) (by decide)
    · exact force _ prime_190274191361 (by decide) (by decide +kernel) (by decide)
    · exact force _ prime_1256132134125569 (by decide) (by decide +kernel) (by decide)


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3
