import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-!
# Restrictions on the repeated prime 3967 in the 607 branch

If 3967 has exponent 16 modulo 32, the three odd factors used below must all
be repeated and equal 1 modulo 3. This would exhaust the four available slots,
although a Fermat divisor equal to 2 modulo 3 needs one slot. For exponent 32
modulo 64, four additional repeated primes are forced directly. For exponent
1024 modulo 2048, the only candidate for the Fermat divisor is 77670401, which
cannot divide any eligible Fermat number. All prime and modular certificates
are checked in this file. The two small congruence obstructions use the unique
suppliers of 5 and 7.

The Fermat sieve of PR #42691 extends after adjoining 3967 and 31 to the
support used by its propagation lemmas. Their successors have no other odd
prime factors. The proof certificates for that sieve are included below.
The remaining two claims concern uniform bounds on the valuation of 2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3

open Finset

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_prime_mod3)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (core_setup)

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



theorem lift_fermat_sieve {k z : ℕ} {P C : Finset ℕ} (hk : 6 ≤ k) (hK : k ≤ 19)
    (hz : z.Prime) (hf : z ∣ Nat.fermatNumber k) (hm : z % 3 = 2)
    (seed : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ Nat.fermatNumber k → p ∉ C → p ∈ P)
    (edge : ∀ p q : ℕ, p ∈ P → q.Prime → q ≠ 2 → q ≠ z → q ∣ p+1 → q ∉ C → q ∈ P)
    (closed : ∀ p ∈ C, ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ C)
    (three : ∀ p ∈ P ∪ C, 3 ∣ p+1 → p = 5)
    (five : ∀ p ∈ P ∪ C, 5 ∣ p+1 → p = 19)
    (small : ∀ p ∈ P ∪ C, p < 152 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31) :
    False := by
  apply no_singleton_layers (P := P ∪ C) hk hK hz hf hm _ _ three five small
  · intro p hp h2 hne hd
    by_cases h : p ∈ C
    · exact mem_union_right _ h
    · exact mem_union_left _ (seed p hp h2 hne hd h)
  · intro p q hp hq h2 hne hd
    by_cases h : q ∈ C
    · exact mem_union_right _ h
    · rcases mem_union.mp hp with hp | hp
      · exact mem_union_left _ (edge p q hp hq h2 hne hd h)
      · exact (h (closed p hp q hq h2 hd)).elim

private theorem component_3967_closed :
    ∀ p ∈ ({3967,31} : Finset ℕ), ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 →
      q ∈ ({3967,31} : Finset ℕ) := by
  intro p hp q hq hn hd
  simp only [mem_insert, mem_singleton] at hp ⊢
  have h2 : ¬q ∣ 2 := fun h => hn ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  rcases hp with rfl | rfl
  · change q ∣ 3968 at hd
    rw [show 3968 = 2^7 * 31 by decide] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact (h2 (hq.dvd_of_dvd_pow h)).elim
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 31)).mp h)
  · change q ∣ 32 at hd
    rw [show 32 = 2^5 by decide] at hd
    exact (h2 (hq.dvd_of_dvd_pow hd)).elim

theorem two_repeated_3967_layers {k z : ℕ} {P : Finset ℕ}
    (hk : 6 ≤ k) (hK : k ≤ 19) (hz : z.Prime) (hf : z ∣ Nat.fermatNumber k) (hm : z % 3 = 2)
    (seed : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ Nat.fermatNumber k → p ≠ 3967 → p ∈ P)
    (edge : ∀ p q : ℕ, p ∈ P → q.Prime → q ≠ 2 → q ≠ z → q ∣ p+1 → q ≠ 3967 → q ∈ P)
    (three : ∀ p ∈ P, 3 ∣ p+1 → p = 5)
    (five : ∀ p ∈ P, 5 ∣ p+1 → p = 19)
    (small : ∀ p ∈ P, p < 152 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31) : False := by
  apply lift_fermat_sieve (P := P) (C := {3967,31}) hk hK hz hf hm
    (fun p hp h2 hn hd hout => seed p hp h2 hn hd (fun h => hout (mem_insert.mpr (Or.inl h))))
    (fun p q hp hq h2 hn hd hout => edge p q hp hq h2 hn hd (fun h => hout (mem_insert.mpr (Or.inl h))))
    component_3967_closed
  · intro p hp hd
    rcases mem_union.mp hp with hp | hp
    · exact three p hp hd
    · simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;> norm_num at hd
  · intro p hp hd
    rcases mem_union.mp hp with hp | hp
    · exact five p hp hd
    · simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;> norm_num at hd
  · intro p hp hlt
    rcases mem_union.mp hp with hp | hp
    · exact small p hp hlt
    · simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · norm_num at hlt
      · decide

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

theorem residue_with_3967 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ n → p < 152 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31)
    (h16 : 16 ∣ padicValNat 2 n) (h64 : padicValNat 2 n % 64 ≠ 32)
    (hzero : padicValNat 2 n ≠ 0) (hc : (S.erase 3967).card ≤ 1) :
    (padicValNat 2 n % 32 = 16 ∧ S.erase 3967 = {65537}) ∨
      (1048576 ∣ padicValNat 2 n ∧ ∀ z ∈ S.erase 3967, 4194304 ∣ z-1) := by
  classical
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (Nat.pos_of_ne_zero hzero)
  obtain ⟨P, seed, edge, three, five, small⟩ := prime_support hn hS hadm hprod h2 h5 h19 hsmall
  obtain ⟨k, t, ht, he⟩ := Nat.exists_eq_two_pow_mul_odd hzero
  by_cases low : k < 6
  · left
    have hr : padicValNat 2 n % 32 = 16 := by
      rw [he] at h16 h64 ⊢
      exact low_layer_residue low ht h16 h64
    have hrep : padicValNat 2 n = 2^4*(2*(padicValNat 2 n/32)+1) :=
      odd_multiple_of_remainder (d := 16) hr
    have hd := fermat_dvd_seed hrep (show Odd (2*(padicValNat 2 n/32)+1) from ⟨_,rfl⟩)
    have hmem : 65537 ∈ S.erase 3967 := by
      apply mem_erase.mpr
      refine ⟨by decide, ?_⟩
      by_contra h
      have hp := seed 65537 (by norm_num) (by decide)
        ((show 65537 ∣ Nat.fermatNumber 4 by decide).trans hd) h
      exact (by decide : (65537 : ℕ) ≠ 5) (three _ hp (by decide))
    refine ⟨hr, Finset.Subset.antisymm ?_ (singleton_subset_iff.mpr hmem)⟩
    exact fun p hp => mem_singleton.mpr (card_le_one_iff.mp hc hp hmem)
  have hge : 6 ≤ k := le_of_not_gt low
  have hk2 : 1 < k := lt_of_lt_of_le (by decide : 1 < 6) hge
  have hd := fermat_dvd_seed he ht
  obtain ⟨z, hp, hf, hm⟩ := exists_prime_mod3 _ (fermat_two_mod_three hk2.le)
  have hlarge := fermat_factor_large hk2 hp hf
  have hmem : z ∈ S.erase 3967 := by
    apply mem_erase.mpr
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact (by decide : 3967 % 3 ≠ 2) hm
    · by_contra h
      have hs := seed z hp (lt_trans (by decide : 2 < 5) hlarge).ne' (hf.trans hd) h
      exact hlarge.ne' (three z hs (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hm])))
  by_cases high : 20 ≤ k
  · right
    refine ⟨(pow_dvd_pow (2 : ℕ) high).trans ⟨t, he⟩, ?_⟩
    intro q hq
    rw [card_le_one_iff.mp hc hq hmem]
    obtain ⟨b, hb⟩ := Nat.fermat_primeFactors_one_lt k z hk2 hp hf
    apply (pow_dvd_pow (2 : ℕ) (Nat.add_le_add_right high 2)).trans
    exact ⟨b, by rw [hb, Nat.add_sub_cancel, mul_comm]⟩
  have outside (p : ℕ) (hne : p ≠ z) (hex : p ≠ 3967) : p ∉ S :=
    fun hs => hne (card_le_one_iff.mp hc (mem_erase.mpr ⟨hex, hs⟩) hmem)
  exact (two_repeated_3967_layers hge (Nat.le_of_lt_succ (lt_of_not_ge high)) hp hf hm
    (fun p pp p2 hne hdiv hex => seed p pp p2 (hdiv.trans hd) (outside p hne hex))
    (fun p q hp hq h2 hne hdiv hex => edge p q hp hq h2 hdiv (outside q hne hex))
    three five small).elim


theorem unique_simple_factor_source {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hdp : p ∣ n) (hq : q.Prime) (hdq : q ∣ n) (hne : p ≠ q)
    (hr : r.Prime) (hc : (r^2).Coprime 2) (hs : n.factorization r = 1)
    (h1 : r ∣ 1 + p ^ n.factorization p) : ¬r ∣ 1 + q ^ n.factorization q := by
  intro h2
  have hsub : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
    simpa only [insert_subset_iff, singleton_subset_iff] using
      And.intro (Nat.mem_primeFactors.mpr ⟨hp,hdp,hn.2.ne'⟩)
        (Nat.mem_primeFactors.mpr ⟨hq,hdq,hn.2.ne'⟩)
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun z => 1+z^n.factorization z) hsub
  rw [prod_eq_two_mul hn, prod_insert (by simpa using hne), prod_singleton] at h
  have hsq : r^2 ∣ 2*n := by simpa [sq] using (Nat.mul_dvd_mul h1 h2).trans h
  have hle := (hr.pow_dvd_iff_le_factorization hn.2.ne').mp (hc.dvd_of_dvd_mul_left hsq)
  rw [hs] at hle
  exact (by decide : ¬2 ≤ 1) hle

private theorem short_factor_simple {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (hadm : ∀ z ∈ S, S.card+3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ n) (hlt : p < 2100) : n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn.2.ne' hd
  by_contra h
  have hrep := (hS p).mpr ⟨hp,hp2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  have hcard := Finset.card_pos.mpr (show S.Nonempty from ⟨p, hrep⟩)
  have hcost := cardinal_bound hrep hadm hprod
  omega

set_option maxRecDepth 5000 in
theorem exclusions_at_3967 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (hadm : ∀ z ∈ S, S.card+3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h3967 : 3967 ∣ n) :
    n.factorization 3967 % 6 ≠ 3 ∧ n.factorization 3967 % 4 ≠ 2 := by
  have simple' (p : ℕ) (hp : p.Prime) (ho : p ≠ 2) (hd : p ∣ n) (hlt : p < 2100) :=
    short_factor_simple hn hS hadm hprod hp ho hd hlt
  have h7e := simple' 7 (by decide) (by decide) h7 (by decide)
  have h5e := simple' 5 (by decide) (by decide) h5 (by decide)
  have h223e := simple' 223 (by decide) (by decide) h223 (by decide)
  have h19e := simple' 19 (by decide) (by decide) h19 (by decide)
  have residue (p m t : ℕ) (hm : n.factorization 3967 % m = t)
      (hp : (3967 : ZMod p)^m = 1) (ht : 1+(3967 : ZMod p)^t = 0) :
      p ∣ 1 + 3967 ^ n.factorization 3967 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    have e := Nat.mod_add_div (n.factorization 3967) m
    rw [hm] at e
    rw [←e, pow_add, pow_mul, hp, one_pow, mul_one]
    exact ht
  constructor
  · intro hm
    exact unique_simple_factor_source hn (by norm_num) h223 (by norm_num) h3967 (by decide)
      (by decide) (by decide) h7e (by rw [h223e]; decide) (residue 7 6 3 hm (by decide) (by decide))
  · intro hm
    exact unique_simple_factor_source hn (by norm_num) h19 (by norm_num) h3967 (by decide)
      (by decide) (by decide) h5e (by rw [h19e]; decide) (residue 5 4 2 hm (by decide) (by decide))



lemma auxprime_25840609 : Nat.Prime 25840609 := by
  apply certify_prime (a := 17) [(2, 5), (3, 1), (19, 1), (31, 1), (457, 1)] (by decide)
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

lemma auxprime_2459621 : Nat.Prime 2459621 := by
  apply certify_prime (a := 7) [(2, 2), (5, 1), (23, 1), (5347, 1)] (by decide)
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

lemma auxprime_14757727 : Nat.Prime 14757727 := by
  apply certify_prime (a := 3) [(2, 1), (3, 1), (2459621, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact auxprime_2459621
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma auxprime_74599163 : Nat.Prime 74599163 := by
  apply certify_prime (a := 2) [(2, 1), (11, 2), (17, 1), (18133, 1)] (by decide)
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

lemma auxprime_19763609599749857953 : Nat.Prime 19763609599749857953 := by
  apply certify_prime (a := 7) [(2, 5), (3, 1), (11, 1), (17, 1), (14757727, 1), (74599163, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact auxprime_14757727
    · exact auxprime_74599163
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma auxprime_86589067 : Nat.Prime 86589067 := by
  apply certify_prime (a := 2) [(2, 1), (3, 1), (23, 1), (389, 1), (1613, 1)] (by decide)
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

lemma auxprime_374755476467569618261 : Nat.Prime 374755476467569618261 := by
  apply certify_prime (a := 23) [(2, 2), (3, 2), (5, 1), (7, 1), (61, 1), (139, 1), (193, 1), (2099, 1), (86589067, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact auxprime_86589067
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma auxprime_9591023969876345282888444273 : Nat.Prime 9591023969876345282888444273 := by
  apply certify_prime (a := 3) [(2, 4), (17, 1), (37, 1), (2543, 1), (374755476467569618261, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact auxprime_374755476467569618261
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma auxprime_3682953204432516588629162600833 : Nat.Prime 3682953204432516588629162600833 := by
  apply certify_prime (a := 5) [(2, 7), (3, 1), (9591023969876345282888444273, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact auxprime_9591023969876345282888444273
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma auxprime_2283997 : Nat.Prime 2283997 := by
  apply certify_prime (a := 2) [(2, 2), (3, 1), (11, 4), (13, 1)] (by decide)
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

lemma auxprime_4408662369281 : Nat.Prime 4408662369281 := by
  apply certify_prime (a := 6) [(2, 10), (5, 1), (13, 1), (29, 1), (2283997, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact auxprime_2283997
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma auxprime_322600793 : Nat.Prime 322600793 := by
  apply certify_prime (a := 3) [(2, 3), (41, 1), (43, 1), (89, 1), (257, 1)] (by decide)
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

lemma auxprime_645201587 : Nat.Prime 645201587 := by
  apply certify_prime (a := 2) [(2, 1), (322600793, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by norm_num)
    · exact auxprime_322600793
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma auxprime_1787670360326293 : Nat.Prime 1787670360326293 := by
  apply certify_prime (a := 2) [(2, 2), (3, 1), (13, 1), (17761, 1), (645201587, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact auxprime_645201587
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma auxprime_2844506182025763852360641 : Nat.Prime 2844506182025763852360641 := by
  apply certify_prime (a := 3) [(2, 6), (5, 1), (23, 1), (41, 1), (5273, 1), (1787670360326293, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact auxprime_1787670360326293
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma auxprime_55052653 : Nat.Prime 55052653 := by
  apply certify_prime (a := 2) [(2, 2), (3, 1), (19, 1), (31, 1), (7789, 1)] (by decide)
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

lemma auxprime_970111 : Nat.Prime 970111 := by
  apply certify_prime (a := 3) [(2, 1), (3, 3), (5, 1), (3593, 1)] (by decide)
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

lemma auxprime_9259668391396931 : Nat.Prime 9259668391396931 := by
  apply certify_prime (a := 2) [(2, 1), (5, 1), (13, 1), (29, 1), (331, 1), (7649, 1), (970111, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact auxprime_970111
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma auxprime_18519336782793863 : Nat.Prime 18519336782793863 := by
  apply certify_prime (a := 5) [(2, 1), (9259668391396931, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by norm_num)
    · exact auxprime_9259668391396931
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma auxprime_55055085571437493154501107 : Nat.Prime 55055085571437493154501107 := by
  apply certify_prime (a := 2) [(2, 1), (3, 3), (55052653, 1), (18519336782793863, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact auxprime_55052653
    · exact auxprime_18519336782793863
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma auxprime_3523525476571999561888070849 : Nat.Prime 3523525476571999561888070849 := by
  apply certify_prime (a := 3) [(2, 6), (55055085571437493154501107, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by norm_num)
    · exact auxprime_55055085571437493154501107
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma auxprime_435529 : Nat.Prime 435529 := by
  apply certify_prime (a := 7) [(2, 3), (3, 2), (23, 1), (263, 1)] (by decide)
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

lemma auxprime_4834631 : Nat.Prime 4834631 := by
  apply certify_prime (a := 7) [(2, 1), (5, 1), (17, 1), (28439, 1)] (by decide)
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

lemma auxprime_38677049 : Nat.Prime 38677049 := by
  apply certify_prime (a := 3) [(2, 3), (4834631, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by norm_num)
    · exact auxprime_4834631
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma auxprime_77354099 : Nat.Prime 77354099 := by
  apply certify_prime (a := 2) [(2, 1), (38677049, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by norm_num)
    · exact auxprime_38677049
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma auxprime_154708199 : Nat.Prime 154708199 := by
  apply certify_prime (a := 7) [(2, 1), (77354099, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by norm_num)
    · exact auxprime_77354099
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma auxprime_5077372477 : Nat.Prime 5077372477 := by
  apply certify_prime (a := 5) [(2, 2), (3, 1), (11, 2), (167, 1), (20939, 1)] (by decide)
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

lemma auxprime_4327728012095054318285127551 : Nat.Prime 4327728012095054318285127551 := by
  apply certify_prime (a := 11) [(2, 1), (5, 2), (11, 1), (23, 1), (435529, 1), (154708199, 1), (5077372477, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact auxprime_435529
    · exact auxprime_154708199
    · exact auxprime_5077372477
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma auxprime_47085680771594190982942187754881 : Nat.Prime 47085680771594190982942187754881 := by
  apply certify_prime (a := 6) [(2, 7), (5, 1), (17, 1), (4327728012095054318285127551, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact auxprime_4327728012095054318285127551
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma auxprime_46491649 : Nat.Prime 46491649 := by
  apply certify_prime (a := 11) [(2, 11), (3, 1), (7, 1), (23, 1), (47, 1)] (by decide)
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

lemma auxprime_77670401 : Nat.Prime 77670401 := by
  apply certify_prime (a := 3) [(2, 11), (5, 2), (37, 1), (41, 1)] (by decide)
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

private theorem component_prime {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hq : q.Prime) (h2 : q ≠ 2)
    (h : q ∣ 1+p^n.factorization p) : q ∣ n := by
  have hf := Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r)
    (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩)
  rw [prod_eq_two_mul hn] at hf
  exact (hq.dvd_mul.mp (h.trans hf)).resolve_left
    (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))

private theorem exponent_factor {p k r e : ℕ} (he : e%k = r)
    (hk : (3967 : ZMod p)^k = 1) (hr : 1+(3967 : ZMod p)^r = 0) : p ∣ 1+3967^e := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  have h := Nat.mod_add_div e k
  rw [he] at h
  rw [←h,pow_add,pow_mul,hk,one_pow,mul_one]
  exact hr

set_option maxRecDepth 5000 in
private theorem no_fermat_77670401 {k : ℕ} (hk : 1 < k) :
    ¬ 77670401 ∣ Nat.fermatNumber k := by
  intro hd
  obtain ⟨b,hb⟩ := Nat.fermat_primeFactors_one_lt k 77670401 hk auxprime_77670401 hd
  have hk' : k < 10 := by
    by_contra! h
    have hdiv : 4096 ∣ 77670400 :=
      (pow_dvd_pow (2 : ℕ) (Nat.add_le_add_right h 2)).trans
        (show 2^(k+2) ∣ 77670401-1 from ⟨b,by rw [hb,Nat.add_sub_cancel,mul_comm]⟩)
    exact (by decide : ¬ 4096 ∣ 77670400) hdiv
  interval_cases k <;> revert hd <;> decide +kernel

private theorem forced_3967_member {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (hadm : ∀ z ∈ S, S.card+3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (h11 : ¬11 ∣ n) (h991 : ¬991 ∣ n)
    {p : ℕ} (hp : p.Prime) (hbig : 223 < p) (hd : p ∣ n)
    (hbad : 3 ∣ 1+p ∨ 5 ∣ 1+p ∨ 7 ∣ 1+p ∨ 11 ∣ 1+p ∨ 991 ∣ 1+p) : p ∈ S := by
  have hpos := hp.factorization_pos_of_dvd hn.2.ne' hd
  have h2 : p ≠ 2 := (lt_trans (by decide : 2 < 223) hbig).ne'
  apply (hS p).mpr
  refine ⟨hp,h2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr ?_⟩
  by_contra! hsmall
  have he : n.factorization p = 1 := by omega
  have simple (r : ℕ) (hr : r.Prime) (h2r : r ≠ 2) (hdr : r ∣ n) (hlt : r < 2100) :=
    short_factor_simple hn hS hadm hprod hr h2r hdr hlt
  have h5e := simple 5 (by decide) (by decide) h5 (by decide)
  have h7e := simple 7 (by decide) (by decide) h7 (by decide)
  have h19e := simple 19 (by decide) (by decide) h19 (by decide)
  have h223e := simple 223 (by norm_num) (by decide) h223 (by decide)
  rcases hbad with h | h | h | h | h
  · have h3 : 3 ∣ n := component_prime hn (by decide) h5 (by decide) (by decide) (by rw [h5e]; decide)
    have h3e := simple 3 (by decide) (by decide) h3 (by decide)
    exact unique_simple_factor_source hn (by decide) h5 hp hd
      (lt_trans (by decide : 5 < 223) hbig).ne (by decide) (by decide) h3e
      (by rw [h5e]; decide) (by simpa [he] using h)
  · exact unique_simple_factor_source hn (by decide) h19 hp hd
      (lt_trans (by decide : 19 < 223) hbig).ne (by decide) (by decide) h5e
      (by rw [h19e]; decide) (by simpa [he] using h)
  · exact unique_simple_factor_source hn (by norm_num) h223 hp hd
      hbig.ne (by decide) (by decide) h7e (by rw [h223e]; decide) (by simpa [he] using h)
  · exact h11 (component_prime hn hp hd (by decide) (by decide) (by simpa [he] using h))
  · exact h991 (component_prime hn hp hd (by norm_num) (by decide) (by simpa [he] using h))


theorem component_layers {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (hadm : ∀ z ∈ S, S.card+3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (h11 : ¬11 ∣ n) (h991 : ¬991 ∣ n) (h3967 : 3967 ∣ n)
    (hfermat : ∃ k z : ℕ, 1 < k ∧ z ∈ S ∧ z % 3 = 2 ∧ z ∣ Nat.fermatNumber k) :
    n.factorization 3967 % 32 ≠ 16 ∧ n.factorization 3967 % 64 ≠ 32 ∧
      n.factorization 3967 % 2048 ≠ 1024 := by
  have rep (k r : ℕ) (h : n.factorization 3967 % k = r) (h2 : 2 ≤ r) : 3967 ∈ S :=
    (hS 3967).mpr ⟨by norm_num, by decide,
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 3967) hn.2.ne').mpr
        (h2.trans (h ▸ Nat.mod_le (n.factorization 3967) k))⟩
  have bound (hr : 3967 ∈ S) : S.card ≤ 4 := by
    have h := cardinal_bound hr hadm hprod
    omega
  have force (p k r : ℕ) (he : n.factorization 3967 % k = r) (hp : p.Prime) (hbig : 223 < p)
      (hk : (3967 : ZMod p)^k = 1) (hr : 1+(3967 : ZMod p)^r = 0)
      (hbad : 3 ∣ 1+p ∨ 5 ∣ 1+p ∨ 7 ∣ 1+p ∨ 11 ∣ 1+p ∨ 991 ∣ 1+p) : p ∈ S := by
    have hd := component_prime hn (by norm_num : Nat.Prime 3967) h3967 hp
      (lt_trans (by decide : 2 < 223) hbig).ne' (exponent_factor he hk hr)
    exact forced_3967_member hn hS hadm hprod h5 h7 h19 h223 h11 h991 hp hbig hd hbad
  obtain ⟨k,z,hk,hz,hmod,hF⟩ := hfermat
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have hv := rep 32 16 he (by decide)
    have hc := bound hv
    have h0 := force 25840609 32 16 he auxprime_25840609 (by decide)
      (by reduce_mod_char) (by reduce_mod_char) (by decide)
    have h1 := force 19763609599749857953 32 16 he auxprime_19763609599749857953 (by decide)
      (by reduce_mod_char) (by reduce_mod_char) (by decide)
    have h2 := force 3682953204432516588629162600833 32 16 he auxprime_3682953204432516588629162600833 (by decide)
      (by reduce_mod_char) (by reduce_mod_char) (by decide)
    have hs : ({3967,25840609,19763609599749857953,3682953204432516588629162600833} : Finset ℕ) ⊆ S := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨hv,h0,h1,h2⟩
    have heq := Finset.eq_of_subset_of_card_le hs
      (hc.trans (by decide))
    rw [←heq] at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (by decide : 3967 % 3 ≠ 2) hmod
    · exact (by decide : 25840609 % 3 ≠ 2) hmod
    · exact (by decide : 19763609599749857953 % 3 ≠ 2) hmod
    · exact (by decide : 3682953204432516588629162600833 % 3 ≠ 2) hmod
  · intro he
    have hv := rep 64 32 he (by decide)
    have hc := bound hv
    have h0 := force 4408662369281 64 32 he auxprime_4408662369281 (by decide)
      (by reduce_mod_char) (by reduce_mod_char) (by decide)
    have h1 := force 2844506182025763852360641 64 32 he auxprime_2844506182025763852360641 (by decide)
      (by reduce_mod_char) (by reduce_mod_char) (by decide)
    have h2 := force 3523525476571999561888070849 64 32 he auxprime_3523525476571999561888070849 (by decide)
      (by reduce_mod_char) (by reduce_mod_char) (by decide)
    have h3 := force 47085680771594190982942187754881 64 32 he auxprime_47085680771594190982942187754881 (by decide)
      (by reduce_mod_char) (by reduce_mod_char) (by decide)
    have hs : ({3967,4408662369281,2844506182025763852360641,3523525476571999561888070849,47085680771594190982942187754881} : Finset ℕ) ⊆ S := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨hv,h0,h1,h2,h3⟩
    have hc' := Finset.card_le_card hs
    rw [show ({3967,4408662369281,2844506182025763852360641,3523525476571999561888070849,47085680771594190982942187754881} : Finset ℕ).card = 5 by decide] at hc'
    exact (by decide : ¬5 ≤ 4) (hc'.trans hc)
  · intro he
    have hv := rep 2048 1024 he (by decide)
    have hc := bound hv
    have h0 := force 61441 2048 1024 he (by norm_num) (by decide)
      (by reduce_mod_char) (by reduce_mod_char) (by decide)
    have h1 := force 46491649 2048 1024 he auxprime_46491649 (by decide)
      (by reduce_mod_char) (by reduce_mod_char) (by decide)
    have h2 := force 77670401 2048 1024 he auxprime_77670401 (by decide)
      (by reduce_mod_char) (by reduce_mod_char) (by decide)
    have hs : ({3967,61441,46491649,77670401} : Finset ℕ) ⊆ S := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨hv,h0,h1,h2⟩
    have heq := Finset.eq_of_subset_of_card_le hs
      (hc.trans (by decide))
    rw [←heq] at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (by decide : 3967 % 3 ≠ 2) hmod
    · exact (by decide : 61441 % 3 ≠ 2) hmod
    · exact (by decide : 46491649 % 3 ≠ 2) hmod
    · exact no_fermat_77670401 hk hF




private theorem layer_gt_one {a k t : ℕ} (h4 : 4 ∣ a) (ht : Odd t) (he : a = 2^k*t) : 1 < k := by
  obtain ⟨u,hu⟩ := ht
  by_contra! hh
  interval_cases k <;> norm_num at he <;> omega

private theorem necessary_fermat_member {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (h4 : 4 ∣ padicValNat 2 n) (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ n → p < 152 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31) (hzero : padicValNat 2 n ≠ 0) :
    ∃ k z : ℕ, 1 < k ∧ z ∈ S ∧ z % 3 = 2 ∧ z ∣ Nat.fermatNumber k := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (Nat.pos_of_ne_zero hzero)
  obtain ⟨P,seed,_,three,_,_⟩ := prime_support hn hS hadm hprod h2 h5 h19 hsmall
  obtain ⟨k,t,ht,he⟩ := Nat.exists_eq_two_pow_mul_odd hzero
  have hk := layer_gt_one h4 ht he
  obtain ⟨z,hp,hf,h3⟩ := exists_prime_mod3 _ (fermat_two_mod_three hk.le)
  refine ⟨k,z,hk,?_,h3,hf⟩
  by_contra h
  have hgt := fermat_factor_large hk hp hf
  have hodd := (lt_trans (by decide : 2 < 5) hgt).ne'
  have hz := seed z hp hodd (hf.trans (fermat_dvd_seed he ht)) h
  exact hgt.ne' (three z hz (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,h3])))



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
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    3967 ∣ n →
    n.factorization 3967 % 6 ≠ 3 → n.factorization 3967 % 4 ≠ 2 →
    n.factorization 3967 % 32 ≠ 16 → n.factorization 3967 % 64 ≠ 32 →
    n.factorization 3967 % 2048 ≠ 1024 →
    (S.erase 3967).card ≤ 1 →
    ((padicValNat 2 n % 32 = 16 ∧ S.erase 3967 = {65537}) ∨
      (1048576 ∣ padicValNat 2 n ∧ ∀ z ∈ S.erase 3967, 4194304 ∣ z-1)) →
    padicValNat 2 n ≤ A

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
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    3967 ∣ n →
    n.factorization 3967 % 6 ≠ 3 → n.factorization 3967 % 4 ≠ 2 →
    n.factorization 3967 % 32 ≠ 16 → n.factorization 3967 % 64 ≠ 32 →
    n.factorization 3967 % 2048 ≠ 1024 →
    2 ≤ (S.erase 3967).card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h607 h223 h433 h991 h1213 h1783 h3967
  by_cases hzero : padicValNat 2 n = 0
  · simp [hzero]
  have adm (z : ℕ) (hz : z ∈ S) := (hadm z hz).2
  obtain ⟨h6,hmod4⟩ := exclusions_at_3967 hn hS adm hcap h5 h7 h19 h223 h3967
  have h11 : ¬11 ∣ n := by
    intro h
    have hh := hsmall 11 (by decide) h (by decide)
    norm_num at hh
  have hf := necessary_fermat_member hn hS hadm hcap h4 h5 h19 hsmall hzero
  obtain ⟨h32,h64e,h2048⟩ := component_layers hn hS adm hcap h5 h7 h19 h223 h11 h991 h3967 hf
  by_cases hc : (S.erase 3967).card ≤ 1
  · exact (hA n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h607 h223 h433 h991 h1213 h1783 h3967 h6 hmod4 h32 h64e h2048 hc
      (residue_with_3967 hn hS hadm hcap h5 h19 hsmall h16 h64 hzero hc)).trans (le_max_left A B)
  · exact (hB n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h607 h223 h433 h991 h1213 h1783 h3967 h6 hmod4 h32 h64e h2048 (lt_of_not_ge hc)).trans (le_max_right A B)


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3
