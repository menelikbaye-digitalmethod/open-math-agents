import OMAStatements.S_mo_257733

namespace OMA.MO257733

open Polynomial
open scoped BigOperators

instance : Fact (Nat.Prime 151) := ⟨by norm_num⟩

abbrev B := ZMod 151
abbrev K := GaloisField 151 10
noncomputable abbrev cast : B →+* K := algebraMap B K
noncomputable abbrev tr : K →ₗ[B] B := Algebra.trace B K
noncomputable abbrev F : K ≃ₐ[B] K :=
  FiniteField.frobeniusAlgEquivOfAlgebraic B K

lemma exists_pow_eq {L : Type*} [Field L] [Finite L] (k m : ℕ) (a : L) (hk : 0 < k)
    (hm : k * m + 1 = Nat.card L) (ha : a ^ m = 1) :
    ∃ z : L, z ^ k = a := by
  have hdiv : (X ^ k - C a : L[X]) ∣ X ^ (Nat.card L) - X := by
    have h := sub_dvd_pow_sub_pow (X ^ k : L[X]) (C a) m
    rw [← pow_mul, ← map_pow, ha, map_one] at h
    have hpoly : (X ^ (k * m) - 1 : L[X]) * X = X ^ (Nat.card L) - X := by
      rw [sub_mul, one_mul, ← pow_succ (X : L[X]) (k * m), hm]
    exact hpoly ▸ dvd_mul_of_dvd_left h (X : L[X])
  have hsplit : (X ^ (Nat.card L) - X : L[X]).Splits :=
    Polynomial.splits_X_pow_nat_card_sub_X
  have hnonzero : (X ^ (Nat.card L) - X : L[X]) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero L Finite.one_lt_card
  obtain ⟨z, hz⟩ := (hsplit.of_dvd hnonzero hdiv).exists_eval_eq_zero
    (by rw [degree_X_pow_sub_C hk]; exact_mod_cast hk.ne')
  exact ⟨z, sub_eq_zero.mp (by simpa using hz)⟩

lemma exists_y : ∃ y : K, y ^ 10 = cast 142 := by
  refine exists_pow_eq 10 (150 * 4108451966891145676) (cast 142) (by decide) ?_ ?_
  · rw [GaloisField.card 151 10 (by decide)]
    norm_num
  have h : (142 : B) ^ 150 = 1 := ZMod.pow_card_sub_one_eq_one (by decide)
  rw [pow_mul, ← map_pow, h, map_one, one_pow]

lemma frob_pow (j : ℕ) (z : K) : (F ^ j) z = z ^ (151 ^ j) := by
  have h := congrFun
    (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate B K j) z
  simpa only [ZMod.card, ← AlgEquiv.coe_pow] using h

lemma frob_y (y : K) (hy : y ^ 10 = cast 142) : F y = cast 92 * y := by
  calc
    F y = y ^ 151 := by simpa only [pow_one] using frob_pow 1 y
    _ = y ^ (10 * 15 + 1) := congrArg (fun e : ℕ ↦ y ^ e) (by norm_num)
    _ = cast 92 * y := by
      rw [pow_succ, pow_mul, hy, ← map_pow, show (142 : B) ^ 15 = 92 by decide]

lemma frob_eigen (y : K) (hy : y ^ 10 = cast 142) (j : ℕ) :
    (F ^ j) y = cast ((92 : B) ^ j) * y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, AlgEquiv.commutes,
      frob_y y hy, pow_succ, map_mul]
    ring

lemma trace_scalar (a : B) (x : K) : tr (cast a * x) = a * tr x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

lemma trace_base (a : B) : tr (cast a) = 10 * a := by
  rw [Algebra.trace_algebraMap, GaloisField.finrank 151 (by decide), nsmul_eq_mul]
  rfl

lemma trace_power_zero (y : K) (hy : y ^ 10 = cast 142) (j : ℕ)
    (hj : (92 : B) ^ j ≠ 1) : tr (y ^ j) = 0 := by
  have h := Algebra.trace_eq_of_algEquiv F (y ^ j)
  rw [map_pow, frob_y y hy, mul_pow, ← map_pow, trace_scalar] at h
  exact (mul_eq_zero.mp (show ((92 : B) ^ j - 1) * tr (y ^ j) = 0 by
    linear_combination h)).resolve_left (sub_ne_zero.mpr hj)

lemma trace_power (y : K) (hy : y ^ 10 = cast 142) (j : ℕ) (hj : j ≤ 18) :
    tr (y ^ j) = if j = 0 then 10 else if j = 10 then 10 * 142 else 0 := by
  by_cases h0 : j = 0
  · subst j
    rw [if_pos rfl, pow_zero, ← map_one cast, trace_base, mul_one]
  by_cases h10 : j = 10
  · subst j
    rw [if_neg (by decide), if_pos rfl, hy, trace_base]
  rw [if_neg h0, if_neg h10]
  apply trace_power_zero y hy
  interval_cases j <;> first | contradiction | decide

def coeff (k : ℕ) : B :=
  (![49, 91, 49, 135, 25, 117, 141, 41, 112, 21] : Fin 10 → B) (Fin.ofNat 10 k)

noncomputable def witness (y : K) : K :=
  ∑ k ∈ Finset.range 10, cast (coeff k) * y ^ k

lemma frob_witness (y : K) (j : ℕ) :
    (F ^ j) (witness y) = witness ((F ^ j) y) := by
  simp only [witness, map_sum, map_mul, AlgEquiv.commutes, map_pow]

lemma trace_term (a b c : B) (y : K) (j k : ℕ) :
    tr ((cast a * y ^ j) * (cast b * (cast c * y) ^ k)) =
      (a * b * c ^ k) * tr (y ^ (j + k)) := by
  rw [← trace_scalar]
  congr 1
  simp only [mul_pow, map_mul, map_pow, pow_add]
  ring

lemma coeff_pair (k : ℕ) (hk : k < 10) :
    (if k = 0 then coeff 0 ^ 2 else 142 * coeff (10 - k) * coeff k) =
      (49 : B) ^ 2 * (-1) ^ k := by
  interval_cases k <;> decide

lemma trace_product (y : K) (hy : y ^ 10 = cast 142) (c : B) :
    tr (witness y * witness (cast c * y)) =
      ∑ k ∈ Finset.range 10, 10 * ((49 : B) ^ 2 * (-1) ^ k) * c ^ k := by
  unfold witness
  rw [Finset.sum_mul_sum]
  simp only [map_sum, trace_term]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k hk ↦ ?_)
  have hkl := Finset.mem_range.mp hk
  let j := if k = 0 then 0 else 10 - k
  have hj : j ∈ Finset.range 10 := by
    apply Finset.mem_range.mpr
    dsimp [j]
    split <;> omega
  rw [Finset.sum_eq_single j]
  · have hp := coeff_pair k hkl
    rw [trace_power y hy _ (by have := Finset.mem_range.mp hj; omega)]
    by_cases h0 : k = 0
    · subst k
      simp only [j, if_pos rfl, zero_add, if_true, pow_zero, mul_one] at hp ⊢
      linear_combination 10 * hp
    · have hsum : j + k = 10 := by simp [j, h0]; omega
      rw [hsum, if_neg (by decide), if_pos rfl]
      simp only [j, if_neg h0] at hp ⊢
      linear_combination 10 * c ^ k * hp
  · intro l hl hlj
    have hll := Finset.mem_range.mp hl
    have h₀ : l + k ≠ 0 := by
      intro hz
      have h : k = 0 := by omega
      apply hlj
      simpa [j, h] using (show l = 0 by omega)
    have h₁ : l + k ≠ 10 := by
      intro hz
      have h : k ≠ 0 := by omega
      apply hlj
      simpa [j, h] using (show l = 10 - k by omega)
    rw [trace_power y hy _ (by omega), if_neg h₀, if_neg h₁, mul_zero]
  · exact fun h ↦ (h hj).elim

lemma witness_trace (y : K) (hy : y ^ 10 = cast 142) (j : ℕ) (hj : j < 5) :
    tr (witness y ^ (1 + 151 ^ j)) = 0 := by
  rw [pow_add, pow_one, ← frob_pow, frob_witness, frob_eigen y hy, trace_product y hy]
  let r : B := (-1) * 92 ^ j
  have hr : r ^ 10 = 1 := by
    dsimp [r]
    rw [mul_pow, ← pow_mul, Nat.mul_comm j 10, pow_mul,
      show (92 : B) ^ 10 = 1 by decide, one_pow]
    decide
  have hne : r ≠ 1 := by
    dsimp [r]
    interval_cases j <;> decide
  have hsum : (∑ k ∈ Finset.range 10, r ^ k) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hne)
    rw [geom_sum_mul, hr, sub_self]
  calc
    _ = (10 * (49 : B) ^ 2) * ∑ k ∈ Finset.range 10, r ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      rw [show r ^ k = (-1) ^ k * ((92 : B) ^ j) ^ k by exact mul_pow ..]
      ring
    _ = 0 := by rw [hsum, mul_zero]

lemma witness_expanded (y : K) :
    witness y = 49 + 91 * y + 49 * y ^ 2 + 135 * y ^ 3 + 25 * y ^ 4 +
      117 * y ^ 5 + 141 * y ^ 6 + 41 * y ^ 7 + 112 * y ^ 8 + 21 * y ^ 9 := by
  unfold witness
  rw [Finset.sum_range_succ (n := 9), Finset.sum_range_succ (n := 8),
    Finset.sum_range_succ (n := 7), Finset.sum_range_succ (n := 6),
    Finset.sum_range_succ (n := 5), Finset.sum_range_succ (n := 4),
    Finset.sum_range_succ (n := 3), Finset.sum_range_succ (n := 2),
    Finset.sum_range_succ (n := 1), Finset.sum_range_succ (n := 0)]
  simp only [Finset.sum_range_zero, pow_zero, pow_one, mul_one, zero_add]
  change cast 49 + cast 91 * y + cast 49 * y ^ 2 + cast 135 * y ^ 3 + cast 25 * y ^ 4 +
    cast 117 * y ^ 5 + cast 141 * y ^ 6 + cast 41 * y ^ 7 + cast 112 * y ^ 8 +
    cast 21 * y ^ 9 = _
  simp only [map_ofNat]

lemma witness_norm (y : K) (hy : y ^ 10 = cast 142) :
    witness y ^ (1 + 151 ^ 5) = 1 := by
  rw [pow_add, pow_one, ← frob_pow, frob_witness, frob_eigen y hy,
    show (92 : B) ^ 5 = -1 by decide, map_neg, map_one, neg_one_mul,
    witness_expanded, witness_expanded]
  have hy' : y ^ 10 = (142 : K) := by simpa only [map_ofNat] using hy
  have hc : (151 : K) = 0 := CharP.cast_eq_zero K 151
  linear_combination
    (-10555 + 10217 * y ^ 2 + 24989 * y ^ 4 + 10822 * y ^ 6 - 441 * y ^ 8) * hy' +
    (-9910 + 9585 * y ^ 2 + 23369 * y ^ 4 + 10023 * y ^ 6 - 505 * y ^ 8) * hc

end OMA.MO257733

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257733.main) := by
  intro h
  obtain ⟨y, hy⟩ := OMA.MO257733.exists_y
  have hx := OMA.MO257733.witness_norm y hy
  have htr := OMA.MO257733.witness_trace y hy
  have hnot : ¬ (151 : ℕ) ∣ 5 := by decide
  apply hnot
  apply (h 151 (by decide) 5 (by decide)).mp
  refine ⟨OMA.MO257733.witness y, ?_, htr⟩
  exact (pow_mul' _ 2 (1 + 151 ^ 5)).trans
    ((congrArg (fun z : OMA.MO257733.K ↦ z ^ 2) hx).trans (one_pow 2))
