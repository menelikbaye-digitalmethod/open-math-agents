import OMAStatements.S_mo_339875

/- The six shifts and coefficients are from the slice 80 triage witness.
   Rational square-root bounds certify the endpoint signs below. -/

namespace Mo339875Counterexample

open Set OMA.S_mo_339875
open scoped ENat

noncomputable section

private def knots : Fin 6 → ℝ := ![-6, -3, -1, 1, 5, 6]
private def coefficients : Fin 6 → ℝ := ![-2, -242, 893, -1000, 946, -594]
private def witness : ℝ → ℝ := p 1 (1 / 4) knots coefficients

private lemma power_eq (x : ℝ) :
    Real.rpow (x ^ (2 : ℕ)) ((1 : ℝ) + 1 / 4) = |x| ^ (2 : ℕ) * Real.sqrt |x| := by
  change (x ^ (2 : ℕ)) ^ ((1 : ℝ) + 1 / 4) = _
  rw [show (1 : ℝ) + 1 / 4 = (1 / 2) * (5 / 2) by norm_num,
    Real.rpow_mul (sq_nonneg x), Real.rpow_div_two_eq_sqrt 1 (sq_nonneg x),
    Real.rpow_one, Real.sqrt_sq_eq_abs]
  rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num,
    Real.rpow_add_of_nonneg (abs_nonneg x) (by norm_num) (by norm_num),
    Real.rpow_div_two_eq_sqrt 1 (abs_nonneg x), Real.rpow_one]
  congr 1
  exact_mod_cast Real.rpow_natCast |x| 2

private lemma p_cont : Continuous witness := by
  unfold witness p
  simp only [Nat.cast_one]
  simp_rw [power_eq]
  fun_prop

private lemma bounded_root (n L : ℝ) (hL : 0 ≤ L)
    (hlo : L ^ 2 ≤ n) (hhi : n ≤ (L + 1 / 10000) ^ 2) :
    L ≤ Real.sqrt n ∧ Real.sqrt n ≤ L + 1 / 10000 := by
  exact ⟨Real.le_sqrt_of_sq_le hlo, Real.sqrt_le_iff.mpr ⟨by linarith, hhi⟩⟩

private lemma sign_n8 : 0 < witness (-8) := by
  unfold witness p
  simp only [Nat.cast_one]
  simp_rw [power_eq]
  norm_num [Fin.sum_univ_succ, knots, coefficients]
  have h2hi := (bounded_root 2 (14142 / 10000) (by norm_num) (by norm_num) (by norm_num)).2
  have h5hi := (bounded_root 5 (22360 / 10000) (by norm_num) (by norm_num) (by norm_num)).2
  have h7lo := (bounded_root 7 (26457 / 10000) (by norm_num) (by norm_num) (by norm_num)).1
  have h13lo := (bounded_root 13 (36055 / 10000) (by norm_num) (by norm_num) (by norm_num)).1
  have h14hi := (bounded_root 14 (37416 / 10000) (by norm_num) (by norm_num) (by norm_num)).2
  linarith

private lemma sign_n6 : witness (-6) < 0 := by
  unfold witness p
  simp only [Nat.cast_one]
  simp_rw [power_eq]
  norm_num [Fin.sum_univ_succ, knots, coefficients]
  have h3lo := (bounded_root 3 (17320 / 10000) (by norm_num) (by norm_num) (by norm_num)).1
  have h5hi := (bounded_root 5 (22360 / 10000) (by norm_num) (by norm_num) (by norm_num)).2
  have h7lo := (bounded_root 7 (26457 / 10000) (by norm_num) (by norm_num) (by norm_num)).1
  have h11hi := (bounded_root 11 (33166 / 10000) (by norm_num) (by norm_num) (by norm_num)).2
  have h12lo := (bounded_root 12 (34641 / 10000) (by norm_num) (by norm_num) (by norm_num)).1
  linarith

private lemma sign_n3 : witness (-3) < 0 := by
  unfold witness p
  simp only [Nat.cast_one]
  simp_rw [power_eq]
  norm_num [Fin.sum_univ_succ, knots, coefficients]
  have h3lo := (bounded_root 3 (17320 / 10000) (by norm_num) (by norm_num) (by norm_num)).1
  have h2hi := (bounded_root 2 (14142 / 10000) (by norm_num) (by norm_num) (by norm_num)).2
  have h8hi := (bounded_root 8 (28284 / 10000) (by norm_num) (by norm_num) (by norm_num)).2
  linarith

private lemma sign_n2 : 0 < witness (-2) := by
  unfold witness p
  simp only [Nat.cast_one]
  simp_rw [power_eq]
  norm_num [Fin.sum_univ_succ, knots, coefficients]
  have h3hi := (bounded_root 3 (17320 / 10000) (by norm_num) (by norm_num) (by norm_num)).2
  have h7lo := (bounded_root 7 (26457 / 10000) (by norm_num) (by norm_num) (by norm_num)).1
  have h8hi := (bounded_root 8 (28284 / 10000) (by norm_num) (by norm_num) (by norm_num)).2
  linarith

private lemma sign_n1 : witness (-1) < 0 := by
  unfold witness p
  simp only [Nat.cast_one]
  simp_rw [power_eq]
  norm_num [Fin.sum_univ_succ, knots, coefficients]
  have h5lo := (bounded_root 5 (22360 / 10000) (by norm_num) (by norm_num) (by norm_num)).1
  have h2lo := (bounded_root 2 (14142 / 10000) (by norm_num) (by norm_num) (by norm_num)).1
  have h6hi := (bounded_root 6 (24494 / 10000) (by norm_num) (by norm_num) (by norm_num)).2
  have h7lo := (bounded_root 7 (26457 / 10000) (by norm_num) (by norm_num) (by norm_num)).1
  linarith

private lemma sign_p4 : witness (4) < 0 := by
  unfold witness p
  simp only [Nat.cast_one]
  simp_rw [power_eq]
  norm_num [Fin.sum_univ_succ, knots, coefficients]
  have h10lo := (bounded_root 10 (31622 / 10000) (by norm_num) (by norm_num) (by norm_num)).1
  have h7lo := (bounded_root 7 (26457 / 10000) (by norm_num) (by norm_num) (by norm_num)).1
  have h5hi := (bounded_root 5 (22360 / 10000) (by norm_num) (by norm_num) (by norm_num)).2
  have h3lo := (bounded_root 3 (17320 / 10000) (by norm_num) (by norm_num) (by norm_num)).1
  have h2lo := (bounded_root 2 (14142 / 10000) (by norm_num) (by norm_num) (by norm_num)).1
  linarith

private lemma sign_p5 : 0 < witness (5) := by
  unfold witness p
  simp only [Nat.cast_one]
  simp_rw [power_eq]
  norm_num [Fin.sum_univ_succ, knots, coefficients]
  have h11hi := (bounded_root 11 (33166 / 10000) (by norm_num) (by norm_num) (by norm_num)).2
  have h8hi := (bounded_root 8 (28284 / 10000) (by norm_num) (by norm_num) (by norm_num)).2
  have h6lo := (bounded_root 6 (24494 / 10000) (by norm_num) (by norm_num) (by norm_num)).1
  linarith

private lemma sign_p8 : 0 < witness (8) := by
  unfold witness p
  simp only [Nat.cast_one]
  simp_rw [power_eq]
  norm_num [Fin.sum_univ_succ, knots, coefficients]
  have h14hi := (bounded_root 14 (37416 / 10000) (by norm_num) (by norm_num) (by norm_num)).2
  have h11hi := (bounded_root 11 (33166 / 10000) (by norm_num) (by norm_num) (by norm_num)).2
  have h7hi := (bounded_root 7 (26457 / 10000) (by norm_num) (by norm_num) (by norm_num)).2
  have h3lo := (bounded_root 3 (17320 / 10000) (by norm_num) (by norm_num) (by norm_num)).1
  have h2hi := (bounded_root 2 (14142 / 10000) (by norm_num) (by norm_num) (by norm_num)).2
  linarith

private lemma sign_p9 : witness (9) < 0 := by
  unfold witness p
  simp only [Nat.cast_one]
  simp_rw [power_eq]
  norm_num [Fin.sum_univ_succ, knots, coefficients]
  have h15lo := (bounded_root 15 (38729 / 10000) (by norm_num) (by norm_num) (by norm_num)).1
  have h12lo := (bounded_root 12 (34641 / 10000) (by norm_num) (by norm_num) (by norm_num)).1
  have h10hi := (bounded_root 10 (31622 / 10000) (by norm_num) (by norm_num) (by norm_num)).2
  have h8lo := (bounded_root 8 (28284 / 10000) (by norm_num) (by norm_num) (by norm_num)).1
  have h3lo := (bounded_root 3 (17320 / 10000) (by norm_num) (by norm_num) (by norm_num)).1
  linarith

-- The five open intervals are disjoint and have no shift in their interiors.
private def lower : Fin 5 → ℝ := ![-8, -3, -2, 4, 8]
private def upper : Fin 5 → ℝ := ![-6, -2, -1, 5, 9]

private lemma rootBetween {f : ℝ → ℝ} {l u : ℝ} (hf : Continuous f) (h : l ≤ u)
    (hs : (f l < 0 ∧ 0 < f u) ∨ (f u < 0 ∧ 0 < f l)) :
    ∃ x ∈ Ioo l u, f x = 0 := by
  rcases hs with h₁ | h₂
  · exact intermediate_value_Ioo h hf.continuousOn h₁
  · exact intermediate_value_Ioo' h hf.continuousOn h₂

private lemma roots_exist (i : Fin 5) :
    ∃ x ∈ Ioo (lower i) (upper i), witness x = 0 := by
  apply rootBetween p_cont
  · fin_cases i <;> norm_num [lower, upper]
  · fin_cases i <;> simp only [lower, upper]
    · exact Or.inr ⟨sign_n6, sign_n8⟩
    · exact Or.inl ⟨sign_n3, sign_n2⟩
    · exact Or.inr ⟨sign_n1, sign_n2⟩
    · exact Or.inl ⟨sign_p4, sign_p5⟩
    · exact Or.inr ⟨sign_p9, sign_p8⟩

private lemma five_roots : 5 ≤ ({x : ℝ | witness x = 0}).encard := by
  choose x hx hz using roots_exist
  have separated (i j : Fin 5) (h : i < j) : upper i ≤ lower j := by
    fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [upper, lower]
  have increasing : StrictMono x := by
    intro i j hij
    exact ((hx i).2.trans_le (separated i j hij)).trans (hx j).1
  have zeros : range x ⊆ {u | witness u = 0} := by
    rintro _ ⟨i, rfl⟩
    exact hz i
  have card_range : (5 : ℕ∞) ≤ (range x).encard := by
    simpa [ENat.card_eq_coe_fintype_card] using increasing.injective.encard_range
  exact card_range.trans (encard_le_encard zeros)

private lemma four_changes : signChanges coefficients = 4 := by
  classical
  unfold signChanges
  have hfilter : (Finset.univ.filter fun j => coefficients j * coefficients (j + 1) < 0) =
      ({1, 2, 3, 4} : Finset (Fin 6)) := by
    ext j
    fin_cases j <;> norm_num [coefficients, Fin.add_def, Fin.ext_iff]
  rw [hfilter]
  decide

end
end Mo339875Counterexample

open Set OMA.S_mo_339875 Mo339875Counterexample
open scoped ENat

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339875.main) := by
  intro bound
  have increasing : StrictMono knots := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [knots]
  have nonzero : ∀ i, coefficients i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [coefficients]
  have witness_bound := bound 5 1 (1 / 4) knots coefficients
    (by norm_num) (by omega) (by norm_num) (by norm_num) increasing nonzero
  rw [four_changes] at witness_bound
  exact (by decide : ¬ ((5 : ℕ∞) ≤ 4)) (five_roots.trans witness_bound)
