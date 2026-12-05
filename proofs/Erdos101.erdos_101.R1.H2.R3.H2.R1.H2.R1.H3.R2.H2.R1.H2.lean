import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1

open MvPolynomial

private theorem affine_evaluation (f : MvPolynomial (Fin 2) ℝ) (hf : f.totalDegree ≤ 1)
    (v : Fin 2 → ℝ) :
    eval v f = f.coeff 0 + f.coeff (Finsupp.single 0 1) * v 0 +
      f.coeff (Finsupp.single 1 1) * v 1 := by
  classical
  let e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e₁ : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have e₀_ne : e₀ ≠ 0 := by simp [e₀]
  have e₁_ne : e₁ ≠ 0 := by simp [e₁]
  have e_ne : e₀ ≠ e₁ := by simp [e₀, e₁, Finsupp.single_eq_single_iff]
  have support_cases : ∀ d ∈ f.support, d = 0 ∨ d = e₀ ∨ d = e₁ := by
    intro d hd
    have hsum := (le_totalDegree hd).trans hf
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hsum
    have cases : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨
        (d 0 = 0 ∧ d 1 = 1) := by omega
    rcases cases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left
      ext i
      fin_cases i
      · exact h0
      · exact h1
    · right; left
      ext i
      fin_cases i <;> simp [e₀, h0, h1]
    · right; right
      ext i
      fin_cases i <;> simp [e₁, h0, h1]
  have form : f = C (f.coeff 0) + monomial e₀ (f.coeff e₀) + monomial e₁ (f.coeff e₁) := by
    ext d
    by_cases h0 : d = 0
    · subst d
      simp [coeff_C, coeff_monomial, e₀_ne, e₁_ne]
    by_cases h₀ : d = e₀
    · subst d
      simp [coeff_C, coeff_monomial, Ne.symm e₀_ne, Ne.symm e_ne]
    by_cases h₁ : d = e₁
    · subst d
      simp [coeff_C, coeff_monomial, Ne.symm e₁_ne, e_ne]
    have hz : f.coeff d = 0 := by
      by_contra hc
      exact (support_cases d (mem_support_iff.mpr hc)).elim h0 (Or.elim · h₀ h₁)
    simp [hz, coeff_C, coeff_monomial, Ne.symm h0, Ne.symm h₀, Ne.symm h₁]
  conv_lhs => rw [form]
  rw [← C_mul_X_eq_monomial, ← C_mul_X_eq_monomial]
  simp [e₀, e₁]

private theorem nonzero_tangent (a b : ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ a * v 0 + b * v 1 = 0 := by
  by_cases ha : a = 0
  · refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
    · intro hz
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hz
      simp at h0
    · simp [ha]
  · refine ⟨EuclideanSpace.single 0 b + EuclideanSpace.single 1 (-a), ?_, ?_⟩
    · intro hz
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hz
      apply ha
      simpa [PiLp.single_apply, PiLp.add_apply, PiLp.zero_apply] using h1
    · simp [PiLp.add_apply]
      ring

private theorem affine_zero_contains_line (f : MvPolynomial (Fin 2) ℝ) (hf : f.totalDegree ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : eval (fun i => p i) f = 0) :
    ∃ x y : EuclideanSpace ℝ (Fin 2), x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
      ∀ q : EuclideanSpace ℝ (Fin 2), q ∈ line[ℝ, x, y] → eval (fun i => q i) f = 0 := by
  obtain ⟨v, hv, htan⟩ := nonzero_tangent (f.coeff (Finsupp.single 0 1)) (f.coeff (Finsupp.single 1 1))
  have hpv : p ≠ p + v := by
    intro hh
    have hh' : p + v = p + 0 := by simpa only [add_zero] using hh.symm
    exact hv (add_left_cancel hh')
  refine ⟨p, p + v, hpv, left_mem_affineSpan_pair ℝ _ _, ?_⟩
  intro q hq
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  rw [AffineMap.lineMap_apply_module', add_sub_cancel_left]
  rw [affine_evaluation f hf] at hp ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination hp + t * htan


theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1.H2 := by
  intro f _ hdegree p hp
  exact affine_zero_contains_line f hdegree p hp
