import OMAStatements.S_mo_116306
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_116306.main := by
  intro f hf ha a b D
  have hD (t : ℝ) : D f (t + 2 * Real.pi) = -D f t := by
    have h₁ := (hf (t + 2 * Real.pi)).hasDerivAt.scomp t ((hasDerivAt_id t).add_const (2 * Real.pi))
    change HasDerivAt (fun x : ℝ => f (x + 2 * Real.pi)) ((1 : ℝ) • deriv f (t + 2 * Real.pi)) t at h₁
    rw [funext ha] at h₁
    have hh := h₁.unique (hf t).hasDerivAt.neg
    simp only [one_smul] at hh
    dsimp [D]
    rw [hh, mul_neg]
  have hA (x : ℝ) : HasDerivAt a (2 / (1 + x^2)) x := by
    simpa [a, div_eq_mul_inv] using ((Real.hasDerivAt_arctan x).const_mul 2).sub_const (Real.pi / 2)
  have hB (x : ℝ) : HasDerivAt b (-(2 / (1 + x^2))) x := by
    simpa [b, div_eq_mul_inv] using ((Real.hasDerivAt_arctan x).const_mul 2).const_sub (Real.pi / 2)
  have hpos (x : ℝ) (hx : 0 < x) : a (1/x) = b x := by
    dsimp [a,b]
    rw [one_div, Real.arctan_inv_of_pos hx]
    ring
  have hneg (x : ℝ) (hx : x < 0) : a (1/x) = b x - 2 * Real.pi := by
    dsimp [a,b]
    rw [one_div, Real.arctan_inv_of_neg hx]
    ring
  have hden (x : ℝ) : (1 + (x : ℂ)^2) ≠ 0 := by
    exact_mod_cast (show (1 + x^2 : ℝ) ≠ 0 by positivity)
  refine ⟨hD, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [((hf (a x)).hasDerivAt.scomp x (hA x)).deriv]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_ofNat]
    dsimp only [D]
    field_simp [hden x] <;> ring
  · intro x
    rw [((hf (b x)).hasDerivAt.scomp x (hB x)).deriv]
    simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_ofNat]
    dsimp only [D]
    field_simp [hden x] <;> ring
  · intro x hx
    simp only [Function.comp_apply]
    rw [hpos x hx]
    exact ⟨rfl, rfl⟩
  · intro x hx
    have he : (b x - 2 * Real.pi) + 2 * Real.pi = b x := by ring
    have h₁ := ha (b x - 2 * Real.pi)
    have h₂ := hD (b x - 2 * Real.pi)
    rw [he] at h₁ h₂
    simp only [Function.comp_apply]
    rw [hneg x hx]
    exact ⟨by rw [h₁, neg_neg], by rw [h₂, neg_neg]⟩
