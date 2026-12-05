import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R1

-- Credit: @Oceanswave

/-!
# Generalized Riemann Hypothesis: Functional-Equation and Conjugate-Symmetry Quarter-Strip Reduction

`DirichletCharacter.simple_prop_one_hundred.R1.H1` states the Generalized Riemann Hypothesis (GRH)
for all primitive Dirichlet characters `χ` mod `M` (`[NeZero M]`) on the entire open critical strip
`0 < s.re < 1`.

This reduction achieves the full fourfold symmetry reduction of GRH to the **upper right open
quarter-strip** `{s : ℂ | 1 / 2 < s.re ∧ s.re < 1 ∧ 0 ≤ s.im}`, separating `riemannZeta` (`M = 1`)
from primitive characters of conductor `M ≥ 3`:
1. **No primitive character mod `2`**: every unit of `ZMod 2` equals `1`, forcing conductor `1 ≠ 2`.
2. **Functional-equation reflection `s ↦ 1 - s`**: for any primitive `χ` mod `M` and `0 < s.re < 1`,
   `gammaFactor χ s ≠ 0` (`Gammaℝ s ≠ 0` for even `χ`, `Gammaℝ (s + 1) ≠ 0` for odd `χ`), so
   `L(s, χ) = 0` forces `completedLFunction χ s = 0`, whence `completedLFunction_one_sub` for the
   primitive inverse character `χ⁻¹` forces `L(1 - s, χ⁻¹) = 0`.
3. **Conjugate symmetry `s ↦ starRingEnd ℂ s`**: analytic continuation on `{1}ᶜ` from `1 < s.re`
   yields `L(starRingEnd ℂ s, χ⁻¹) = starRingEnd ℂ (L(s, χ))`.

* `H1`: Nonexistence of primitive characters mod `2`, primitivity of `χ⁻¹`, functional-equation
  zero reflection `(s, χ) ↦ (1 - s, χ⁻¹)` on `0 < s.re < 1`, and conjugate symmetry on `{1}ᶜ`.
* `H2`: Quarter-strip GRH (`1 / 2 < s.re < 1`, `0 ≤ s.im`) split into `riemannZeta` and primitive
  Dirichlet characters of conductor `M ≥ 3`.
-/

namespace OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H1_R1

/-- Classical symmetries of primitive Dirichlet L-functions: no primitive character exists mod `2`;
for every primitive `χ` mod `M`, `χ⁻¹` is primitive, critical-strip zeros reflect via
`(s, χ) ↦ (1 - s, χ⁻¹)`, and `L(star s, χ⁻¹) = star (L(s, χ))` for `s ≠ 1`. -/
def H1 : Prop :=
  (∀ χ : DirichletCharacter ℂ 2, ¬ χ.IsPrimitive) ∧
  (∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    χ⁻¹.IsPrimitive ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 →
      DirichletCharacter.LFunction χ⁻¹ (1 - s) = 0) ∧
    (∀ s : ℂ, s ≠ 1 →
      DirichletCharacter.LFunction χ⁻¹ (starRingEnd ℂ s) =
        starRingEnd ℂ (DirichletCharacter.LFunction χ s)))

/-- Upper right quarter-strip GRH: nonvanishing on `1 / 2 < s.re < 1`, `0 ≤ s.im` for `riemannZeta`
and for every primitive Dirichlet character of conductor `M ≥ 3`. -/
def H2 : Prop :=
  (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → 0 ≤ s.im → riemannZeta s ≠ 0) ∧
  (∀ (M : ℕ) [NeZero M], 3 ≤ M → ∀ χ : DirichletCharacter ℂ M, χ.IsPrimitive →
    ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → 0 ≤ s.im →
      DirichletCharacter.LFunction χ s ≠ 0)

theorem main : H1 → H2 → OMA.R_DirichletCharacter_simple_prop_one_hundred_R1.H1 := by
  intro h1 h2 M hneM χ hχ s hs0 hs_pos hs_lt
  obtain ⟨hno2, hsym⟩ := h1
  obtain ⟨hzeta, hprim⟩ := h2
  by_contra hne_half
  have hex_quarter :
      ∃ (ψ : DirichletCharacter ℂ M), ψ.IsPrimitive ∧
        ∃ w : ℂ, (1 / 2 : ℝ) < w.re ∧ w.re < 1 ∧ 0 ≤ w.im ∧
          DirichletCharacter.LFunction ψ w = 0 := by
    obtain ⟨hinv_prim, hrefl, hconj⟩ := hsym M χ hχ
    rcases lt_or_gt_of_ne hne_half with hlt | hgt
    · have hu_gt : (1 / 2 : ℝ) < (1 - s).re := by
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      have hu_lt : (1 - s).re < 1 := by
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      have hu0 : DirichletCharacter.LFunction χ⁻¹ (1 - s) = 0 := hrefl s hs_pos hs_lt hs0
      rcases le_or_gt 0 (1 - s).im with him | him
      · exact ⟨χ⁻¹, hinv_prim, 1 - s, hu_gt, hu_lt, him, hu0⟩
      · obtain ⟨hinv2_prim, _, hconj2⟩ := hsym M χ⁻¹ hinv_prim
        have hu1 : 1 - s ≠ 1 := by
          intro heq
          have hre := congrArg Complex.re heq
          simp only [Complex.sub_re, Complex.one_re] at hre
          linarith
        have hc_gt : (1 / 2 : ℝ) < (starRingEnd ℂ (1 - s)).re := by
          rw [Complex.conj_re]
          exact hu_gt
        have hc_lt : (starRingEnd ℂ (1 - s)).re < 1 := by
          rw [Complex.conj_re]
          exact hu_lt
        have hc_im : 0 ≤ (starRingEnd ℂ (1 - s)).im := by
          rw [Complex.conj_im]
          linarith
        have hc0 : DirichletCharacter.LFunction (χ⁻¹)⁻¹ (starRingEnd ℂ (1 - s)) = 0 := by
          rw [hconj2 (1 - s) hu1, hu0, map_zero]
        exact ⟨(χ⁻¹)⁻¹, hinv2_prim, starRingEnd ℂ (1 - s), hc_gt, hc_lt, hc_im, hc0⟩
    · rcases le_or_gt 0 s.im with him | him
      · exact ⟨χ, hχ, s, hgt, hs_lt, him, hs0⟩
      · have hs1 : s ≠ 1 := by
          intro heq
          have hre := congrArg Complex.re heq
          simp only [Complex.one_re] at hre
          linarith
        have hc_gt : (1 / 2 : ℝ) < (starRingEnd ℂ s).re := by
          rw [Complex.conj_re]
          exact hgt
        have hc_lt : (starRingEnd ℂ s).re < 1 := by
          rw [Complex.conj_re]
          exact hs_lt
        have hc_im : 0 ≤ (starRingEnd ℂ s).im := by
          rw [Complex.conj_im]
          linarith
        have hc0 : DirichletCharacter.LFunction χ⁻¹ (starRingEnd ℂ s) = 0 := by
          rw [hconj s hs1, hs0, map_zero]
        exact ⟨χ⁻¹, hinv_prim, starRingEnd ℂ s, hc_gt, hc_lt, hc_im, hc0⟩
  obtain ⟨ψ, hψ, w, hw_gt, hw_lt, hw_im, hw0⟩ := hex_quarter
  have hM0 : M ≠ 0 := hneM.out
  by_cases hM1 : M = 1
  · subst hM1
    rw [DirichletCharacter.LFunction_modOne_eq] at hw0
    exact hzeta w hw_gt hw_lt hw_im hw0
  · by_cases hM2 : M = 2
    · subst hM2
      exact hno2 ψ hψ
    · exact hprim M (by omega) ψ hψ w hw_gt hw_lt hw_im hw0

end OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H1_R1
