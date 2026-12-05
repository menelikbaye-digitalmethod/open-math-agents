import Mathlib

/-!
# System of 2 linear q-difference equations with singular matrix

Source: https://mathoverflow.net/questions/154146
Credit: @marcusbuffett

The unknowns are the two coordinates of a function u with no regularity
assumption. When q is nonzero, solve by choosing a representative of each
nonzero orbit and propagating its value by the coefficient matrices and
their inverses. On a periodic orbit the propagated values must agree.
The origin has value zero, and for q = 0 the only solution is zero.
-/

open Matrix

namespace OMA.S_mo_154146

abbrev NonzeroReal := {x : ℝ // x ≠ 0}
abbrev Vector := Fin 2 → ℝ
abbrev Coefficients := ℝ → Matrix (Fin 2) (Fin 2) ℝ

def Solutions (q : ℝ) (A : Coefficients) (u : ℝ → Vector) : Prop :=
  ∀ x, u (q * x) = A x *ᵥ u x

noncomputable def dilation (q : ℝ) (hq : q ≠ 0) : Equiv.Perm NonzeroReal where
  toFun x := ⟨q * x.val, mul_ne_zero hq x.property⟩
  invFun x := ⟨q⁻¹ * x.val, mul_ne_zero (inv_ne_zero hq) x.property⟩
  left_inv x := Subtype.ext (by simp [hq])
  right_inv x := Subtype.ext (by simp [hq])

noncomputable def step (q : ℝ) (hq : q ≠ 0) (A : Coefficients)
    (hA : ∀ x ≠ 0, (A x).det ≠ 0) : Equiv.Perm (NonzeroReal × Vector) where
  toFun xv := (dilation q hq xv.1, A xv.1 *ᵥ xv.2)
  invFun xv := let x := (dilation q hq).symm xv.1; (x, (A x)⁻¹ *ᵥ xv.2)
  left_inv xv := by
    dsimp
    rw [Equiv.symm_apply_apply]
    exact Prod.ext rfl (by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hA _ xv.1.property)),
        Matrix.one_mulVec])
  right_inv xv := by
    dsimp
    rw [Equiv.apply_symm_apply]
    exact Prod.ext rfl (by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.2 (hA _ ((dilation q hq).symm xv.1).property)), Matrix.one_mulVec])

theorem main : ∀ (q : ℝ) (A : Coefficients), q < 1 →
    (∀ i j : Fin 2, AnalyticOnNhd ℝ (fun x ↦ A x i j) Set.univ) →
    (∀ x i j, A x i j ∈ Set.Icc 0 1) →
    (A 0).det = 0 → (1 - A 0).det ≠ 0 →
    ∀ hA : ∀ x ≠ 0, (A x).det ≠ 0,
    (q = 0 → ∀ u, Solutions q A u ↔ u = 0) ∧
    ∀ hq : q ≠ 0,
      let d := dilation q hq
      let T := step q hq A hA
      ∃ r : NonzeroReal → NonzeroReal,
        (∀ x, ∃ k : ℤ, (d ^ k) (r x) = x) ∧
        (∀ x, r (d x) = r x) ∧
        ∀ u, Solutions q A u ↔
          u 0 = 0 ∧ ∃ b : NonzeroReal → Vector,
            ∀ (x : NonzeroReal) (k : ℤ), (d ^ k) (r x) = x →
              u x = ((T ^ k) (r x, b (r x))).2 := by
  sorry

end OMA.S_mo_154146
