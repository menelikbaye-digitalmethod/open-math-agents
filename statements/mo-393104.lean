import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Two-positive-kernel optimization under one linear constraint

Source: https://mathoverflow.net/questions/393104

The integrated kernels in the question define two symmetric bilinear forms.
The theorem works on their common real vector space, without assumptions
about joint eigenvectors. Assume strict positivity of the two induced
quadratic forms on nonzero vectors. The normal equation is necessary and
sufficient for attaining the constrained minimum, and determines at most
one feasible vector. This characterization does not require prior existence.

The auxiliary scalar weight is the first square root divided by their sum.
With this weight, the square of the original objective is the minimum of
the blended quadratic objective over weights in the open unit interval.
Thus a family of single weighted-quadratic constrained problems suffices.
The final assertion gives the weighted constrained optimizer by scaling a
solution of one linear equation, when that solution exists.
-/

namespace OMA.S_mo_393104

abbrev Bilinear (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  E →ₗ[ℝ] E →ₗ[ℝ] ℝ

noncomputable def cost {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B C : Bilinear E) (x : E) : ℝ := Real.sqrt (B x x) + Real.sqrt (C x x)

noncomputable def mix {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B C : Bilinear E) (theta : ℝ) (x : E) : ℝ :=
  B x x / theta + C x x / (1 - theta)

noncomputable def balance {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B C : Bilinear E) (x : E) : ℝ := Real.sqrt (B x x) / cost B C x

def Minimize {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B C : Bilinear E) (L : E →ₗ[ℝ] ℝ) (x : E) : Prop :=
  L x = 1 ∧ ∀ y, L y = 1 → cost B C x ≤ cost B C y

def NormalEquation {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B C : Bilinear E) (L : E →ₗ[ℝ] ℝ) (x : E) : Prop :=
  ∀ h, B x h / Real.sqrt (B x x) + C x h / Real.sqrt (C x x) = cost B C x * L h

theorem main : ∀ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B C : Bilinear E) (L : E →ₗ[ℝ] ℝ),
    (∀ x y, B x y = B y x) → (∀ x y, C x y = C y x) →
    (∀ x, x ≠ 0 → 0 < B x x) → (∀ x, x ≠ 0 → 0 < C x x) →
    (∀ x, L x = 1 →
      0 < balance B C x ∧ balance B C x < 1 ∧
      mix B C (balance B C x) x = (cost B C x) ^ 2 ∧
      (∀ theta, 0 < theta → theta < 1 → (cost B C x) ^ 2 ≤ mix B C theta x) ∧
      (Minimize B C L x ↔ NormalEquation B C L x)) ∧
    (∀ x y, Minimize B C L x → Minimize B C L y → x = y) ∧
    (∀ theta, 0 < theta → theta < 1 → ∀ u : E, u ≠ 0 →
      (∀ h, B u h / theta + C u h / (1 - theta) = L h) →
      let x := (L u)⁻¹ • u
      0 < L u ∧ L x = 1 ∧ mix B C theta x = (L u)⁻¹ ∧
        ∀ y : E, L y = 1 → mix B C theta x ≤ mix B C theta y) := by
  sorry

end OMA.S_mo_393104
