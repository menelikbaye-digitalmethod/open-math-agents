import Mathlib
/-! # From classical to quantum mechanics
https://mathoverflow.net/questions/258975

Test the proposed passage from the de Rham class to the first Hochschild class of a quantization on the family of symplectic planes `(ℝ²,c dx∧dy)`. The antisymmetric part must be the classical Poisson bracket (correspondence principle); changing Hochschild representative adds a coboundary. `cohom` says the difference of forms is `d(a dx + b dy)`.
-/
namespace OMA.S_mo_258975
open scoped ContDiff
abbrev E := ℝ × ℝ
abbrev A := {f : E → ℝ // ContDiff ℝ ∞ f}
def prod (f g : A) : A := ⟨_, f.2.mul g.2⟩
def area (c : ℝ) (u v : E) := c * (u.1*v.2 - v.1*u.2)
def cohom (c d : ℝ) := ∃ a b : E → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ ∀ p u v : E,
  area c u v - area d u v = (fderiv ℝ a p u * v.1 + fderiv ℝ b p u * v.2) - (fderiv ℝ a p v * u.1 + fderiv ℝ b p v * u.2)
noncomputable def poisson (c : ℝ) (f g : A) (p : E) := (fderiv ℝ f.val p (1,0) * fderiv ℝ g.val p (0,1) - fderiv ℝ g.val p (1,0) * fderiv ℝ f.val p (0,1)) / c
 theorem main : ∃ C : ℝ → A → A → A, (∀ c, c ≠ 0 → ∀ f g p, (C c f g).1 p - (C c g f).1 p = poisson c f g p) ∧ (∀ c d, c ≠ 0 → d ≠ 0 → cohom c d → ∃ T : A → A, ∀ f g p, (C c f g).1 p - (C d f g).1 p = f.1 p * (T g).1 p - (T (prod f g)).1 p + (T f).1 p * g.1 p) := by sorry
end OMA.S_mo_258975
