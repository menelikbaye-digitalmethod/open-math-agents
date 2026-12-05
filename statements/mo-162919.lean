import Mathlib
/-! # 3d-analog of “every 2d oriented manifold is complex”
https://mathoverflow.net/questions/162919

Counterexample formulation on compact mapping tori of torus automorphisms. On
R³/(integer translations in x,y; (x,y,t) ↦ (s x,y,t+1)), write the positive
contact form of a strictly pseudoconvex CR structure as A dx+B dy+C dt.
Its contact volume is V dx∧dy∧dt. We include the tensor descent law for V
explicitly, as well as its defining exterior derivative formula. Nonexistence
even of these necessary data rules out the proposed universal conclusion.
-/
namespace OMA.S_mo_162919
abbrev E := Fin 3 → ℝ
def shift (s : ℝ) (p : E) : E := ![s*p 0,p 1,p 2+1]
noncomputable def partialD (i : Fin 3) (f : E → ℝ) (p : E) : ℝ := fderiv ℝ f p (Pi.single i 1)
def CRContactData (s : ℝ) : Prop := ∃ (a : Fin 3 → E → ℝ) (v : E → ℝ),
  (∀ i, ContDiff ℝ (⊤ : ℕ∞) (a i)) ∧ Continuous v ∧
  (∀ i p (m n : ℤ), a i ![p 0+m,p 1+n,p 2] = a i p) ∧
  (∀ i p, a i (shift s p) * (if i=0 then s else 1) = a i p) ∧
  (∀ p, v p = a 0 p*(partialD 1 (a 2) p-partialD 2 (a 1) p) + a 1 p*(partialD 2 (a 0) p-partialD 0 (a 2) p) + a 2 p*(partialD 0 (a 1) p-partialD 1 (a 0) p)) ∧
  (∀ p, v (shift s p)*s = v p) ∧ ∀ p, v p ≠ 0
/-- Necessary consequence of the proposed CR existence theorem on the family of compact mapping tori above. -/
theorem main : ∀ s : ℝ, (s = 1 ∨ s = -1) → CRContactData s := by sorry
end OMA.S_mo_162919
