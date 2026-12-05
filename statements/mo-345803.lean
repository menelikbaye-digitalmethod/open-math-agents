import Mathlib
/-! # Injectivity radius of leaves of a foliation
https://mathoverflow.net/questions/345803

Use warped cylinders with metric dt² + L(t)² dθ² (θ modulo one).
On the compact annulus of width four, symmetric profiles give two identical
circles in each distance level below two. The first proposed bound says that
with unit boundary circumference the level at distance one admits a universal
positive radius. The second implication concerns a countable union of half
cylinders, with unrestricted uniform normal collar. We refute both. -/
namespace OMA.S_mo_345803
noncomputable section
def expAt (l : ℝ) (p : AddCircle (1 : ℝ)) (v : ℝ) : AddCircle (1 : ℝ) := p + ((v / l : ℝ) : AddCircle (1 : ℝ))
def ballInj (l r : ℝ) : Prop := ∀ p, Set.InjOn (expAt l p) (Set.Ioo (-r) r)
def positiveInj (L : ℕ → ℝ → ℝ) (t : ℝ) : Prop := ∃ r : ℝ, 0 < r ∧ ∀ n, ballInj (L n t) r
theorem main : (∃ r : ℝ, 0 < r ∧ ∀ f : ℝ → ℝ, ContDiff ℝ ⊤ f → (∀ t, 0 < f t) → (∀ t, f (4-t) = f t) → f 0 = 1 → ballInj (f 1) r) ∨ (∀ L : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ⊤ (L n)) → (∀ n t, 0 < L n t) → positiveInj L 0 → ∀ t : ℝ, 0 < t → positiveInj L t) := by sorry
end
end OMA.S_mo_345803
