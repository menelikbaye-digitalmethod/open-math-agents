import Mathlib

/-!
# Classifying connections on a vector bundle
Source: https://mathoverflow.net/questions/23454
Counterexample to the equivalence question on the trivial real line bundle over the plane.
A smooth coefficient pair A defines the horizontal plane as the graph of
u ↦ z (A₁ u₁ + A₂ u₂); these graphs complement the vertical line and are scale-invariant.
A map over the identity has the form (p,z) ↦ (p,g(p,z)).
-/
namespace OMA.S_mo_23454
abbrev P := ℝ × ℝ
abbrev E := P × ℝ
def liftV (A : P → P) (q : E) (u : P) : E :=
  (u, q.2 * ((A q.1).1 * u.1 + (A q.1).2 * u.2))
def Equivalent (A B : P → P) : Prop := ∃ (g k : E → ℝ),
  ContDiff ℝ ⊤ g ∧ ContDiff ℝ ⊤ k ∧
  (∀ p z, k (p,g (p,z)) = z) ∧ (∀ p z, g (p,k (p,z)) = z) ∧
  ∀ q u, fderiv ℝ g q (liftV A q u) = (liftV B (q.1,g q) u).2

theorem main : ∃ A B : P → P, ContDiff ℝ ⊤ A ∧ ContDiff ℝ ⊤ B ∧ ¬ Equivalent A B := by
  sorry
end OMA.S_mo_23454
