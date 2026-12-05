import Mathlib

/-!
# Sensitivity of bounded omega-limit sets of homogeneous piecewise linear maps

Source https://arxiv.org/abs/2504.04778

A counterexample to Conjecture 1 (jj) in Section 5. The phase space `ℂ × ℝ`
has real dimension three. Each linear piece has the same unique fixed point.
The fixed point is a hyperbolic sink, so the exception for local invariant
sets associated with a nonhyperbolic fixed point does not apply.
-/

noncomputable section

namespace OMA.S_arxiv_2504_04778

open Function Set Filter
open scoped Topology

abbrev Phase := ℂ × ℝ

def Omega (T : Phase → Phase) (a : Phase) : Set Phase :=
  {p | ∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, dist ((T^[k]) a) p < ε}

def DenseCycles (T : Phase → Phase) (A : Set Phase) : Prop :=
  A ⊆ closure {p ∈ A | ∃ k > 0, (T^[k]) p = p}

def Sensitive (T : Phase → Phase) (A : Set Phase) : Prop :=
  ∃ δ > 0, ∀ p ∈ A, ∀ ε > 0, ∃ q ∈ A, dist q p < ε ∧
    ∃ k : ℕ, δ ≤ dist ((T^[k]) q) ((T^[k]) p)

def Admissible (T : Phase → Phase) : Prop :=
  (∃ m : ℕ, ∃ L : Fin m → Phase →ₗ[ℝ] Phase,
    (∀ i p, L i p = p ↔ p = 0) ∧ ∀ p, ∃ i, T p = L i p) ∧ ¬ Continuous T

def HyperbolicSink (T : Phase → Phase) : Prop :=
  ∃ r > 0, ∃ c ∈ Ioo (0 : ℝ) 1, ∀ p, ‖p‖ < r → T p = c • p

/-- Conjecture 1 (jj) predicts sensitivity when periodic points fail to be dense.
Here the bounded omega-limit set is invariant and the fixed point is hyperbolic. -/
theorem main : ∃ (T : Phase → Phase) (a : Phase),
    Admissible T ∧ HyperbolicSink T ∧
    Bornology.IsBounded (Omega T a) ∧ (0 : Phase) ∉ Omega T a ∧
    T '' Omega T a = Omega T a ∧ ¬ DenseCycles T (Omega T a) ∧
    ¬ Sensitive T (Omega T a) := by
  sorry

end OMA.S_arxiv_2504_04778
