import Mathlib

namespace OMA.S_arxiv_2611_20267

/-- Binary configurations on the nonnegative d-dimensional lattice. -/
abbrev Configuration (d : ℕ) := (Fin d → ℕ) → Bool

/-- Two configurations lie in the same shift class if two forward translates agree. -/
def ShiftEquivalent {d : ℕ} (x y : Configuration d) : Prop :=
  ∃ a b : Fin d → ℕ, ∀ k : Fin d → ℕ, x (k + a) = y (k + b)

/-- The universal hypersmooth relation E₁ on sequences of binary sequences. -/
def TailEquivalent (x y : ℕ → ℕ → Bool) : Prop :=
  ∃ N : ℕ, ∀ k : ℕ, x (N + k) = y (N + k)

/-- Schneider, Conjecture 1.1, using the characterization in Fact 2.1.1(ii). -/
theorem main : ∀ d : ℕ, 1 ≤ d →
    ∃ f : Configuration d → (ℕ → ℕ → Bool), Measurable f ∧
      ∀ x y : Configuration d, ShiftEquivalent x y ↔ TailEquivalent (f x) (f y) := by
  sorry

end OMA.S_arxiv_2611_20267
