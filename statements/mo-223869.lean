import Mathlib

namespace OMA.S_mo_223869

abbrev Weights (m : ℕ) := stdSimplex ℝ (Fin m)

def mix {m : ℕ} (c : Weights m) (a : Fin m → ℝ) : ℝ := ∑ j, c.val j * a j

def signLP {m : ℕ} {I : Type} (A : I → Fin m → ℝ) (t : ℝ) : Prop :=
  ∃ (sign : I → Bool) (c : Weights m), ∀ i,
    t ≤ if sign i then mix c (A i) else -(mix c (A i))

theorem main :
    (∀ (n m : ℕ) [NeZero n] [NeZero m] (A : Matrix (Fin n) (Fin m) ℝ),
      ∃ (c : Weights m) (i : Fin n), ∀ t : ℝ,
        (t ≤ |mix c (A i)| ↔ signLP A t) ∧
        (t ≤ |mix c (A i)| ↔ ∀ k, t ≤ |mix c (A k)|)) ∧
    (∀ (d m : ℕ) [NeZero m] (X : Set (Fin d → ℝ)), IsCompact X → X.Nonempty →
      ∀ f : Fin m → (Fin d → ℝ) → ℝ, (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (f j) X) →
      ∃ (c : Weights m) (x₀ : X), ∀ t : ℝ,
        (t ≤ |mix c (fun j => f j x₀)| ↔
          ∀ F : Finset X, signLP (fun k : F => fun j => f j k.val.val) t) ∧
        (t ≤ |mix c (fun j => f j x₀)| ↔ ∀ x : X, t ≤ |mix c (fun j => f j x)|)) := by
  sorry

end OMA.S_mo_223869
