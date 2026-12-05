import Mathlib

/-!
# A logarithmic bound for feedback arc sets at high directed girth

Source: https://mathoverflow.net/questions/355481
Credit: @romechenko

The arc set has no parallel copies. Opposite arcs are allowed, and a
loop is a directed cycle of length one. The proposed bound asks for a
constant independent of the graph and of the girth parameter.
-/

namespace OMA.S_mo_355481

abbrev ArcSet (n : ℕ) := Finset (Fin n × Fin n)

def HasCycleOfLength {n : ℕ} (A : ArcSet n) (l : ℕ) : Prop :=
  ∃ t : ℕ, l = t + 1 ∧
    ∃ v : Fin (t + 1) ↪ Fin n, ∀ i : Fin (t + 1), (v i, v (i + 1)) ∈ A

theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (A : ArcSet n) (k : ℝ), 1 ≤ k →
        (∀ l : ℕ, HasCycleOfLength A l → (A.card : ℝ) ≤ k * (l : ℝ)) →
        ∃ X : ArcSet n, X ⊆ A ∧
          (∀ l : ℕ, ¬ HasCycleOfLength (A \ X) l) ∧
          (X.card : ℝ) ≤ C * k * (1 + Real.log k) := by
  sorry

end OMA.S_mo_355481
