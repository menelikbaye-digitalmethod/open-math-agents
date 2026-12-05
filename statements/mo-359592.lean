import Mathlib

/-!
# Sharp uniform error of lower double Diophantine approximation

Source: https://mathoverflow.net/questions/359592 (Q2).
The greatest lower admissible product is characterized by `IsGreatest`.
-/
namespace OMA.S_mo_359592

def ProductAt (n : ℕ) (z : ℝ) : Prop :=
  ∃ p q r s : ℕ, p < q ∧ q ≤ n ∧ r < s ∧ s ≤ n ∧
    z = ((p : ℝ) / q) * ((r : ℝ) / s)

def Errors (n : ℕ) : Set ℝ :=
  {e | ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∃ z : ℝ,
    IsGreatest {x | ProductAt n x ∧ x ≤ a} z ∧ e = a-z}

theorem main : ∀ n : ℕ, 0 < n →
    (∀ a : ℝ, 0 < a → a < 1 → ∃ z : ℝ,
      IsGreatest {x | ProductAt n x ∧ x ≤ a} z) ∧
    IsLUB (Errors n) (1 - (((n : ℝ) - 1) / n)^2) := by
  sorry

end OMA.S_mo_359592
