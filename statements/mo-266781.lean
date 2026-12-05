import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Choose.Sum

open Finset

namespace OMA.S_mo_266781

def weight (n k : ℕ) : ℕ := (n + k).choose k * n.choose k

def alternating (n : ℕ) (g : ℕ → ℂ) : ℂ :=
  ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (weight n k : ℂ) * g k

def weightSum (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), (weight n k : ℝ)

/-- The exact worst-case amplification of componentwise absolute input errors.
Already at the constant input the output has modulus one and the sharp factor
grows at least exponentially. -/
theorem main :
    ∀ n : ℕ, alternating n (fun _ => 1) = (-1 : ℂ) ^ n ∧
      (2 : ℝ) ^ n ≤ weightSum n ∧
      ∀ δ : ℝ, 0 ≤ δ →
        (∀ g h : ℕ → ℂ, (∀ k ≤ n, ‖g k - h k‖ ≤ δ) →
          ‖alternating n g - alternating n h‖ ≤ δ * weightSum n) ∧
        (∃ g : ℕ → ℂ, (∀ k ≤ n, ‖g k - 1‖ ≤ δ) ∧
          ‖alternating n g - alternating n (fun _ => 1)‖ = δ * weightSum n) := by
  sorry

end OMA.S_mo_266781
