import Mathlib

/-! # How do you estimate this bilinear exponential sum?
https://mathoverflow.net/questions/509842

Write the rational polynomial in common-denominator form `P / D`.
-/
namespace OMA.S_mo_509842
open Finset

theorem main : ∀ (P : Polynomial ℤ) (D M N : ℕ), 0 < D →
    let R := ((range D).filter (fun n : ℕ => (D : ℤ) ∣ P.eval (n : ℤ))).card
    ‖(∑ m ∈ range M, ∑ n ∈ range N, Complex.exp
      ((((m : ℂ) * ((P.eval (n : ℤ) : ℤ) : ℂ)) / (D : ℂ)) * (2 * Real.pi * Complex.I))) -
      (M / D : ℕ) * ((N / D : ℕ) : ℂ) * (D : ℂ) * R‖ ≤
      ((M % D : ℕ) : ℝ) * N + (D : ℝ) * (M / D : ℕ) * (N % D : ℕ) := by sorry
end OMA.S_mo_509842
