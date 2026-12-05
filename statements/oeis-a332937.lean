import Mathlib

namespace OMA.S_oeis_a332937

noncomputable def base (m : ℕ) : ℕ := ⌊(m:ℝ) * Real.goldenRatio⌋₊

/-- Kimberling's one-based row and column formula for the Wythoff array. -/
noncomputable def W (m k : ℕ) : ℕ :=
  Nat.fib (k+1)*base m + (m-1)*Nat.fib k

noncomputable def a (m : ℕ) := Nat.gcd (W m 1) (W m 2)

noncomputable def fraction (N : ℕ) : ℝ :=
  ((Finset.Icc 1 N).filter (fun m => a m = 1)).card / (N:ℝ)

/-- Five is the exact maximum run of primitive rows. Every row just after a
prime greater than three is primitive. The limiting proportion is 6/π². -/
theorem main :
    (∀ m k : ℕ, Nat.gcd (W m k) (W m (k+1)) = a m) ∧
    (∀ m ≥ 1, ∃ i < 6, a (m+i) ≠ 1) ∧
    (∀ i < 5, a (36+i) = 1) ∧
    (∀ p : ℕ, p.Prime → 3 < p → a (p+1) = 1) ∧
    Filter.Tendsto fraction Filter.atTop (nhds (6/Real.pi^2)) := by
  sorry

end OMA.S_oeis_a332937
