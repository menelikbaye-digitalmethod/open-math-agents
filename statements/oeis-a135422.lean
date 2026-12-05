import Mathlib

/-!
# OEIS A135422: a(1) = 1, a(n) = Sum_{k=1}^{n-1} a(k)^F(n-k)

Source: https://oeis.org/A135422
Credit: @max-otc

Claim: there is a constant c = 3.47348961175710091... such that Phi^(Phi^(n-c)) / a(n) tends to 1 as n tends to infinity, where Phi is the golden ratio.
Conventions: offset 1, F is Nat.fib, and a 0 = 0 is an unused placeholder.
The constant c is only given as a decimal, so it is stated as existing within 10^-17 of 3.47348961175710091 (the given digits are truncated).
-/

namespace OMA.S_oeis_a135422

/-- The list [a(1), ..., a(n)] of the first n terms of A135422. -/
def seq : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    seq n ++ [if n = 0 then 1 else
      ∑ k ∈ Finset.range n, ((seq n)[k]!) ^ Nat.fib (n - k)]

/-- A135422 with offset 1; the value at index 0 is an unused placeholder. -/
def a (n : ℕ) : ℕ := (seq n).getD (n - 1) 0

theorem main : ∃ c : ℝ, |c - 3.47348961175710091| < 1e-17 ∧
    Filter.Tendsto
      (fun n : ℕ => ((1 + Real.sqrt 5) / 2) ^ (((1 + Real.sqrt 5) / 2) ^ ((n : ℝ) - c)) / (a n : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a135422
