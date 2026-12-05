import Mathlib

/-!
# OEIS A246513: (4/n^2) * Sum_{k=0..n-1} k * A246459(k) is an integer

Source: https://oeis.org/A246513
Credit: Sudharsan Rajendiran

A246513(n) = `(4/n^2) * Sum_{k=0..n-1} k * A246459(k)` (offset 1), where
`A246459(k) = Sum_{j=0..k} C(k,j)^2 * C(2j,j) * (2j+1)`. The entry conjectures that `a(n)` is always an
integer (Mark van Hoeij later noted a formula proving it). We state the integrality as the
divisibility `n^2 ∣ 4 * Sum_{k=0..n-1} k * A246459(k)` in `ℕ` for every `n ≥ 1`.
-/

namespace OMA.S_oeis_a246513

/-- A246459(k) = Sum_{j=0..k} C(k,j)^2 * C(2j,j) * (2j+1). -/
def b (k : ℕ) : ℕ := ∑ j ∈ Finset.range (k + 1), k.choose j ^ 2 * (2 * j).choose j * (2 * j + 1)

theorem main : ∀ n : ℕ, 1 ≤ n → n ^ 2 ∣ 4 * ∑ k ∈ Finset.range n, k * b k := by
  sorry

end OMA.S_oeis_a246513
