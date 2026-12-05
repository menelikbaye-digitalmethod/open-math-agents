import Mathlib

/-!
# OEIS A242105: growth conjecture

Source: https://oeis.org/A242105
Credit: @max-otc

a(n) counts strictly increasing sequences x(1)<...<x(n) of nonnegative integers with x(k) ≤ k^2 for all k.
Conjecture (Kotesovec): lim_{n→∞} a(n)^(1/n) / n = 2.
Conventions: offset 0, so a(0) = 1 (the empty sequence). Since x(n) ≤ n^2, values lie in {0,...,n^2}, and the sequence is encoded as a function Fin n → Fin (n^2+1), with index k (0-based) bounded by (k+1)^2.
-/

namespace OMA.S_oeis_a242105

/-- Number of strictly increasing sequences of length n of nonnegative integers with x(k) ≤ k^2 (1-indexed). -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun f : Fin n → Fin (n^2+1) =>
    (∀ i j : Fin n, i < j → f i < f j) ∧ ∀ k : Fin n, (f k : ℕ) ≤ ((k : ℕ) + 1)^2)).card

theorem main : Filter.Tendsto (fun n : ℕ => ((a n : ℝ) ^ ((1 : ℝ) / n)) / (n : ℝ))
    Filter.atTop (nhds 2) := by
  sorry

end OMA.S_oeis_a242105
