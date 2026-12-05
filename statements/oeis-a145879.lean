import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.GroupTheory.Perm.Fin

/-!
# Midpoints of decreasing triples in permutations

Mikhail Kurkov conjectured the two-index recurrence on December 26, 2023.
The sequence was introduced by Emeric Deutsch in 2008.
Source: https://oeis.org/A145879
Credit: @GlobalARB

A midpoint is a position with a larger entry before it and a smaller entry
after it. Each such position is counted once even if many triples witness it.
The row on permutations of size `n+1` is given by `R n 0`.
-/

namespace OMA.S_oeis_a145879

open Finset Polynomial
open scoped BigOperators Classical

/-- The auxiliary polynomials in Kurkov's recurrence. -/
noncomputable def R : ℕ → ℕ → Polynomial ℕ
  | 0, _ => 1
  | n+1, q =>
      (1 + q * (X : Polynomial ℕ)) * R n (q+1) + ∑ j ∈ range (q+1), R n j

/-- Number of permutations of `m` letters with exactly `k` midpoint positions. -/
noncomputable def T (m k : ℕ) : ℕ :=
  (univ.filter (fun e : Equiv.Perm (Fin m) =>
    (univ.filter (fun i : Fin m =>
      (∃ j < i, e i < e j) ∧ (∃ l, i < l ∧ e l < e i))).card = k)).card

theorem main : ∀ n k : ℕ, T (n+1) k = (R n 0).coeff k := by
  sorry

end OMA.S_oeis_a145879
