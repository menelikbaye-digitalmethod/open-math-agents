import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Basic

/-!
# A lower bound for the lower triangular sum of a restricted Latin square

Sources:
https://mathoverflow.net/questions/339532
https://math.stackexchange.com/questions/3337523

The question uses restricted Latin squares: each row, each column, and
each of the two main diagonals contains every integer from 1 through n
exactly once. A value `k : Fin n` represents the integer `k.val + 1`.
The lower triangle is strictly below the main diagonal.

The bound below is Rob Pratt's stronger conjectured lower bound, stated
in the linked answer for odd n. The same bound holds for every positive n.
This does not assert that the bound is attained at every order.
-/

open scoped BigOperators

namespace OMA.S_mo_339532

def IsRestrictedLatin {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧
  (∀ j, Function.Bijective (fun i => L i j)) ∧
  Function.Bijective (fun i => L i i) ∧
  Function.Bijective (fun i => L i i.rev)

def lowerTriangleSum {n : ℕ} (L : Fin n → Fin n → Fin n) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if j < i then (L i j).val + 1 else 0

theorem main :
    ∀ n : ℕ, 0 < n → ∀ L : Fin n → Fin n → Fin n,
      IsRestrictedLatin L →
        (n - 1) * (n + 1) ^ 2 ≤ 6 * lowerTriangleSum L := by
  sorry

end OMA.S_mo_339532
