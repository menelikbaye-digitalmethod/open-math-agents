import Mathlib

/-!
# OEIS A333406: climbing over a(n) commas meets a term with nonprime leftmost digit

Source: https://oeis.org/A333406
Credit: Sudharsan Rajendiran

A333406 is the lexicographically earliest sequence of distinct positive integers such that if
`a(n)` climbs over `a(n)` commas to the right, it is met by a term whose leftmost digit is
nonprime; that is, the leftmost decimal digit of `a(n + a(n))` is not prime (not 2, 3, 5, 7).
Eric Angelini and Carole Dubois (Mar 2020) conjecture that it is a permutation of the positive
integers. We state: `a` is a bijection from `{n | 1 ≤ n}` onto `{m | 1 ≤ m}`.

Conventions: offset 1 (`a 0 = 0` is junk). The sequence is built greedily: `terms k` is the list
`[a(1), ..., a(k)]`, and the next term is the least unused positive integer that, if its position
`p` equals `j + a(j)` for some earlier `j`, has nonprime leftmost digit. Each condition only
constrains the term at the target position and is always satisfiable (e.g. by unused numbers with
leading digit 1), so the greedy choice never dead-ends and gives the lexicographically earliest
sequence. In the list (0-indexed) the term at index `k` is `a(k+1)`, so the new position
`L.length + 1` is constrained iff `k + L.getD k 0 = L.length` for some `k < L.length`. The leftmost
digit of `m` is `(Nat.digits 10 m).getLastD 0`. This reproduces the listed data.
-/

namespace OMA.S_oeis_a333406

/-- The leftmost decimal digit of `m`. -/
def lead (m : ℕ) : ℕ := (Nat.digits 10 m).getLastD 0

/-- The next term after the prefix `L = [a(1), ..., a(k)]`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧
    ((∃ k, k < L.length ∧ k + L.getD k 0 = L.length) → ¬ (lead m).Prime)}

/-- `terms k = [a(1), ..., a(k)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [next (terms k)]

/-- A333406(n) (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a333406
