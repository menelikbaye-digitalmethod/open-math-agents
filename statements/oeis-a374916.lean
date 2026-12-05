import Mathlib

/-!
# OEIS A374916: consecutive triples pairwise coprime with primorial squarefree kernel

Source: https://oeis.org/A374916
Credit: Sudharsan Rajendiran

A374916 is the lexicographically earliest sequence of distinct positive integers in which any three
consecutive terms are pairwise coprime whereas the squarefree kernel of their product is a primorial
number (A002110). It begins 1, 2, 3, 5, 4, 9, 25, 8, 21, 55, ... The entry shows that all terms
other than 1 are divisible by exactly one of 2, 3, 5, and conjectures that the sequence is a
permutation of such numbers, namely those congruent to `±{2, 3, 4, 5, 8, 9, 14} (mod 30)`.
Since a(1) = 1 is a term, we state the conjecture as: `n ↦ a(n)` (`n ≥ 1`) is a bijection onto `{1}`
together with the positive integers whose residue mod 30 lies in `{2, 3, 4, 5, 8, 9, 14, 16, 21, 22, 25, 26, 27, 28}`.

Conventions: the sequence is built greedily (each step there are always admissible values, e.g.
suitable products of primes, so the greedy sequence is the lexicographically earliest one).
`terms n` is the list `[a(n+2), ..., a(1)]` (newest first), starting from `[2, 1]`
(a(1) = 1, a(2) = 2, the least choices, as the triple condition only starts at the third term);
each new term is the least positive unused `k` coprime to the two previous terms `i, j` with
`rad(i j k)` a primorial, where `rad m = ∏_{p ∣ m} p` and a primorial is `primorial t` for some `t`.
-/

namespace OMA.S_oeis_a374916

/-- The squarefree kernel `rad m`, the product of the distinct primes dividing `m`. -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- `m` is a primorial number (a term of A002110). -/
def IsPrimorial (m : ℕ) : Prop := ∃ t : ℕ, m = primorial t

/-- The next term after the list `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ Nat.Coprime k (l.getD 0 0) ∧ Nat.Coprime k (l.getD 1 0) ∧
    IsPrimorial (rad (l.getD 1 0 * l.getD 0 0 * k))}

/-- `terms n = [a(n+2), ..., a(2), a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | n + 1 => next (terms n) :: terms n

/-- A374916(n) for `n ≥ 1` (the value at `0` is a placeholder). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- The residues mod 30 of the numbers divisible by exactly one of 2, 3, 5. -/
def residues : Finset ℕ := {2, 3, 4, 5, 8, 9, 14, 16, 21, 22, 25, 26, 27, 28}

theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | m = 1 ∨ (0 < m ∧ m % 30 ∈ residues)} := by
  sorry

end OMA.S_oeis_a374916
