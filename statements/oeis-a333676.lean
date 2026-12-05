import Mathlib

/-!
# OEIS A333676: every prime has a multiple that is an Ulam number

Source: https://oeis.org/A333676
Credit: Sudharsan Rajendiran

A333676(n) is the least positive integer `k` such that `k * prime(n)` is an Ulam number (A002858)
(offset 1). The entry states the conjecture that for any prime number `p` there exists a positive
integer `k` such that `k * p` is an Ulam number, i.e. that A333676 is defined for every `n`. We
state exactly this.

Conventions: the Ulam numbers (A002858) are `1, 2`, and then each further term is the least integer
larger than the previous term that can be written in exactly one way as a sum of two distinct
earlier terms. `terms n` is the list of the first `n + 2` Ulam numbers, newest first (so its head is
the largest one). The number of ways to write `m` as a sum of two distinct terms of a list `L` is the
number of pairs `(x, y)` of elements of `L` with `x < y` and `x + y = m`. An Ulam number is an
element of some `terms n`.
-/

namespace OMA.S_oeis_a333676

/-- The number of ways to write `m` as `x + y` with `x < y` both in `L`. -/
def reps (L : List ℕ) (m : ℕ) : ℕ :=
  ((L.toFinset ×ˢ L.toFinset).filter fun q => q.1 < q.2 ∧ q.1 + q.2 = m).card

/-- The next Ulam number after the list `L` (newest first): the least `m` larger than the head of
`L` with exactly one representation as a sum of two distinct elements of `L`. -/
noncomputable def next (L : List ℕ) : ℕ := sInf {m : ℕ | L.headD 0 < m ∧ reps L m = 1}

/-- The first `n + 2` Ulam numbers, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | n + 1 => next (terms n) :: terms n

/-- `u` is an Ulam number (A002858). -/
def IsUlam (u : ℕ) : Prop := ∃ n : ℕ, u ∈ terms n

/-- Conjecture: every prime has a positive multiple that is an Ulam number. -/
theorem main : ∀ p : ℕ, p.Prime → ∃ k : ℕ, 0 < k ∧ IsUlam (k * p) := by
  sorry

end OMA.S_oeis_a333676
