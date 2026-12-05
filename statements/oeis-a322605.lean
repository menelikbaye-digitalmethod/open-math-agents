import Mathlib

/-!
# OEIS A322605: k such that k - u is an Ulam number for every Ulam number u in [k/2, k)

Source: https://oeis.org/A322605
Credit: Sudharsan Rajendiran

A322605 lists the numbers `k` such that all `k - u` are Ulam numbers (A002858), where `u` ranges
over the Ulam numbers in the range `k/2 ≤ u < k`. The data is
`2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 19, 24, 29, 34, 39, 44`, and the entry (Frank M Jackson)
conjectures that the sequence is finite and full, i.e. that these are all the terms. We state that
the set of such `k` equals this 18-element set.

Conventions: the Ulam numbers are `1, 2`, and then each next one is the least number larger than
the previous one that is the sum of two distinct earlier Ulam numbers in exactly one way;
`ulamL k` lists the first `k + 2` of them, newest first (the next one always exists, as the Ulam
sequence is infinite). Following the entry's Mathematica program, `k/2 ≤ u` means `k ≤ 2u`, and `k`
is required to have at least one Ulam number in the range (this excludes `k = 1`).
-/

namespace OMA.S_oeis_a322605

/-- The number of ways to write `p` as `x + y` with `x < y` both in `l`. -/
def reps (l : List ℕ) (p : ℕ) : ℕ :=
  ((l.toFinset ×ˢ l.toFinset).filter fun q => q.1 < q.2 ∧ q.1 + q.2 = p).card

/-- The next Ulam number after the earlier ones `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ := sInf {p : ℕ | l.headD 0 < p ∧ reps l p = 1}

/-- The first `k + 2` Ulam numbers, newest first. -/
noncomputable def ulamL : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (ulamL k) :: ulamL k

/-- `x` is an Ulam number (A002858). -/
def IsUlam (x : ℕ) : Prop := ∃ k : ℕ, x ∈ ulamL k

/-- The property defining A322605. -/
def P (k : ℕ) : Prop :=
  (∃ u : ℕ, IsUlam u ∧ k ≤ 2 * u ∧ u < k) ∧
    ∀ u : ℕ, IsUlam u → k ≤ 2 * u → u < k → IsUlam (k - u)

theorem main :
    {k : ℕ | P k} = ({2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 19, 24, 29, 34, 39, 44} : Set ℕ) := by
  sorry

end OMA.S_oeis_a322605
