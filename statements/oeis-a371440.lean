import Mathlib

/-!
# OEIS A371440: iteration steps of A267371 whose iterate ends in 1

Source: https://oeis.org/A371440
Credit: Sudharsan Rajendiran

A267371 is the limit of the process that starts with the string 01 and repeatedly appends to the
current string its shortest prefix that occurs only once in it. A371440 lists the iteration steps
whose iterate ends in 1. The entry conjectures: if iterate m is terminated by the appended prefix s
ending in 1, then the subsequent iterate is terminated by the prefix s0.

Conventions: strings are lists of naturals over the alphabet {0, 1}; `iter 0 = [0, 1]` and
`iter (m + 1) = iter m ++ pre m`, where `pre m` is the shortest prefix of `iter m` that occurs only
once in `iter m` (no occurrence as a contiguous block starting at a position `i ≥ 1`), matching the
entry's program. The conjecture is stated for every appended prefix: if `pre m` ends in 1 then
`pre (m + 1) = pre m ++ [0]`.
-/

namespace OMA.S_oeis_a371440

/-- The prefix of `w` of length `k` occurs in `w` only at position 0. -/
def UniquePrefix (w : List ℕ) (k : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i + k ≤ w.length → (w.drop i).take k ≠ w.take k

/-- The length of the shortest prefix of `w` occurring only once in `w`. -/
noncomputable def shortest (w : List ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ k ≤ w.length ∧ UniquePrefix w k}

/-- The iterates of the A267371 process, starting from 01. -/
noncomputable def iter : ℕ → List ℕ
  | 0 => [0, 1]
  | m + 1 => iter m ++ (iter m).take (shortest (iter m))

/-- The prefix appended to `iter m` to obtain `iter (m + 1)`. -/
noncomputable def pre (m : ℕ) : List ℕ := (iter m).take (shortest (iter m))

theorem main : ∀ m : ℕ, (pre m).getLast? = some 1 → pre (m + 1) = pre m ++ [0] := by
  sorry

end OMA.S_oeis_a371440
