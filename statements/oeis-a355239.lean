import Mathlib

/-!
# OEIS A355239: Starting values k > 4 of a Collatz iteration reaching k-1 or k+1

Source: https://oeis.org/A355239
Credit: Sudharsan Rajendiran

A355239 lists the starting values `k > 4` of a Collatz (3x+1) iteration reaching either `k-1` or
`k+1`. The 74 listed terms end with 9233; there are no further terms up to `2*10^9` (later checked
to 31100000000). The entry (Hugo Pfoertner) conjectures that this is the full list of starting values
of Collatz trajectories reaching `k-1` or `k+1`, and that the number of steps until this happens is
one of the 8 terms `3, 8, 13, 44, 75, 88, 101, 119` of A355240. We state both as a conjunction.

Conventions: the Collatz map is `f x = 3x + 1` for odd `x` and `x / 2` for even `x`, as in the
entry's Python program, which iterates from `k` until it reaches `1`, `k - 1` or `k + 1`, and accepts
`k` if it stops at `k - 1` or `k + 1`. Accordingly `Good k t` says that the `t`-th iterate is
`k - 1` or `k + 1`, while no earlier iterate is `1`, `k - 1` or `k + 1`; `t` is then the number of
steps.
-/

namespace OMA.S_oeis_a355239

/-- The Collatz map. -/
def f (x : ℕ) : ℕ := if x % 2 = 1 then 3 * x + 1 else x / 2

/-- The `t`-th iterate from `k` is `k - 1` or `k + 1`. -/
def Hit (k t : ℕ) : Prop := f^[t] k = k - 1 ∨ f^[t] k = k + 1

/-- The iteration from `k` first reaches `k - 1` or `k + 1` at step `t`, without reaching `1`
before. -/
def Good (k t : ℕ) : Prop := Hit k t ∧ ∀ s : ℕ, s < t → f^[s] k ≠ 1 ∧ ¬ Hit k s

/-- The 74 known terms of A355239. -/
def known : Set ℕ :=
  {5, 6, 7, 9, 11, 14, 15, 17, 18, 19, 25, 33, 39, 41, 47, 51, 54, 57, 59, 62, 71, 81, 89, 91, 107,
    108, 121, 159, 161, 166, 183, 243, 250, 252, 284, 333, 376, 378, 411, 432, 487, 501, 639, 649,
    651, 667, 865, 889, 959, 975, 977, 1153, 1185, 1299, 1335, 1368, 1439, 1731, 1779, 1823, 2159,
    2307, 2430, 2735, 3239, 3643, 4103, 4617, 4857, 4859, 6155, 7287, 7289, 9233}

theorem main : {k : ℕ | 4 < k ∧ ∃ t, Good k t} = known ∧
    ∀ k t : ℕ, 4 < k → Good k t → t ∈ ({3, 8, 13, 44, 75, 88, 101, 119} : Set ℕ) := by
  sorry

end OMA.S_oeis_a355239
