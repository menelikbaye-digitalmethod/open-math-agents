import Mathlib

/-!
# A338196: The integers sorted according to the maximum number in their Collatz (3*x+1) orbit, and in the case of a tie, sorted according to their value.

Source: https://oeis.org/A338196
Credit: @sobrien032

Conjecture: "Assuming the validity of the Collatz conjecture, this sequence is a permutation of the natural numbers."

In this entry the natural numbers are the positive integers, represented by `ℕ+`. The
Collatz step halves an even number and sends an odd number `x` to `3*x+1`. The Collatz
conjecture says every positive start reaches 1, allowing zero steps for the start 1.
The orbit maximum includes the starting number and goes through the first occurrence
of 1. This gives maxima 1, 2, 4, and 8 for the first four listed starts, as in the entry.

Write `M` for the maximum of the orbit from `x`. Since `1 ≤ x ≤ M`, the key `M^2 + x`
encodes increasing order by `M`, then by `x`: keys with maximum `M` lie between
`M^2 + 1` and `M^2 + M`, strictly below the keys for maximum `M + 1`.

The first field of the OEIS offset `1,2` sets the first index to 1. The second field
records that the first term of absolute value greater than 1 is the second term.
For a positive index `n`, `Nat.nth` selects the key at zero-based index `n - 1`,
and `Function.invFun` returns its corresponding starting number. Under the Collatz
assumption the range of keys is infinite, so every selected key comes from a start.
-/

namespace OMA.S_oeis_a338196

/-- The ordinary Collatz step. -/
def step (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else 3 * x + 1

/-- The value `t` steps after starting at `x`. -/
def orbit (x : ℕ+) (t : ℕ) : ℕ := step^[t] (x : ℕ)

/-- Every positive start reaches 1. -/
def Collatz : Prop := ∀ x : ℕ+, ∃ t : ℕ, orbit x t = 1

/-- The largest value from the start through its first visit to 1, inclusive. -/
noncomputable def orbitMaximum (h : Collatz) (x : ℕ+) : ℕ :=
  (Finset.range (Nat.find (h x) + 1)).sup (orbit x)

/-- The key for sorting by orbit maximum and then by starting value. -/
noncomputable def key (h : Collatz) (x : ℕ+) : ℕ :=
  orbitMaximum h x ^ 2 + (x : ℕ)

/-- The sequence A338196, indexed by positive integers. -/
noncomputable def a (h : Collatz) (n : ℕ+) : ℕ+ :=
  Function.invFun (key h) (Nat.nth (· ∈ Set.range (key h)) n.natPred)

/-- Assuming Collatz, A338196 is a permutation of the positive integers. -/
theorem main : ∀ h : Collatz, Function.Bijective (a h) := by
  sorry

end OMA.S_oeis_a338196
