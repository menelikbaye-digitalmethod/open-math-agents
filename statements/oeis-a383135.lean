import Mathlib

/-!
# OEIS A383135: Number of iterations of x -> A380891(x) needed to reach 1

Source: https://oeis.org/A383135
Credit: Sudharsan Rajendiran

A380891 is the map `x ↦ floor(x^(1/3))` if `x` is even and `x ↦ floor(x^(4/3))` if `x` is odd.
A383135(n) is the number of iterations that `n` requires to reach 1 under this map, or `-1` if it
never does. The OEIS entry conjectures that the map eventually reaches 1 for all starting `x > 0`
(tested for `x ≤ 7892481`), i.e. that A383135 never takes the value `-1`.

Conventions: the map is stated with real powers and `Nat.floor`, exactly as in the OEIS name of
A380891; the conjecture is stated as: for every `x > 0` some iterate of the map equals `1`.
The map reproduces the listed data of A383135 (checked numerically).
-/

namespace OMA.S_oeis_a383135

/-- A380891: `floor(x^(1/3))` for even `x`, `floor(x^(4/3))` for odd `x`. -/
noncomputable def f (x : ℕ) : ℕ :=
  if x % 2 = 0 then ⌊(x : ℝ) ^ ((1 : ℝ) / 3)⌋₊ else ⌊(x : ℝ) ^ ((4 : ℝ) / 3)⌋₊

theorem main : ∀ x : ℕ, 0 < x → ∃ k : ℕ, f^[k] x = 1 := by
  sorry

end OMA.S_oeis_a383135
