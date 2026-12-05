import Mathlib

/-!
# OEIS A356428: distinct greatest prime factors along x -> x - gpf(x)

Source: https://oeis.org/A356428
Credit: Sudharsan Rajendiran

A356428 (offset 0): `a(0) = a(1) = 0`; for `n > 1`, `a(n)` is the number of distinct `gpf(x)`'s in
the iterations `x -> x - gpf(x)` starting at `n` and ending at 0, where `gpf = A006530` is the
greatest prime factor. The entry conjectures that the sequence is unbounded; we state this.

Conventions: `gpf x` is the maximum of `Nat.primeFactorsList x`. `gpfs f x` lists `gpf` of the
iterates `x, x - gpf x, ...` while they are `> 1`, with fuel `f`; fuel `n` suffices since each step
decreases `x` by at least 2. The iteration from `n ≥ 2` never reaches 1 (that would need
`gpf x = x - 1 ∣ x`), so it ends at 0 as in the definition.
-/

namespace OMA.S_oeis_a356428

/-- The greatest prime factor (A006530), with `gpf 0 = gpf 1 = 0`. -/
def gpf (x : ℕ) : ℕ := (Nat.primeFactorsList x).foldr max 0

/-- The greatest prime factors of the iterates of `x ↦ x - gpf x`, with fuel `f`. -/
def gpfs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, x => if x ≤ 1 then [] else gpf x :: gpfs f (x - gpf x)

/-- A356428(n). -/
def a (n : ℕ) : ℕ := (gpfs n n).toFinset.card

theorem main : ∀ B : ℕ, ∃ n : ℕ, B < a n := by
  sorry

end OMA.S_oeis_a356428
