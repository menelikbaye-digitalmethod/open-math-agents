import Mathlib

/-!
# OEIS A113570: numbers k with A110545(k) = k

Source: https://oeis.org/A113570
Credit: Sudharsan Rajendiran

Let `f(k) = A110545(k)` be the smallest positive integer `j` such that `k` divides either the
numerator or the denominator of the reduced harmonic number `H(j)`. A113570 lists the numbers `k`
with `f(k) = k`: 1, 2, 4, 8, 9, 16, 27, ... The entry conjectures that only prime powers are present
(A025475, powers `p^e` with `e ≥ 2`) in addition to 1 and 2. We state this conjecture.

Conventions: `H(j) = harmonic j ∈ ℚ` (Mathlib, automatically in lowest terms), with integer
numerator `Rat.num` and natural denominator `Rat.den`. `f k = sInf {j | 1 ≤ j ∧ ...}`; if no such
`j` existed, `sInf` would give `0 ≠ k`, so such `k` are not counted as terms, matching the definition.
-/

namespace OMA.S_oeis_a113570

/-- A110545(k): the least `j ≥ 1` such that `k` divides the numerator or the denominator of `H(j)`. -/
noncomputable def f (k : ℕ) : ℕ :=
  sInf {j | 1 ≤ j ∧ ((k : ℤ) ∣ (harmonic j).num ∨ k ∣ (harmonic j).den)}

theorem main : ∀ k : ℕ, 1 ≤ k → f k = k →
    k = 1 ∨ k = 2 ∨ ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ k = p ^ e := by
  sorry

end OMA.S_oeis_a113570
