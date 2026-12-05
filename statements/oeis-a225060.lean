import Mathlib

/-!
# OEIS A225060: negated negative discriminants that are class number records

Source: https://oeis.org/A225060
Credit: Sudharsan Rajendiran

A225060 lists the numbers `n` such that `D = -n` is a negative discriminant with `h(D) > h(D')`
for all discriminants `D < D' < 0`, i.e. the records of the class number over negative
discriminants ordered by absolute value. Ralf Stephan conjectured (May 23 2026): except for
`a(1) = 3`, the terms are congruent to 7 mod 8.

Conventions (matching the entry's PARI program, which uses qfbclassno): the negative
discriminants are `D = -n` with `n ≥ 3` and `n ≡ 0` or `3 (mod 4)`; `h(D)` is the number of
reduced primitive positive definite binary quadratic forms `a x^2 + b x y + c y^2` with
`b^2 - 4 a c = D`, i.e. integer triples with `|b| ≤ a ≤ c`, `b ≥ 0` whenever `|b| = a` or `a = c`,
and `gcd(a, b, c) = 1`. All such forms have `1 ≤ a, c ≤ n` and `|b| ≤ n`. This reproduces the
listed terms (checked numerically).
-/

namespace OMA.S_oeis_a225060

/-- The class number `h(-n)`: the number of reduced primitive positive definite forms of
discriminant `-n`. -/
noncomputable def h (n : ℕ) : ℕ :=
  ((Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (1 : ℤ) n).filter
    (fun t : ℤ × ℤ × ℤ =>
      t.2.1 ^ 2 - 4 * t.1 * t.2.2 = -(n : ℤ) ∧ |t.2.1| ≤ t.1 ∧ t.1 ≤ t.2.2 ∧
        ((|t.2.1| = t.1 ∨ t.1 = t.2.2) → 0 ≤ t.2.1) ∧
        Int.gcd (Int.gcd t.1 t.2.1) t.2.2 = 1)).card

/-- `-n` is a negative discriminant. -/
def IsDisc (n : ℕ) : Prop := 3 ≤ n ∧ (n % 4 = 0 ∨ n % 4 = 3)

/-- `n` is a term of A225060: `h(-n)` exceeds `h(-m)` for every discriminant `-m` with `m < n`. -/
def IsTerm (n : ℕ) : Prop := IsDisc n ∧ ∀ m : ℕ, IsDisc m → m < n → h m < h n

theorem main : ∀ n : ℕ, IsTerm n → n ≠ 3 → n % 8 = 7 := by
  sorry

end OMA.S_oeis_a225060
