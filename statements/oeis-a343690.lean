import Mathlib

/-!
# A343690 vs A343772: sign of the discriminant with smaller absolute value

Source: https://oeis.org/A343690
Credit: @max-otc

Conjecture: let a(n) be the minimal positive discriminant of a number field of degree n (A343690),
and b(n) the minimal absolute value of a negative discriminant of a degree n field (A343772).
Then a(n) < b(n) for n ≡ 0, 1 (mod 4), and a(n) > b(n) for n ≡ 2, 3 (mod 4).
Conventions: fields are taken up to isomorphism in Type, and n ranges over n ≥ 2 (the offset of A343772).
Minima are taken with sInf on ℕ; both sets are nonempty for n ≥ 2.
-/

namespace OMA.S_oeis_a343690

/-- The set of discriminants of number fields of degree n. -/
def discrSet (n : ℕ) : Set ℤ :=
  {d | ∃ (K : Type) (_ : Field K) (_ : NumberField K),
    Module.finrank ℚ K = n ∧ NumberField.discr K = d}

/-- A343690: minimal positive discriminant of a number field of degree n. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ (d : ℤ) ∈ discrSet n}

/-- A343772: minimal absolute value of a negative discriminant of a number field of degree n. -/
noncomputable def b (n : ℕ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ -(d : ℤ) ∈ discrSet n}

theorem main : ∀ n : ℕ, 2 ≤ n →
    ((n % 4 = 0 ∨ n % 4 = 1) → a n < b n) ∧
    ((n % 4 = 2 ∨ n % 4 = 3) → b n < a n) := by
  sorry

end OMA.S_oeis_a343690
