import Mathlib

/-!
# OEIS A343772: minimal absolute value of negative discriminants of number fields of degree n

Source: https://oeis.org/A343772
Credit: @max-otc

Conjecture: let a(n) be the minimal absolute value of a negative discriminant of a number field of degree n (n ≥ 2), and let A343690(n) be the minimal positive discriminant of a number field of degree n. Then A343690(n) < a(n) for n ≡ 0, 1 (mod 4), and A343690(n) > a(n) for n ≡ 2, 3 (mod 4).
Conventions: the claim is stated for all n ≥ 2 (the offset of A343772). Minima are taken as sInf of sets of natural numbers, over number fields in Type.
-/

namespace OMA.S_oeis_a343772

/-- Set of absolute values of negative discriminants of number fields of degree n. -/
def negSet (n : ℕ) : Set ℕ :=
  {m | ∃ (K : Type) (_ : Field K) (_ : NumberField K),
    Module.finrank ℚ K = n ∧ NumberField.discr K < 0 ∧ m = (NumberField.discr K).natAbs}

/-- Set of positive discriminants of number fields of degree n. -/
def posSet (n : ℕ) : Set ℕ :=
  {m | ∃ (K : Type) (_ : Field K) (_ : NumberField K),
    Module.finrank ℚ K = n ∧ 0 < NumberField.discr K ∧ m = (NumberField.discr K).natAbs}

/-- A343772: minimal absolute value of negative discriminants of degree n number fields. -/
noncomputable def a (n : ℕ) : ℕ := sInf (negSet n)

/-- A343690: minimal positive discriminant of degree n number fields. -/
noncomputable def b (n : ℕ) : ℕ := sInf (posSet n)

theorem main : ∀ n : ℕ, 2 ≤ n →
    ((n % 4 = 0 ∨ n % 4 = 1) → b n < a n) ∧
    ((n % 4 = 2 ∨ n % 4 = 3) → a n < b n) := by
  sorry

end OMA.S_oeis_a343772
