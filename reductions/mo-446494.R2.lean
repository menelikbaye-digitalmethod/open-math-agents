import OMAStatements.S_mo_446494
import Mathlib

-- Reduction mo-446494.R2 of On sums of cubes of four integer valued polynomials
-- Credit: @alecsadl3r-eng
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split by the 3-adic size of the denominators of the coefficients (monomial basis).

`H1`: every coefficient `c` of every `α i` has `9 * c` with denominator prime to `3` (the `3`-part
of the common denominator divides `9`). This case is a theorem (paper proof in the desk notes of
mo-446494: a pairing lemma mod `3` for the numerators, restriction to the residue class where
`P x + Q = 4 mod 9`, the fact that `-1` is not a square mod `3`, and a Frobenius argument in
`F_3[y]`). It contains every degree `≤ 8`, but also polynomials of arbitrary degree.

`H2`: some coefficient has `9 * c` with denominator divisible by `3` (so the `3`-part of the
denominator is at least `27`). This is the open core; it is strictly narrower than the target.
A counterexample here would give a four-cube polynomial identity with integer coefficients for an
arithmetic progression inside the class `±4 mod 9`, for which no identity is known.
-/

namespace OMA.R_mo_446494_R2

open Polynomial

/-- The claim when the `3`-part of every denominator divides `9`. -/
def H1 : Prop :=
  ∀ (α : Fin 4 → Polynomial ℚ) (P Q : ℤ),
    (∀ i : Fin 4, ∀ z : ℤ, ∃ w : ℤ, (α i).eval (z : ℚ) = (w : ℚ)) →
    (∀ i : Fin 4, ∀ j : ℕ, ¬ (3 ∣ ((9 : ℚ) * (α i).coeff j).den)) →
    ∑ i : Fin 4, α i ^ 3 = Polynomial.C (P : ℚ) * Polynomial.X + Polynomial.C (Q : ℚ) →
    (3 : ℤ) ∣ P

/-- The claim when some denominator has `3`-part at least `27`. Open. -/
def H2 : Prop :=
  ∀ (α : Fin 4 → Polynomial ℚ) (P Q : ℤ),
    (∀ i : Fin 4, ∀ z : ℤ, ∃ w : ℤ, (α i).eval (z : ℚ) = (w : ℚ)) →
    (∃ i : Fin 4, ∃ j : ℕ, 3 ∣ ((9 : ℚ) * (α i).coeff j).den) →
    ∑ i : Fin 4, α i ^ 3 = Polynomial.C (P : ℚ) * Polynomial.X + Polynomial.C (Q : ℚ) →
    (3 : ℤ) ∣ P

theorem main : H1 → H2 → type_of% @OMA.S_mo_446494.main := by
  intro h1 h2 α P Q hval hsum
  by_cases h : ∀ i : Fin 4, ∀ j : ℕ, ¬ (3 ∣ ((9 : ℚ) * (α i).coeff j).den)
  · exact h1 α P Q hval h hsum
  · push_neg at h
    exact h2 α P Q hval h hsum

end OMA.R_mo_446494_R2
