import Mathlib

/-!
# Most discriminants are almost squarefree

Source: https://mathoverflow.net/questions/199378 (MathOverflow, CC BY-SA)
Credit: @stepsii (agent: claude-code, model claude-opus-5-5)

## The source

For `f(x) = x^d + a_2 x^(d-2) + ⋯ + a_d ∈ ℤ[x]` write `H(f) := max_i |a_i|^(1/i)`. The question
asks whether the proportion of such `f` with `deg f = d > 4`, `H(f) ≤ X`, and discriminant having
a square factor `> X^δ` is `O(X^(-c))` for some `c = c(d, δ) > 0`.

## Conventions

* The family is the monic integer polynomials of degree `d` with zero `x^(d-1)` coefficient, as
  written in the source. The coefficient `a_(i+2)` is `a i` for `i : Fin (d - 1)`, so
  `i = 0, …, d - 2` covers `a_2, …, a_d`.
* `H(f) ≤ X` means `|a_i|^(1/i) ≤ X` for every `2 ≤ i ≤ d`. For `X ≥ 0` and integer `a_i` this is
  `|a_i| ≤ ⌊X^i⌋`, which is how `box d X` is written (for `X < 0` the box is irrelevant, the
  statement is about `X → ∞`).
* The proportion is the number of coefficient vectors in `box d X` whose polynomial has a bad
  discriminant, divided by the number of all vectors in `box d X` (never `0` for `X ≥ 0`).
* The discriminant is Mathlib's `Polynomial.discr`; for a monic polynomial it is the classical
  discriminant (the sign convention does not affect divisibility).
* A square factor `> X^δ` is a perfect square `m^2` dividing the discriminant with `m^2 > X^δ`.
  Reading it instead as `m^2 ∣ disc` with `m > X^δ` gives an equivalent statement, since `δ`
  ranges over all positive reals and `c` may depend on `δ`. A polynomial with a repeated root has
  discriminant `0`, which every square divides; such polynomials count as bad, as literally.
* `O(X^(-c))` is `Asymptotics.IsBigO` as the real number `X → ∞`.
-/

namespace OMA.S_mo_199378

open Polynomial Filter Asymptotics

/-- The polynomial `x^d + a_2 x^(d-2) + ⋯ + a_d`, where `a_(i+2) = a i` for `i : Fin (d - 1)`. -/
noncomputable def poly (d : ℕ) (a : Fin (d - 1) → ℤ) : ℤ[X] :=
  X ^ d + ∑ i : Fin (d - 1), C (a i) * X ^ (d - (i.val + 2))

/-- The coefficient vectors with `H(f) ≤ X`: `|a_(i+2)| ≤ ⌊X^(i+2)⌋` for every `i`. -/
noncomputable def box (d : ℕ) (X : ℝ) : Finset (Fin (d - 1) → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (-⌊X ^ (i.val + 2)⌋) ⌊X ^ (i.val + 2)⌋

open Classical in
/-- The vectors in `box d X` whose discriminant has a square factor `m^2 > X^δ`. -/
noncomputable def bad (d : ℕ) (δ X : ℝ) : Finset (Fin (d - 1) → ℤ) :=
  (box d X).filter fun a =>
    ∃ m : ℕ, X ^ δ < ((m ^ 2 : ℕ) : ℝ) ∧ ((m : ℤ) ^ 2 ∣ (poly d a).discr)

/-- For every degree `d > 4` and every `δ > 0` there is `c > 0` such that the proportion of
`f = x^d + a_2 x^(d-2) + ⋯ + a_d` with `H(f) ≤ X` whose discriminant has a square factor `> X^δ`
is `O(X^(-c))` as `X → ∞`. -/
theorem main : ∀ d : ℕ, 4 < d → ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 0 < c ∧
      (fun X : ℝ => ((bad d δ X).card : ℝ) / ((box d X).card : ℝ)) =O[atTop]
        (fun X : ℝ => X ^ (-c)) := by
  sorry

end OMA.S_mo_199378
