import Mathlib

/-!
# Residually finite Dedekind domain with a transcendental element

Source: https://mathoverflow.net/questions/491604 (asked by Lucas Reis)

Let `D` be a Dedekind domain of characteristic zero which is residually finite, i.e. `D / I` is
finite for every nonzero ideal `I` of `D`. If in addition there is `x ∈ D` transcendental over
(the copy of) `ℚ ⊂ Frac(D)`, what can we say about `D`? Is there any such Dedekind domain?

Formalization notes:
* `main` formalizes the existence question: there is a Dedekind domain `D` of characteristic zero
  all of whose quotients by nonzero ideals are finite, together with an element `x ∈ D` that is
  transcendental.
* For a domain of characteristic zero, `x` is transcendental over `ℚ ⊂ Frac(D)` if and only if it
  is not a root of any nonzero polynomial with integer coefficients (clear denominators), so we
  state transcendence over `ℤ`.
-/

namespace OMA.S_mo_491604

/-- There is a residually finite Dedekind domain of characteristic zero containing a
transcendental element. -/
theorem main : ∃ (D : Type) (_ : CommRing D) (_ : IsDedekindDomain D) (_ : CharZero D),
    (∀ I : Ideal D, I ≠ ⊥ → Finite (D ⧸ I)) ∧ ∃ x : D, Transcendental ℤ x := by
  sorry

end OMA.S_mo_491604
