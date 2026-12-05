import Mathlib

/-!
# The universal class and the von Neumann universe

Source: https://mathoverflow.net/questions/466606
Credit: @futurum-dev

In Morse–Kelley set theory, let `U` be the class given by the predicate
“there exists a set containing `x`”. Is `U` equal to the von Neumann universe
`V`, the union of the stages of the cumulative hierarchy?

`main` states the affirmative class equality, using Mathlib's classes of sets
and its recursively defined von Neumann stages. The rank and set-induction
argument already works in the set part of Morse–Kelley theory.
-/

namespace OMA.S_mo_466606

universe u

theorem main :
    ({x : ZFSet.{u} | ∃ y : ZFSet.{u}, x ∈ y} : Class.{u}) =
    {x : ZFSet.{u} | ∃ o : Ordinal.{u}, x ∈ ZFSet.vonNeumann o} := by
  sorry

end OMA.S_mo_466606
