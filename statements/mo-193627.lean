import Mathlib

/-!
https://mathoverflow.net/questions/193627

Are there irreducible rational quintics whose five complex roots admit choices
of fifth roots with sum itself a fifth root of a number of degree at most five?
The polynomials are monic to distinguish a family from scalar multiples of
one polynomial. A multiset lists the chosen radicals. Their fifth powers
must be distinct roots, so they account for all five roots. A nonzero
polynomial of degree at most five annihilates the fifth power of their sum.
Noam Elkies gave an explicit example in the MathOverflow comments.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_193627

open Polynomial Set

def HasRadicals (P : ℚ[X]) : Prop := ∃ ys : Multiset ℂ,
  ys.card = 5 ∧ (ys.map (fun z => z^5)).Nodup ∧
  (∀ y ∈ ys, aeval (y^5) P = 0) ∧
  ∃ Q : ℚ[X], Q ≠ 0 ∧ Q.natDegree ≤ 5 ∧ aeval (ys.sum^5) Q = 0

theorem main : {P : ℚ[X] | P.Monic ∧ P.natDegree = 5 ∧ Irreducible P ∧ HasRadicals P}.Infinite := by
  sorry

end OMA.S_mo_193627
