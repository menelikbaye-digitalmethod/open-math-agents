import Mathlib

/-!
# Faithful linear representations of the Hurwitz braid group `H_4` of degree below 144

Source: https://mathoverflow.net/questions/376479

The question recalls that the Hurwitz braid group `H_4` (the Artin braid group `B_4` on the
standard generators `s_1, s_2, s_3` with the additional relation
`s_1 s_2 s_3 s_3 s_2 s_1 = 1`, i.e. the braid group of the sphere on four strands) is linear,
Bardakov giving a faithful representation of degree 144, and asks:
*Are there any (faithful) linear representations of `H_4` with smaller degree?*

Formalized claim (the affirmative answer): there is a natural number `n < 144` and an injective
group homomorphism from `H_4` to `GL_n(ℂ)`.

Which part is formalized: the question has a soft part (does a simple method exist to decide
whether a certain braid of Bigelow, whose word is not given in the question, is nontrivial in
`H_4`) and this final, precise yes/no question, which is also the question of the title
(linear representations of the Hurwitz braid group with small degree).  We state the latter.

Conventions.
* `H_4` is `PresentedGroup rels`, the quotient of the free group on `Fin 3` by the normal
  closure of four relators; the generator `s_{i+1}` is `FreeGroup.of i` for `i = 0, 1, 2`.
  The relators are `s_1 s_2 s_1 (s_2 s_1 s_2)⁻¹`, `s_2 s_3 s_2 (s_3 s_2 s_3)⁻¹`,
  `s_1 s_3 (s_3 s_1)⁻¹` (the Artin relations of `B_4`) and `s_1 s_2 s_3 s_3 s_2 s_1`.
* A linear representation of degree `n` is a group homomorphism to
  `Matrix.GeneralLinearGroup (Fin n) ℂ`; faithful means injective.  The field is taken to be
  `ℂ` (the usual meaning of linear in this context; a faithful representation over `ℂ` is in
  particular one over a field).  Smaller degree means `n < 144`, a strict inequality.
-/

namespace OMA.S_mo_376479

/-- The standard generator `s_{i+1}` (for `i = 0, 1, 2`) in the free group on three letters. -/
def s (i : Fin 3) : FreeGroup (Fin 3) := FreeGroup.of i

/-- The defining relators of the Hurwitz braid group `H_4`: the three Artin relations of the
braid group `B_4` and the sphere relation `s_1 s_2 s_3 s_3 s_2 s_1 = 1`. -/
def rels : Set (FreeGroup (Fin 3)) :=
  {s 0 * s 1 * s 0 * (s 1 * s 0 * s 1)⁻¹,
   s 1 * s 2 * s 1 * (s 2 * s 1 * s 2)⁻¹,
   s 0 * s 2 * (s 2 * s 0)⁻¹,
   s 0 * s 1 * s 2 * s 2 * s 1 * s 0}

/-- The Hurwitz braid group `H_4`, i.e. the braid group of the 2-sphere on four strands. -/
abbrev H4 : Type := PresentedGroup rels

theorem main : ∃ n : ℕ, n < 144 ∧
    ∃ f : H4 →* Matrix.GeneralLinearGroup (Fin n) ℂ, Function.Injective f := by sorry

end OMA.S_mo_376479
