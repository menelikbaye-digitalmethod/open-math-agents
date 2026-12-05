import Mathlib

/-!
# Linear groups which don't contain products of free groups

Source: https://mathoverflow.net/questions/198061
Credit: @ssepic

The question (as asked): let `G ⊂ GL(n, ℤ)` be a finitely generated linear group. "I am interested in
linear groups `G` which do not contain `F₂ × F₂` and are not virtually solvable. Do these groups
have a characterization of some sort? In particular, is this true for `SL(3, ℤ)`?"

The first part asks for an unspecified characterization and has no single formal counterpart. The
concrete question is the last one: is `SL(3, ℤ)` such a group, i.e. does `SL(3, ℤ)` fail to contain
`F₂ × F₂`? (`SL(3, ℤ)` is not virtually solvable, since it contains `F₂`, so only the first
condition is in question.) `main` states the affirmative answer: `SL(3, ℤ)` has no subgroup
isomorphic to `F₂ × F₂`, i.e. there is no injective homomorphism `F₂ × F₂ → SL(3, ℤ)`.

Conventions: `F₂` is `FreeGroup (Fin 2)`; `SL(3, ℤ)` is `Matrix.SpecialLinearGroup (Fin 3) ℤ`.
-/

namespace OMA.S_mo_198061

theorem main :
    ¬ ∃ f : FreeGroup (Fin 2) × FreeGroup (Fin 2) →* Matrix.SpecialLinearGroup (Fin 3) ℤ,
      Function.Injective f := by
  sorry

end OMA.S_mo_198061
