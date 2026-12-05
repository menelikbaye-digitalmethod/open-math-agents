import Mathlib

/-!
# Homological criterion for finite generation

Source: https://mathoverflow.net/questions/474516
Credit: ＠StanislavHronek94
Problem by Diana (MathOverflow; CC BY-SA 4.0).

The question: *Let G be a (discrete) group. Assume that for all finitely generated ℤ[G]-modules
M, the homology group H₁(G; M) is finitely generated. Does it follow that G is finitely
generated?* This file states the affirmative answer. (The source's further request for *any
variant* is open-ended and not stated.)

Conventions: `G : Type` with `[Group G]`. A ℤ[G]-module is given as an abelian group `V : Type`
with a representation `ρ : Representation ℤ G V`; it is finitely generated as a ℤ[G]-module when
`ρ.asModule` is `Module.Finite` over `MonoidAlgebra ℤ G`. Restricting `V` to `Type` loses
nothing: a finitely generated ℤ[G]-module is a quotient of a finite power of ℤ[G], so it has a
copy in the universe of `G`. `H₁(G; M)` is Mathlib's `groupHomology (Rep.of ρ) 1`, and
*finitely generated* for it means finitely generated as an abelian group (`Module.Finite ℤ`).
`G` finitely generated is `Group.FG G`.
-/

namespace OMA.S_mo_474516

theorem main : ∀ (G : Type) [Group G],
    (∀ (V : Type) [AddCommGroup V] (ρ : Representation ℤ G V),
      Module.Finite (MonoidAlgebra ℤ G) ρ.asModule →
      Module.Finite ℤ (groupHomology (Rep.of ρ) 1)) →
    Group.FG G := by
  sorry

end OMA.S_mo_474516
