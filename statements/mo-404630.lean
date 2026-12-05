import Mathlib

/-! Source: https://mathoverflow.net/questions/404630 -/

namespace OMA.S_mo_404630

open CategoryTheory

abbrev Families := ℕ → ModuleCat.{0} ℚ

/--
For each coordinate, the family supported just there has a morphism space from `m`
identified with the corresponding endomorphism space of `m`. Taking the coproduct of
those coordinate families gives `m`. The coproduct comparison is therefore the
inclusion of the finitely supported endomorphisms into all families of endomorphisms.
-/
def coproductComparison (m : Families) :
    (Π₀ i : ℕ, m i ⟶ m i) → (∀ i : ℕ, m i ⟶ m i) :=
  fun f i => f i

/-- The compactly generated category of countable families of rational vector spaces has no projective generator for its scalar action. -/
theorem main : ¬ ∃ m : Families, (coyoneda.obj (Opposite.op m)).Faithful ∧
  Function.Surjective (coproductComparison m) := by sorry

end OMA.S_mo_404630
