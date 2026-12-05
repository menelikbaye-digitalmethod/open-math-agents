import Mathlib

/-!
# Existence of an R-basis with at least one unit in it?

Source: https://mathoverflow.net/questions/114619 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: let `F` be a domain and let `R <= F` be a subring such that `F` is a free `R`-module
of finite rank `n`. Is there an `R`-basis `{e_1, ..., e_n}` of `F` such that at least one of the
basis elements is a unit in `F`? (Example: `R = Z`, `F = Z[i]` with the basis `1, i`.)

`main` states the affirmative answer; a disproof would answer no.

Formalization notes.
* `F` is a commutative domain and `R` a subring; `F` is free and finitely generated as an
  `R`-module, which is the same as free of finite rank.
* A basis is indexed by some finite type; one of its members is required to be a unit of `F`.
-/

namespace OMA.S_mo_114619

/-- A domain that is free of finite rank over a subring has a basis containing a unit. -/
theorem main : ∀ (F : Type) [CommRing F] [IsDomain F] (R : Subring F) [Module.Free R F]
    [Module.Finite R F],
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι R F), ∃ i : ι, IsUnit (b i) := by
  sorry

end OMA.S_mo_114619
