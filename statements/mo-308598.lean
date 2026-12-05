import Mathlib

/-!
# Group rings such that every (countably generated) module has a maximal submodule

Source: https://mathoverflow.net/questions/308598
Credit: @yhay81

The question opens with the fact that every non-zero finitely generated module over a ring has
a maximal proper submodule, by a simple application of Zorn's lemma. It then asks for which
groups `G` every non-zero (or every non-zero countably generated) `ℂG`-module has a maximal
proper submodule.

Stated here: the opening fact, for an arbitrary ring `R` (not necessarily commutative) and a
non-zero finitely generated left `R`-module `M`. A maximal proper submodule is a coatom of the
lattice of submodules.

Not stated here: the two variants about modules over complex group algebras, the remarks on
finite and commutative groups, and the comments about `ℤG`-modules.
-/

namespace OMA.S_mo_308598

/-- Every non-zero finitely generated module over a ring has a maximal proper submodule. -/
theorem main :
    ∀ (R M : Type) [Ring R] [AddCommGroup M] [Module R M], Module.Finite R M → Nontrivial M →
      ∃ N : Submodule R M, IsCoatom N := by
  sorry

end OMA.S_mo_308598
