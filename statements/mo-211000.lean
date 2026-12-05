import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finite.Defs

/-!
# Is there a perfect integral fusion category with PFdim = 2 mod 4?

Source: https://mathoverflow.net/questions/211000 (asked in July 2015).
Credit: @yhay81

A finite group `G` is perfect if `G = [G, G]`. The question body states and proves the

Proposition: A finite group `G` is perfect iff every `1`-dimensional complex representation of
`G` is trivial,

and uses it to motivate the definition of a perfect fusion category.

Stated here: that Proposition. A `1`-dimensional complex representation of `G` is a group
homomorphism `G →* ℂˣ`, and it is trivial when it is the constant map `1`.

Not stated here: the question itself (whether there is a perfect integral fusion category with
Frobenius-Perron dimension `≡ 2 mod 4`).
-/

namespace OMA.S_mo_211000

/-- A finite group is perfect iff all of its `1`-dimensional complex representations are
trivial. -/
theorem main :
    ∀ (G : Type) [Group G] [Finite G], commutator G = ⊤ ↔ ∀ χ : G →* ℂˣ, χ = 1 := by
  sorry

end OMA.S_mo_211000
