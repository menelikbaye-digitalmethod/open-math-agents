import Mathlib

/-!
# Infinite simple p-groups with only trivial irreps in characteristic p

Source: https://mathoverflow.net/questions/198941
Credit: @huddster2000

The question asks: is there a prime `p` and an infinite simple `p`-group `G` such that for any
field `K` of characteristic `p` the only irreducible `KG`-module, whether finite or infinite
dimensional, is trivial? There are no answers; this statement records the affirmative claim.

Conventions:
* A `p`-group is a group in which every element has order a power of `p` (`IsPGroup p G`).
* Simple group: `IsSimpleGroup G`. Infinite: `Infinite G`.
* `KG` is the group algebra `MonoidAlgebra K G`; an irreducible `KG`-module is a simple module
  `IsSimpleModule (MonoidAlgebra K G) M` (any dimension).
* A simple module is the trivial module exactly when every group element acts as the identity
  (a simple module with trivial `G`-action is one-dimensional with trivial action), which is how
  triviality is stated below.
-/

namespace OMA.S_mo_198941

theorem main :
    ∃ (p : ℕ) (_ : p.Prime) (G : Type) (_ : Group G),
      IsPGroup p G ∧ IsSimpleGroup G ∧ Infinite G ∧
      ∀ (K : Type) [Field K] [CharP K p] (M : Type) [AddCommGroup M]
        [Module (MonoidAlgebra K G) M], IsSimpleModule (MonoidAlgebra K G) M →
        ∀ (g : G) (m : M), (MonoidAlgebra.of K G g) • m = m := by
  sorry

end OMA.S_mo_198941
