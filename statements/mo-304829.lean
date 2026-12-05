import Mathlib

/-!
# Small modules over finite group with large cohomology

Source: https://mathoverflow.net/questions/304829
Credit: @lucataco

The asker notes that, through the Lyndon resolution, every finite group `G` has a `G`-module
`M` whose second cohomology `H^2(G, M)` has exponent `|G|`, and that a one-relator finite group
is cyclic. The displayed question is:

  Is it true that if there's ideal `R` with `H^2(G, ℤ[G]/R)` of exponent `|G|`, then `G` cyclic?

In a comment the asker confirms that `R` is meant as a one-sided ideal, i.e. the question is
about cyclic `G`-modules `ℤ[G]/R` (they wanted to avoid two different uses of the word cyclic).

Status on the page: no answer. In a comment, Ehud Meir proposes a counterexample with
`G = S_3` and the cyclic module `ℤ/6` on which the transposition acts by `-1`; the asker
thanks him for the counterexample.

What `main` states: for every finite group `G` (a `Type` with `Group` and `Fintype`) and every
left ideal `R` of the integral group ring `ℤ[G]` (Mathlib's `Ideal (MonoidAlgebra ℤ G)`, which
for a noncommutative ring is a left ideal, i.e. a submodule of `ℤ[G]` as a left module over
itself), if the second group cohomology of the `G`-module `ℤ[G]/R` (Mathlib's
`groupCohomology`, applied to the representation `Rep.ofModuleMonoidAlgebra` attached to the
left `ℤ[G]`-module `ℤ[G]/R`) has exponent (`AddMonoid.exponent`) equal to `|G|`
(`Fintype.card G`), then `G` is cyclic. This is the affirmative reading of the question as
asked. The follow-up questions in the post (what can be said when a 2-generated module has
`H^2` of exponent `|G|`, and the suggested filtrations `LC_{n,k}`) are open-ended and are not
stated here.
-/

namespace OMA.S_mo_304829

theorem main : ∀ (G : Type) [Group G] [Fintype G] (R : Ideal (MonoidAlgebra ℤ G)),
    AddMonoid.exponent (groupCohomology (Rep.ofModuleMonoidAlgebra.obj
      (ModuleCat.of (MonoidAlgebra ℤ G) (MonoidAlgebra ℤ G ⧸ R))) 2) = Fintype.card G →
    IsCyclic G := by
  sorry

end OMA.S_mo_304829
