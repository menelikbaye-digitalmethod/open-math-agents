import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic

/-!
# Periodicity of cohomology

Source: https://mathoverflow.net/questions/311053
Credit: @Andyi955

Let `G` be a finite group and `M` a `ℤ[G]`-module. Suppose there is a short exact sequence
`0 → M' → F → M → 0` of `ℤ[G]`-modules, where `F` is a free `ℤ[G]`-module and
`M' = Hom_ℤ(M, ℤ)` is the `ℤ`-dual of `M` equipped with the contragredient `G`-action
`(g • φ)(m) = φ(g⁻¹ • m)` (which by dimension shifting gives `Ĥ^i(G, M) ≅ Ĥ^(i+1)(G, M')`
for all `i : ℤ`). Does it follow that `Ĥ^(i+2)(G, M) ≅ Ĥ^i(G, M)` for all `i : ℤ`, where `Ĥ`
denotes Tate cohomology?

Conventions:
* A `ℤ[G]`-module is given by an abelian group `M` equipped with a representation
  `ρ : Representation ℤ G M`, bundled in `Rep ℤ G` as `Rep.of ρ`.
* Free `ℤ[G]`-modules are modeled as `Rep.free ℤ G α` (the free `ℤ[G]`-module on a basis `α`).
* The dual `ℤ[G]`-module `M'` is `Rep.of ρ.dual`.
* Short exact sequences are modeled via `CategoryTheory.ShortComplex.ShortExact` in `Rep ℤ G`.
* Tate cohomology is Mathlib's `tateCohomology`, and isomorphism of Tate cohomology groups is
  isomorphism in `ModuleCat ℤ` (equivalently, isomorphism of abelian groups).
-/

namespace OMA.S_mo_311053

open CategoryTheory

/-- If `G` is a finite group and `0 → M' → F → M → 0` is a short exact sequence of `ℤ[G]`-modules
with `F` a free `ℤ[G]`-module and `M' = Hom_ℤ(M, ℤ)` the contragredient dual of `M`, does Tate
cohomology satisfy `Ĥ^(i+2)(G, M) ≅ Ĥ^i(G, M)` for all `i : ℤ`? -/
theorem main :
    ∀ (G : Type) [Group G] [Fintype G]
      (M : Type) [AddCommGroup M] (ρ : Representation ℤ G M)
      (α : Type)
      (f : Rep.of ρ.dual ⟶ Rep.free ℤ G α) (g : Rep.free ℤ G α ⟶ Rep.of ρ) (hfg : f ≫ g = 0),
      (ShortComplex.mk f g hfg).ShortExact →
      ∀ i : ℤ, Nonempty (tateCohomology (Rep.of ρ) (i + 2) ≅ tateCohomology (Rep.of ρ) i) := by
  sorry

end OMA.S_mo_311053
