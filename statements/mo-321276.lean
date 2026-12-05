import Mathlib

/-!
# Is the quotient presheaf $\mathbb{G}_m/\mu_p$ an étale sheaf?

Source: https://mathoverflow.net/questions/321276 (Taisong Jing, 20 January 2019)
Credit: @AlethiaQuizForge

Let `k` be a field of characteristic `p > 0`. The question asks whether the quotient presheaf
`𝔾_m / μ_p`, that is `X ↦ 𝒪(X)ˣ / μ_p(𝒪(X))`, is a sheaf for the étale topology on the category
of `k`-schemes.

Formalization choices.
* The category of `k`-schemes is `Over (Spec k)`. Its étale topology is
  `Scheme.etaleTopology.over (Spec k)`, induced from Mathlib's big étale topology on schemes:
  a sieve on `X → Spec k` covers when its image in the category of schemes is a covering sieve
  of `X`, i.e. contains a jointly surjective family of étale morphisms to `X`.
* `μ_p(R)` is `rootsOfUnity p R = {u ∈ Rˣ | u ^ p = 1}`, which for a ring `R` is the set of all
  `x ∈ R` with `x ^ p = 1`. The quotient presheaf of groups `𝔾_m / μ_p` is the objectwise quotient
  `X ↦ Γ(X, 𝒪_X)ˣ ⧸ μ_p(Γ(X, 𝒪_X))`. Being a sheaf is a condition on the underlying presheaf of
  sets, so `GmModMu` takes values in `Type`.
* The question is a yes/no question, asked for an arbitrary field of characteristic `p > 0`.
  `main` states the affirmative answer for every such field: a proof of `main` answers yes, and
  a proof of `¬ main` (a field of characteristic `p > 0` for which the sheaf condition fails)
  answers no.
* `k` and the schemes live in the universe `Type`.
-/

namespace OMA.S_mo_321276

open CategoryTheory AlgebraicGeometry Opposite

/-- The quotient presheaf `𝔾_m / μ_p` on the category of `k`-schemes:
`X ↦ Γ(X, 𝒪_X)ˣ ⧸ μ_p(Γ(X, 𝒪_X))`, with the maps induced by pulling back global sections. -/
noncomputable def GmModMu (k : Type) [Field k] (p : ℕ) :
    (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ Type where
  obj X := Γ(X.unop.left, ⊤)ˣ ⧸ rootsOfUnity p Γ(X.unop.left, ⊤)
  map {X Y} f := TypeCat.ofHom (QuotientGroup.map (rootsOfUnity p Γ(X.unop.left, ⊤))
      (rootsOfUnity p Γ(Y.unop.left, ⊤)) (Units.map f.unop.left.appTop.hom.toMonoidHom)
      (fun u hu => by
        rw [Subgroup.mem_comap, mem_rootsOfUnity] at *
        rw [← map_pow, hu, map_one]))
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    induction x using QuotientGroup.induction_on with
    | H u =>
      simp only [TypeCat.ofHom_apply, QuotientGroup.map_mk, types_id_apply]
      congr 1
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    induction x using QuotientGroup.induction_on with
    | H u =>
      simp only [TypeCat.ofHom_apply, QuotientGroup.map_mk, types_comp_apply]
      congr 1

/-- Is `𝔾_m / μ_p` a sheaf for the étale topology on `k`-schemes, for every field `k` of
characteristic `p > 0`? -/
theorem main : ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p],
    Presieve.IsSheaf ((Scheme.etaleTopology.{0}).over (Spec (CommRingCat.of k))) (GmModMu k p) := by
  sorry

end OMA.S_mo_321276
