import Mathlib

/-!
# The map $\mathbb{Z}[S] \rightarrow \lim_i \mathbb{Z}[S_i]$ is injective

Source: https://mathoverflow.net/questions/432243
Credit: @thomasfredrickson

Known result: Peter Scholze sketched the argument in a comment
(https://mathoverflow.net/questions/432243#comment1112542_432243) and R. van Dobben de Bruyn
supplied the cofiltering step (https://mathoverflow.net/questions/432243#comment1112547_432243);
this file formalizes the question, and the proof follows their comments.

The question (from the proof of Proposition 2.1 in Clausen and Scholze, Lectures on Analytic
Geometry): let `S = lim_i S_i` be a profinite set, written as a limit of finite sets, with
projections `p_i : S → S_i`. The map
`ι_* : ℤ[S] → lim_i ℤ[S_i]`, `∑ n_k [s_k] ↦ (∑ n_k [p_i(s_k)])_i`
is the map `ι_T` of the post at `T = *` (a point). The post asks how to prove that `ι_*` is
injective, so `main` states that `ι_*` is injective.

Formalization notes.
* The profinite set is presented as in Mathlib: a cofiltered (small) index category `I`, a
  diagram `F : I ⥤ FintypeCat` of finite sets `S_i = F.obj i`, and a limit cone `c` of
  `F ⋙ FintypeCat.toProfinite` in `Profinite` (each `S_i` with the discrete topology).
  `S = c.pt` and `p_i = c.π.app i`. Cofilteredness is the usual meaning of an inverse limit
  (see the comment of R. van Dobben de Bruyn); without it the claim fails (e.g. a product of two
  finite sets as a limit over a discrete two-object category).
* The free abelian group `ℤ[X]` on a set `X` is `X →₀ ℤ` (finitely supported functions), and the
  map induced by `p : X → Y` is `Finsupp.mapDomain p`.
* `limFree G` is the limit of the abelian groups `ℤ[G.obj i]`, realized as usual as the
  subgroup of compatible families in the product `∏_i ℤ[G.obj i]`, and `iota F c` is the map `ι_*`.
-/

namespace OMA.S_mo_432243

open CategoryTheory Limits

universe u

/-- The limit `lim_i ℤ[S_i]` of the free abelian groups on the finite sets `S_i = G.obj i`:
the compatible families `(x_i)_i` with `ℤ[G.map f] (x_i) = x_j` for every `f : i ⟶ j`. -/
def limFree {I : Type u} [SmallCategory I] (G : I ⥤ Profinite.{u}) :
    AddSubgroup (∀ i, G.obj i →₀ ℤ) where
  carrier := {x | ∀ ⦃i j : I⦄ (f : i ⟶ j), Finsupp.mapDomain (G.map f) (x i) = x j}
  zero_mem' := by intro i j f; simp
  add_mem' := by
    intro a b ha hb i j f
    simp [Finsupp.mapDomain_add, ha f, hb f]
  neg_mem' := by
    intro a ha i j f
    have h := map_neg (Finsupp.mapDomain.addMonoidHom (M := ℤ) (G.map f)) (a i)
    simp only [Finsupp.mapDomain.addMonoidHom_apply] at h
    simp only [Pi.neg_apply, h, ha f]

/-- The map `ι_* : ℤ[S] → lim_i ℤ[S_i]`, `∑ n_k [s_k] ↦ (∑ n_k [p_i(s_k)])_i`, where
`S = c.pt` and `p_i = c.π.app i`. -/
noncomputable def iota {I : Type u} [SmallCategory I] (F : I ⥤ FintypeCat.{u})
    (c : Cone (F ⋙ FintypeCat.toProfinite)) (v : c.pt →₀ ℤ) :
    limFree (F ⋙ FintypeCat.toProfinite) :=
  ⟨fun i => Finsupp.mapDomain (c.π.app i) v, by
    intro i j f
    simp only
    rw [← Finsupp.mapDomain_comp]
    congr 1
    funext x
    have := c.w f
    exact congrArg (fun g => g x) (congrArg (fun h => ConcreteCategory.hom h) this)⟩

/-- For a profinite set `S = lim_i S_i` (a cofiltered limit of finite sets), the map
`ι_* : ℤ[S] → lim_i ℤ[S_i]` is injective. -/
theorem main : ∀ {I : Type u} [SmallCategory I] [IsCofiltered I] (F : I ⥤ FintypeCat.{u})
    (c : Cone (F ⋙ FintypeCat.toProfinite)), IsLimit c →
    Function.Injective (iota F c) := by
  sorry

end OMA.S_mo_432243
