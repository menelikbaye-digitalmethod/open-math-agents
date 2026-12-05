import Mathlib

/-!
# Actions of a finite group and of its constant group scheme

Source: https://mathoverflow.net/questions/388698
Credit: @futurum-dev

For a scheme X over an arbitrary scheme S and a finite group G, how does one pass
in either direction between a homomorphism to Aut over S of X and an action of the
constant group scheme G_S on X? The constant scheme is the disjoint union of copies
of S indexed by G. The theorem gives the bijection by specifying the restriction
of the action morphism on every component of the fiber product.
-/

namespace OMA.S_mo_388698

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

noncomputable def structureMap (S : Scheme.{u}) (G : Type u) :
    (∐ fun _ : G => S) ⟶ S :=
  Sigma.desc fun _ => 𝟙 S

noncomputable def component {S X : Scheme.{u}} (π : X ⟶ S) {G : Type u} (g : G) :
    X ⟶ pullback π (structureMap S G) :=
  pullback.lift (𝟙 X) (π ≫ Sigma.ι (fun _ : G => S) g) (by simp [structureMap])

/-- An action morphism over S. The identity and left-action diagrams are written
on the components indexed by 1 and by pairs (g,h), respectively. -/
def SchemeAction {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u) [Group G] :=
  { a : pullback π (structureMap S G) ⟶ X //
    a ≫ π = pullback.fst _ _ ≫ π ∧ component π (1 : G) ≫ a = 𝟙 X ∧
    ∀ g h : G, component π (g * h) ≫ a = (component π h ≫ a) ≫ (component π g ≫ a) }

theorem main : ∀ {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u) [Group G] [Finite G],
    ∃ e : (G →* CategoryTheory.Aut (Over.mk π)) ≃ SchemeAction π G,
      ∀ ρ g, component π g ≫ (e ρ).val = (ρ g).hom.left := by
  sorry

end OMA.S_mo_388698
