import Mathlib

/-! # Confusion in identification of quasicoherent sheaves on BG and G-representations
https://mathoverflow.net/questions/454259

We use the point-atlas descent presentation: the double overlap is indexed by G,
and the two successive changes of trivialization on the triple overlap by G × G.
Pullback from the base equips a vector space with identity transitions. The
pushforward is characterized by its right-adjoint universal property.
-/
namespace OMA.S_mo_454259
/-- Normalized descent isomorphisms on the components of the double overlap. -/
structure Datum (k G V : Type*) [Field k] [Group G] [AddCommGroup V] [Module k V] where
  tr : G → V ≃ₗ[k] V
  unit_tr : ∀ v, tr 1 v = v
  cocycle : ∀ g h v, tr (g*h) v = tr g (tr h v)

/-- Identification on a fixed atlas fiber, and the universal factorization of
maps from a pulled-back vector space through the invariant subspace. The
compatibility equation is descent for a linear map with trivial source action. -/
theorem main : ∀ {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [Finite G],
    ∃ E : Datum k G V ≃ Representation k G V,
      (∀ D g v, E D g v = D.tr g v) ∧
      ∀ (W : Type*) [AddCommGroup W] [Module k W] (D : Datum k G V) (f : W →ₗ[k] V),
        (∀ g w, D.tr g (f w) = f w) ↔
        ∃! l : W →ₗ[k] (E D).invariants, (E D).invariants.subtype.comp l = f := by sorry
end OMA.S_mo_454259
