import Mathlib
/-! # Representation of locally profinite group
https://mathoverflow.net/questions/408210 -/
namespace OMA.S_mo_408210

noncomputable def fixed {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
    (H K : Subgroup G) (g : G) (σ : Representation ℂ H W) : Submodule ℂ W :=
  Representation.invariants (σ.comp ((K.map (MulAut.conj g).toMonoidHom).comap H.subtype).subtype)

/-- Do the coordinate forms of a basis span the full algebraic dual? -/
theorem main : ∀ (G W : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [AddCommGroup W] [Module ℂ W] (H K : Subgroup G), IsClosed (H : Set G) →
    IsOpen (K : Set G) → IsCompact (K : Set G) → ∀ (σ : Representation ℂ H W),
    (∀ w : W, IsOpen {h : H | σ h w = w}) →
    (∃ (I : Type) (_ : Countable I), Nonempty (Module.Basis I ℂ W)) →
    ∀ (g : G) (ι : Type) (b : Module.Basis ι ℂ (fixed H K g σ)),
    Submodule.span ℂ (Set.range b.coord) = ⊤ := by sorry
end OMA.S_mo_408210
