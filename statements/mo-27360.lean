import Mathlib

/-!
# Finite generation of Ext computed with an injective resolution

Source: https://mathoverflow.net/questions/27360
Credit: @Aryan-Poonacha

Does this mean that if I take Hom(M,-) of the injective resolution and
compute its cohomology I magically get a finitely generated module?
The question had no accepted answer when read on 2026-11-29 UTC.
The submission gives its own answer and proof. No asks are left out.

The ring is commutative so that Hom has its usual module structure. The
differential on Hom is postcomposition with the differential of the
resolution. In degree zero the incoming map is zero by the cochain shape.
-/

namespace OMA.S_mo_27360
open CategoryTheory
universe u
variable {A : Type u} [CommRing A] {N : ModuleCat.{u} A}
  (M : ModuleCat.{u} A) (I : InjectiveResolution N)

noncomputable def differential (i j : ℕ) :=
  Linear.rightComp A M (I.cocomplex.d i j)
noncomputable abbrev cycles (n : ℕ) := LinearMap.ker (differential M I n (n+1))
noncomputable abbrev boundaries (n : ℕ) :=
  (LinearMap.range (differential M I (n-1) n)).comap (cycles M I n).subtype

theorem main : ∀ (A : Type u) [CommRing A] [IsNoetherianRing A]
    (M N : ModuleCat.{u} A) [Module.Finite A M] [Module.Finite A N]
    (I : InjectiveResolution N) (n : ℕ),
    Module.Finite A (cycles M I n ⧸ boundaries M I n) := by
  sorry
end OMA.S_mo_27360
