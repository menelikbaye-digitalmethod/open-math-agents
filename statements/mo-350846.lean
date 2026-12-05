import Mathlib

/-!
# Global functions on a product over an Artinian ring
Source: https://mathoverflow.net/questions/350846
Credit: @Aryan-Poonacha

“I want to prove that $c$ is an isomorphism” for smooth finite-type schemes over
an Artinian ring with algebraically closed residue field, “connected if that helps”.
The question had no accepted answer on 2026-11-29. I include connectedness and
express the tensor comparison by its pushout property. Smooth morphisms are
locally of finite type, so quasi-compactness gives finite type. The question's
additional group-scheme application is separate. SashaP (2020-01-21) suggested
using a deformation with a section only locally divisible by the base nilpotent.
The Lean formalization of that observation is this submission's own.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.S_mo_350846

theorem main :
    ∀ (R : CommRingCat.{0}) [IsArtinianRing R] [IsLocalRing R]
      [IsAlgClosed (IsLocalRing.ResidueField R)] (X Y : Scheme.{0})
      (f : X ⟶ Spec R) (g : Y ⟶ Spec R) [Smooth f] [Smooth g]
      [QuasiCompact f] [QuasiCompact g] [ConnectedSpace X] [ConnectedSpace Y],
      IsPushout f.appTop g.appTop (pullback.fst f g).appTop
        (pullback.snd f g).appTop := by
  sorry

end OMA.S_mo_350846
