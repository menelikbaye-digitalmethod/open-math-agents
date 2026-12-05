import OMAStatements.S_mo_430848
import Mathlib

/-!
`Spec` is a right adjoint (`ΓSpec.adjunction`), so it preserves limits. The coproduct cocone
`A ⊗[ℤ] B` is a colimit in `CommRingCat`, hence its opposite is a limit binary fan, and its
image `Spec (A ⊗ B)` with projections `Spec.map inl`, `Spec.map inr` is a product of `Spec A` and
`Spec B`. Compare with the chosen product to get `e`, and put `eSwap = e ≪≫ braiding`.
-/

open OMA.S_mo_430848
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_430848.main := by
  intro A B
  have hc := (CommRingCat.coproductCoconeIsColimit A B)
  have hop := BinaryCofan.IsColimit.op hc
  have hl : IsLimit (Scheme.Spec.mapCone (CommRingCat.coproductCocone A B).op) :=
    isLimitOfPreserves Scheme.Spec hop
  have hfan : IsLimit (BinaryFan.mk (Spec.map (CommRingCat.coproductCocone A B).inl)
      (Spec.map (CommRingCat.coproductCocone A B).inr)) := by
    have := (isLimitMapConeBinaryFanEquiv Scheme.Spec _ _).1 hl
    exact this
  let e := IsLimit.conePointUniqueUpToIso hfan (prodIsProd (Spec A) (Spec B))
  refine ⟨e, e ≪≫ prod.braiding (Spec A) (Spec B), ?_, ?_, rfl⟩
  · exact IsLimit.conePointUniqueUpToIso_hom_comp hfan (prodIsProd _ _) ⟨WalkingPair.left⟩
  · exact IsLimit.conePointUniqueUpToIso_hom_comp hfan (prodIsProd _ _) ⟨WalkingPair.right⟩
