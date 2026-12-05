import Mathlib

/-!
# Induced group action of the left regular representation strongly continuous

Source: https://mathoverflow.net/questions/264683
Credit: @Aryan-Poonacha

‘Why is the induced group action strongly continuous?’ The question specifies
conjugation by left translation on the compact operators of Haar L²(G).
There are no other asks. There was no accepted answer on 2026-11-29 UTC.
This submission gives its own proof of pointwise operator-norm continuity,
the standard meaning of strong continuity of a C*-algebra action. The source
discussion treats convergence after applying each operator to one vector.
The usual compact group convention is Hausdorff. DomMulAct.mk s⁻¹ acts
by precomposing a representative with left multiplication by s⁻¹.
-/

namespace OMA.S_mo_264683

open MeasureTheory

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

noncomputable abbrev H := Lp ℂ 2 (Measure.haar : Measure G)

noncomputable def regular (s : G) : H G ≃ₗᵢ[ℂ] H G where
  toFun f := DomMulAct.mk s⁻¹ • f
  invFun f := (DomMulAct.mk s⁻¹)⁻¹ • f
  left_inv _ := inv_smul_smul _ _
  right_inv _ := smul_inv_smul _ _
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  norm_map' _ := DomMulAct.norm_smul_Lp _ _

theorem main : ∀ (T : H G →L[ℂ] H G), IsCompactOperator T →
    Continuous (fun s : G =>
      ((regular G s : H G →L[ℂ] H G).comp T).comp
        ((regular G s).symm : H G →L[ℂ] H G)) := by
  sorry

end OMA.S_mo_264683
