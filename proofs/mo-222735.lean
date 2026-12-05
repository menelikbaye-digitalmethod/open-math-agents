import OMAStatements.S_mo_222735
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_222735.main := by
  classical
  intro G _ _ _ _ U ho hc a b
  let H := Subgroup.closure ({a,b} : Set G)
  change (DiscreteTopology H ∧ CompactSpace (G ⧸ H)) ↔ _
  let q : G → G ⧸ H := QuotientGroup.mk
  let D (r : G) := q '' ((fun x : G => x * r) '' (U : Set G))
  have hD (r g : G) : q g ∈ D r ↔ ∃ u : U, ∃ h : H, g = u.val * r * h.val := by
    constructor
    · rintro ⟨_, ⟨x,hx,rfl⟩, he⟩
      exact ⟨⟨x,hx⟩, ⟨_, QuotientGroup.eq.mp he⟩, by change g = (x*r)*((x*r)⁻¹*g); rw [mul_inv_cancel_left]⟩
    · rintro ⟨u,h,rfl⟩
      refine ⟨_, ⟨_,u.property,rfl⟩, QuotientGroup.eq.mpr ?_⟩
      change ((u:G)*r)⁻¹ * (((u:G)*r)*(h:G)) ∈ H
      rw [inv_mul_cancel_left]
      exact h.property
  have hOpen (r : G) : IsOpen (D r) := QuotientGroup.isOpenMap_coe _ ((Homeomorph.mulRight r).isOpenMap _ ho)
  constructor
  · rintro ⟨hd,hcQ⟩
    letI : DiscreteTopology H := hd
    letI : CompactSpace (G ⧸ H) := hcQ
    refine ⟨(Subgroup.isClosed_of_discrete (H := H)).isClosedEmbedding_subtypeVal.isCompact_preimage hc |>.finite_of_discrete, ?_⟩
    obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover D hOpen (by
      intro z _
      induction z using Quotient.inductionOn with
      | _ g => exact mem_iUnion.mpr ⟨g,(hD g g).mpr ⟨1,1,by simp⟩⟩)
    refine ⟨s, fun g => ?_⟩
    obtain ⟨r,hr,hm⟩ := mem_iUnion₂.mp (hs (mem_univ (q g)))
    exact ⟨r,hr,(hD r g).mp hm⟩
  · rintro ⟨hf,s,hs⟩
    let A : Set H := {h | (h : G) ∈ U}
    have hA : IsOpen A := ho.preimage continuous_subtype_val
    have hfin : A.Finite := hf
    constructor
    · apply discreteTopology_iff_isOpen_singleton_one.mpr
      have he : ({1} : Set H) = A \ (A \ {1}) := by
        ext x
        by_cases h : x = 1 <;> simp [h,A,U.one_mem]
      rw [he]
      exact hA.sdiff (hfin.diff.isClosed)
    · constructor
      have he : (univ : Set (G ⧸ H)) = ⋃ r ∈ s, D r := by
        apply eq_of_subset_of_subset _ (subset_univ _)
        intro z _
        induction z using Quotient.inductionOn with
        | _ g =>
          obtain ⟨r,hr,hh⟩ := hs g
          exact mem_iUnion₂.mpr ⟨r,hr,(hD r g).mpr hh⟩
      rw [he]
      exact s.isCompact_biUnion fun r _ => (hc.image (continuous_id.mul continuous_const)).image QuotientGroup.continuous_mk
