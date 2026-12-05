import OMAStatements.S_mo_176034

namespace GroupTopologyProof

open TopologicalSpace Function OMA.S_mo_176034

universe u

lemma le_prune {G : Type u} [Group G] (t : TopologicalSpace G) :
    t ≤ prune t :=
  le_sup_left.trans le_sup_left

lemma fixed_iff {G : Type u} [Group G] (t : TopologicalSpace G) :
    t ∈ fixedPoints (prune (G := G)) ↔ @IsTopologicalGroup G t _ := by
  have hm : @Continuous (G × G) G (squareTopology t) t (fun p : G × G => p.1 * p.2) ↔
      coinduced (fun p : G × G => p.1 * p.2) (squareTopology t) ≤ t :=
    continuous_iff_coinduced_le
  have hi : @Continuous G G t t (fun x : G => x⁻¹) ↔
      coinduced (fun x : G => x⁻¹) t ≤ t :=
    continuous_iff_coinduced_le
  rw [mem_fixedPoints_iff]
  change prune t = t ↔ _
  rw [le_antisymm_iff, and_iff_left (le_prune t)]
  change (_ ⊔ _ ⊔ _ : TopologicalSpace G) ≤ t ↔ _
  rw [sup_le_iff, sup_le_iff, and_iff_right le_rfl, ← hm, ← hi]
  constructor
  · rintro ⟨hmul, hinv⟩
    exact { continuous_mul := hmul, continuous_inv := hinv }
  · intro h
    exact ⟨h.toContinuousMul.continuous_mul, h.toContinuousInv.continuous_inv⟩

end GroupTopologyProof

open OMA.S_mo_176034 GroupTopologyProof

theorem OMA.solution : type_of% @OMA.S_mo_176034.main := by
  intro G _ _ S T _ _
  let a := (Order.succ (Cardinal.mk (TopologicalSpace G))).ord
  have hfix : stage S T a ∈ Function.fixedPoints (prune (G := G)) :=
    OrdinalApprox.lfpApprox_ord_mem_fixedPoint prune (le_prune (S ⊔ T))
  refine ⟨a, fun b hb => OrdinalApprox.lfpApprox_eq_of_mem_fixedPoints prune hb hfix, ?_⟩
  have heq : (⨆ b, stage S T b) = stage S T a :=
    OrdinalApprox.iSup_lfpApprox_eq_of_mem_fixedPoints prune hfix
  rw [heq]
  have hstart : S ⊔ T ≤ stage S T a := OrdinalApprox.le_lfpApprox prune
  refine ⟨⟨(fixed_iff _).mp hfix, le_sup_left.trans hstart, le_sup_right.trans hstart⟩, ?_⟩
  rintro t ⟨ht, hS, hT⟩
  exact OrdinalApprox.lfpApprox_le_of_mem_fixedPoints prune ((fixed_iff t).mpr ht)
    (sup_le hS hT) a
