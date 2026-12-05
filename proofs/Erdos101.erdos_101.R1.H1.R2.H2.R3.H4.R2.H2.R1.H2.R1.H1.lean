import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R1_H2_R1

/-! Four centers in general position have a common neighborhood of positive density. -/

namespace OMA.FourCenterSelection

open EuclideanGeometry Finset
open scoped Classical

-- Line occupancy proof adapted from Erdos101.R5.H2.R2.
lemma line_card_le_four_of_nonCollinear {V : Finset ℝ²} (hnc : NonCollinearFor 5 (V : Set ℝ²))
    (a b : ℝ²) : (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hgt
  obtain ⟨T, hTsub, hTcard⟩ :=
    Finset.exists_subset_card_eq (show 5 ≤ (V.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hnc (T : Set ℝ²) (Finset.coe_subset.mpr (hTsub.trans (Finset.filter_subset ..)))
    T.finite_toSet (by simpa using hTcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, ?_⟩
  intro x hx
  have hxL : x ∈ line[ℝ, a, b] := (Finset.mem_filter.mp (hTsub hx)).2
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hxL
  refine ⟨t, ?_⟩
  simp [AffineMap.lineMap_apply_module, vadd_eq_add]
  module

lemma extend_frame {A : Finset ℝ²} (hA : NonTrilinear (A : Set ℝ²))
    {r : ℝ²} (avoid : ∀ a ∈ A, ∀ b ∈ A, r ∉ line[ℝ,a,b]) :
    NonTrilinear ((insert r A : Finset ℝ²) : Set ℝ²) := by
  intro x hx y hy z hz hxy hyz hxz hc
  rw [Finset.mem_coe, Finset.mem_insert] at hx hy hz
  rcases hx with rfl | hx <;> rcases hy with rfl | hy <;> rcases hz with rfl | hz
  all_goals first
    | contradiction
    | exact hA hx hy hz hxy hyz hxz hc
    | exact avoid _ hy _ hz (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hyz)
    | exact avoid _ hx _ hz (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxz)
    | exact avoid _ hx _ hy (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxy)

theorem selection : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R1_H2_R1.H1 := by
  intro η hη
  let a := η / 2
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (80 / η)
  refine ⟨η*a^4, by positivity, N, ?_⟩
  intro S W Z R hS h5 hW hZ hw hdeg
  have hn : 80 < η * S.card := by
    have ns : (N : ℝ) ≤ S.card := by exact_mod_cast hS
    have e := (div_lt_iff₀ hη).mp (hN.trans_le ns)
    linarith
  have hnpos : 0 < (S.card : ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hη.le h]
  suffices aux : ∀ j ≤ 4, ∃ A ⊆ Z, A.card = j ∧ NonTrilinear (A : Set ℝ²) ∧
      ∃ U ⊆ W, η*a^j*S.card ≤ U.card ∧ ∀ p ∈ U, ∀ r ∈ A, R p r by
    exact aux 4 le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨∅, Finset.empty_subset _, rfl, ?_, W, Subset.rfl, by simpa using hw, by simp⟩
    intro x hx
    simp at hx
  | succ j ih =>
    intro hj
    obtain ⟨A, hAZ, hAc, hA, U, hUW, hUc, hcom⟩ := ih (by omega)
    let blocked (ab : ℝ² × ℝ²) := Z.filter (fun r => r ∈ line[ℝ,ab.1,ab.2])
    let bad := A ∪ (A ×ˢ A).biUnion blocked
    let V := Z \ bad
    have cap (ab : ℝ² × ℝ²) : (blocked ab).card ≤ 4 :=
      line_card_le_four_of_nonCollinear (NonCollinearFor.subset (Finset.coe_subset.mpr hZ) h5) _ _
    have small : bad.card ≤ 39 := by
      have h := Finset.card_biUnion_le_card_mul (A ×ˢ A) blocked 4 (fun ab _ => cap ab)
      rw [Finset.card_product, hAc] at h
      have hj3 : j ≤ 3 := by omega
      have hj9 : j*j ≤ 9 := Nat.mul_le_mul hj3 hj3
      have hu := Finset.card_union_le A ((A ×ˢ A).biUnion blocked)
      dsimp only [bad]
      omega
    have degV (p) (hp : p ∈ U) : a * S.card < (V.filter (R p)).card := by
      have hsub : (Z.filter (R p)) \ bad ⊆ V.filter (R p) := by
        intro r hr
        obtain ⟨hr, hb⟩ := Finset.mem_sdiff.mp hr
        obtain ⟨hz, he⟩ := Finset.mem_filter.mp hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz, hb⟩, he⟩
      have hcover : (Z.filter (R p)).card ≤ (V.filter (R p)).card + 39 :=
        Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add (Finset.card_le_card hsub) small)
      have hh : ((Z.filter (R p)).card : ℝ) ≤ (V.filter (R p)).card + 39 := by exact_mod_cast hcover
      have := hdeg p (hUW hp)
      dsimp only [a]
      linarith
    have hu : U.Nonempty := Finset.card_pos.mp (by
      exact_mod_cast (lt_of_lt_of_le (show 0 < η*a^j*S.card by positivity) hUc))
    have existsGood : ∃ r ∈ V, a * U.card < (U.filter (fun p => R p r)).card := by
      by_contra! badDeg
      have h := Finset.card_nsmul_lt_card_nsmul_of_lt_of_le R hu degV badDeg
      simp only [nsmul_eq_mul] at h
      have hv : (V.card : ℝ) ≤ S.card := by
        exact_mod_cast Finset.card_le_card ((Finset.sdiff_subset : V ⊆ Z).trans hZ)
      nlinarith only [h, mul_le_mul_of_nonneg_right hv
        (show 0 ≤ a * (U.card : ℝ) by positivity)]
    obtain ⟨r, hr, hmany⟩ := existsGood
    obtain ⟨hrZ, hrBad⟩ := Finset.mem_sdiff.mp hr
    have hrA : r ∉ A := fun h => hrBad (Finset.mem_union_left _ h)
    have avoid (x) (hx : x ∈ A) (y) (hy : y ∈ A) : r ∉ line[ℝ,x,y] := fun h =>
      hrBad (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, Finset.mem_filter.mpr ⟨hrZ,h⟩⟩))
    refine ⟨insert r A, Finset.insert_subset hrZ hAZ, by simp [hrA,hAc], extend_frame hA avoid,
      U.filter (fun p => R p r), (Finset.filter_subset ..).trans hUW, ?_, ?_⟩
    · rw [pow_succ]
      nlinarith only [hmany, mul_le_mul_of_nonneg_left hUc ha.le]
    · intro p hp b hb
      obtain ⟨hp, hpr⟩ := Finset.mem_filter.mp hp
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hpr
      · exact hcom p hp b hb

end OMA.FourCenterSelection

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R1_H2_R1.H1 := by
  exact OMA.FourCenterSelection.selection
