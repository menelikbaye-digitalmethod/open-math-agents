import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R3
import Mathlib

/-! Four anchors suffice to witness the generating secants. Each secant uses two points of the ambient four-point cap for its own anchors. The cap lemma is adapted from the merged Erdős 101 R1.H1.R4.H1 proof. -/

open EuclideanGeometry Finset
open scoped Classical
private lemma at_most_four {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra h
  have h5 : 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card := by omega
  obtain ⟨U, hUsub, hU5⟩ := Finset.exists_subset_card_eq h5
  apply hcap (U : Set ℝ²) (Finset.coe_subset.mpr (hUsub.trans (Finset.filter_subset _ S)))
    U.finite_toSet (by simpa using hU5)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hUsub hp)).2
  exact ⟨u, hu.symm⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R3.H1 := by
  classical
  intro T B U cap BT UT dis gen
  have hnot (p) (hp : p ∈ U) : p ∉ B := Finset.disjoint_left.mp dis hp
  have choose_support (p : ℝ²) : ∃ A : Finset ℝ², p ∈ U →
      A ⊆ B ∧ p ∉ A ∧
      (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, a ≠ b ∧ c ≠ d ∧
       line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) ∧ A.card ≤ 4 ∧
      (∀ x ∈ A, ∃ y ∈ B, x ≠ y ∧ p ∈ line[ℝ,x,y]) := by
    by_cases hp : p ∈ U
    · obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,hL,hp1,hp2⟩ := (gen p hp).resolve_left (hnot p hp)
      let A : Finset ℝ² := {a,b,c,d}
      have sub : A ⊆ B := by intro w hw; simp only [A,mem_insert,mem_singleton] at hw; rcases hw with h|h|h|h <;> subst w <;> assumption
      refine ⟨A, fun _ => ⟨sub, fun h => hnot p hp (sub h), ⟨a,by simp [A],b,by simp [A],c,by simp [A],d,by simp [A],hab,hcd,hL,hp1,hp2⟩, ?_, ?_⟩⟩
      · dsimp [A]
        grind [Finset.card_insert_le, Finset.card_singleton]
      · intro x hx
        simp only [A,mem_insert,mem_singleton] at hx
        rcases hx with hx|hx|hx|hx <;> subst x
        · exact ⟨b,hb,hab,hp1⟩
        · exact ⟨a,ha,hab.symm,Set.pair_comm a b ▸ hp1⟩
        · exact ⟨d,hd,hcd,hp2⟩
        · exact ⟨c,hc,hcd.symm,Set.pair_comm c d ▸ hp2⟩
    · exact ⟨∅,fun h => (hp h).elim⟩
  choose S hS using choose_support
  refine ⟨S,fun p hp => ⟨(hS p hp).1,(hS p hp).2.1,Or.inr (hS p hp).2.2.1,(hS p hp).2.2.2.1⟩,?_⟩
  intro x hx
  let F (y : ℝ²) := U.filter (fun p => x ≠ y ∧ p ∈ line[ℝ,x,y])
  have bound (y : ℝ²) (hy : y ∈ B) : (F y).card ≤ 2 := by
    by_cases he : x = y
    · simp [F,he]
    let L := line[ℝ,x,y]
    have sub : F y ∪ {x,y} ⊆ T.filter (fun p => p ∈ L) := by
      intro p hp
      rcases mem_union.mp hp with hu|hh
      · exact mem_filter.mpr ⟨UT (mem_filter.mp hu).1,(mem_filter.mp hu).2.2⟩
      · simp only [mem_insert,mem_singleton] at hh
        rcases hh with rfl|rfl
        · exact mem_filter.mpr ⟨BT hx,left_mem_affineSpan_pair ..⟩
        · exact mem_filter.mpr ⟨BT hy,right_mem_affineSpan_pair ..⟩
    have hd : Disjoint (F y) {x,y} := by
      apply Finset.disjoint_left.mpr
      intro p hp hh
      apply hnot p (mem_filter.mp hp).1
      rcases Finset.mem_insert.mp hh with rfl|h
      · exact hx
      · exact Finset.mem_singleton.mp h ▸ hy
    have h := (Finset.card_le_card sub).trans (at_most_four cap x y)
    rw [Finset.card_union_of_disjoint hd,Finset.card_pair he] at h
    omega
  have sub : U.filter (fun p => x ∈ S p) ⊆ B.biUnion F := by
    intro p hp
    obtain ⟨hu,hs⟩ := mem_filter.mp hp
    obtain ⟨y,hy,hxy,hl⟩ := (hS p hu).2.2.2.2 x hs
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hu,hxy,hl⟩⟩
  calc
    _ ≤ (B.biUnion F).card := card_le_card sub
    _ ≤ ∑ y ∈ B, (F y).card := card_biUnion_le
    _ ≤ ∑ _ ∈ B, 2 := sum_le_sum bound
    _ = 2 * B.card := by simp [Nat.mul_comm]
