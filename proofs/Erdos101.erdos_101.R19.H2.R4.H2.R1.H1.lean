import OMAReductions.R_Erdos101_erdos_101_R19_H2_R4_H2_R1
import Mathlib
namespace OMAProof85517H1
open EuclideanGeometry
open scoped Classical
lemma greedy_indep' {α : Type*} [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
    (hsymm : ∀ a b, R a b → R b a) (Δ : ℕ) :
    ∀ S : Finset α, (∀ p ∈ S, ((S.erase p).filter (R p)).card ≤ Δ) →
      ∃ T ⊆ S, S.card ≤ (Δ + 1) * T.card ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ R a b := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hdeg
    rcases S.eq_empty_or_nonempty with hS | ⟨p, hp⟩
    · exact ⟨∅, by simp, by simp [hS], by simp⟩
    let S' := (S.erase p).filter (fun b => ¬ R p b)
    have hS'sub : S' ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have hpS' : p ∉ S' := by
      intro h; exact (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have hss : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hS'sub, fun h => hpS' (h ▸ hp)⟩
    have hdeg' : ∀ a ∈ S', ((S'.erase a).filter (R a)).card ≤ Δ := fun a ha =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset_erase a hS'sub))).trans
        (hdeg a (hS'sub ha))
    obtain ⟨T', hT'S', hcard', hind'⟩ := ih S' hss hdeg'
    have hpT' : p ∉ T' := fun h => hpS' (hT'S' h)
    refine ⟨insert p T', Finset.insert_subset hp (hT'S'.trans hS'sub), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hpT']
      have h1 : ((S.erase p).filter (fun b => R p b)).card + S'.card = (S.erase p).card :=
        Finset.card_filter_add_card_filter_not _
      have h3 := hdeg p hp
      have h4 : (S.erase p).card + 1 = S.card := Finset.card_erase_add_one hp
      nlinarith
    · intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact (Finset.mem_filter.mp (hT'S' hb)).2
      · intro h; exact (Finset.mem_filter.mp (hT'S' ha)).2 (hsymm _ _ h)
      · exact hind' a ha b hb hab

theorem main : OMA.R_Erdos101_erdos_101_R19_H2_R4_H2_R1.H1 := by
  intro W x0 x1 y0 y1 hx0 hx1 hy0 hy1 hcap
  obtain ⟨P, hP⟩ : ∃ P : Finset ℝ², P = {x0, x1, y0, y1} := ⟨_, rfl⟩
  rw [← hP] at hcap ⊢
  have hPW : ∀ p ∈ P, p ∉ W := by
    intro p hp
    rw [hP] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hPc : P.card ≤ 4 := by rw [hP]; exact Finset.card_le_four
  let R : ℝ² → ℝ² → Prop := fun a b => a ∈ W ∧ b ∈ W ∧ ∃ p ∈ P, b ∈ line[ℝ, p, a]
  have hsymm : ∀ a b, R a b → R b a := by
    rintro a b ⟨ha, hb, p, hp, hbl⟩
    refine ⟨hb, ha, p, hp, ?_⟩
    have hpb : p ≠ b := fun h => hPW p hp (h ▸ hb)
    have he : line[ℝ, p, b] = line[ℝ, p, a] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hbl hpb
    rw [he]; exact right_mem_affineSpan_pair ℝ _ _
  have hdeg : ∀ z ∈ W, ((W.erase z).filter (R z)).card ≤ 8 := by
    intro z hz
    have hsub : (W.erase z).filter (R z) ⊆
        P.biUnion (fun p => (W.filter (fun w => w ∈ line[ℝ, p, z])).erase z) := by
      intro w hw
      obtain ⟨hwe, hR⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwz, hwW⟩ := Finset.mem_erase.mp hwe
      obtain ⟨-, -, p, hp, hwl⟩ := hR
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_erase.mpr ⟨hwz,
        Finset.mem_filter.mpr ⟨hwW, hwl⟩⟩⟩
    have hle : ∀ p ∈ P, ((W.filter (fun w => w ∈ line[ℝ, p, z])).erase z).card ≤ 2 := by
      intro p hp
      have hmem : z ∈ W.filter (fun w => w ∈ line[ℝ, p, z]) :=
        Finset.mem_filter.mpr ⟨hz, right_mem_affineSpan_pair ℝ _ _⟩
      have := Finset.card_erase_of_mem hmem
      have h3 := hcap p hp z hz
      omega
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ 2 hle).trans ?_
    rw [smul_eq_mul]; omega
  obtain ⟨T, hTW, hcard, hind⟩ := greedy_indep' R hsymm 8 W hdeg
  refine ⟨T, hTW, by simpa using hcard, ?_⟩
  intro p hp z1 hz1 z2 hz2 hne hl
  exact hind z1 hz1 z2 hz2 hne ⟨hTW hz1, hTW hz2, p, hp, hl⟩

end OMAProof85517H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R4_H2_R1.H1 := OMAProof85517H1.main
