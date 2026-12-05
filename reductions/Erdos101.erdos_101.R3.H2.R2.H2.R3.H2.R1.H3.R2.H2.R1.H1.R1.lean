import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R1
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-!
# Four-point lines near and far from defects in the anchor secants

An exterior point is regular if exactly two anchor secants pass through it
and each contains exactly two exterior points. Such secants necessarily
contain exactly two anchors. Let δ = b(b−1)−2|T \ B|. Refining the critical
budget identity of sibling R3.H2.R9 gives penalties 5 and 12 for three
and four collinear anchors. At most δ exterior points fail regularity.

Connect distinct exterior points on a common anchor secant. The first
layer around the irregular points has at most 3δ vertices. Successive
layers never increase since a regular vertex has degree at most two
and has an inward neighbor. The radius-r neighborhood therefore has
at most (1+3r)δ points for every r. These bounds hold without removing
points from T, preserving the original hereditary premise.

A dense family now has either a dense subfamily avoiding defects to radius
s at each of its four points, or a dense subfamily meeting that neighborhood.
The latter forces an explicit positive lower bound for the anchor defect.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R1_H1_R1
open EuclideanGeometry
open scoped Classical BigOperators

set_option maxHeartbeats 1500000 in
/-- Count all ordered anchor pairs. Every vacant place, excess exterior incidence,
three-anchor secant, and four-anchor secant contributes the displayed cost. -/
theorem anchor_accounting {T B : Finset ℝ²} (h5 : NonCollinearFor 5 (T : Set ℝ²))
    (hBT : B ⊆ T)
    (hrec : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
    :
    let X := T \ B
    let K : Finset (AffineSubspace ℝ ℝ²) := B.offDiag.image fun z => line[ℝ,z.1,z.2]
    let load := fun (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) => (S.filter fun p => p ∈ L).card
    let c := fun p : ℝ² => (K.filter fun L => p ∈ L).card
    B.card*(B.card-1) = 2*X.card + 5*(K.filter fun L => load B L = 3).card +
      12*(K.filter fun L => load B L = 4).card + (∑ L ∈ K, (4-load B L-load X L)) +
      (∑ p ∈ X, (c p-2)) ∧
    (∀ L ∈ K, 2 ≤ load B L ∧ load B L + load X L ≤ 4) ∧
    (∀ p ∈ X, 2 ≤ c p) := by
  let carriers (B : Finset ℝ²) := B.offDiag.image fun z => line[ℝ, z.1, z.2]
  let onLine (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) := (S.filter fun p => p ∈ L).card
  let degree (B : Finset ℝ²) (p : ℝ²) := ((carriers B).filter fun L => p ∈ L).card
  let Reconstructed (T B : Finset ℝ²) : Prop :=
    ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]

  have mem_carriers {B : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
      L ∈ carriers B ↔ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ line[ℝ, a, b] = L := by
    constructor
    · rintro h
      obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
      exact ⟨a, ha, b, hb, hne, rfl⟩
    · rintro ⟨a, ha, b, hb, hne, rfl⟩
      exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_offDiag.mpr ⟨ha,hb,hne⟩, rfl⟩

  have pair_count (B : Finset ℝ²) :
      ∑ L ∈ carriers B, onLine B L * (onLine B L - 1) = B.card * (B.card - 1) := by
    let join := fun z : ℝ² × ℝ² => line[ℝ,z.1,z.2]
    have hf (L) (hL : L ∈ carriers B) :
        (B.offDiag.filter fun z => join z = L) = (B.filter fun p => p ∈ L).offDiag := by
      obtain ⟨a, _, b, _, hab, rfl⟩ := mem_carriers.mp hL
      ext ⟨u,v⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨hu,hv,huv⟩,he⟩
        change line[ℝ,u,v] = line[ℝ,a,b] at he
        exact ⟨⟨hu, he ▸ left_mem_affineSpan_pair ℝ u v⟩,
          ⟨hv, he ▸ right_mem_affineSpan_pair ℝ u v⟩, huv⟩
      · rintro ⟨⟨hu,huL⟩, ⟨hv,hvL⟩, huv⟩
        exact ⟨⟨hu,hv,huv⟩, affineSpan_pair_eq_of_mem_of_mem_of_ne huL hvL huv⟩
    have hc := Finset.card_eq_sum_card_image join B.offDiag
    change B.offDiag.card = ∑ L ∈ carriers B, (B.offDiag.filter fun z => join z = L).card at hc
    simp only [Finset.offDiag_card] at hc
    rw [Nat.mul_sub_left_distrib, mul_one, hc]
    exact Finset.sum_congr rfl fun L hL => by
      rw [hf L hL, Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]

  have capacity {T B : Finset ℝ²} (h5 : NonCollinearFor 5 (T : Set ℝ²))
      (hBT : B ⊆ T) {L} (hL : L ∈ carriers B) :
      2 ≤ onLine B L ∧ onLine B L + onLine (T \ B) L ≤ 4 := by
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_carriers.mp hL
    let L := line[ℝ,a,b]
    have hlow : {a,b} ⊆ B.filter (fun p => p ∈ L) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨ha,left_mem_affineSpan_pair ℝ _ _⟩
      · exact Finset.mem_filter.mpr ⟨hb,right_mem_affineSpan_pair ℝ _ _⟩
    refine ⟨by simpa [onLine, L, Finset.card_pair hab] using Finset.card_le_card hlow, ?_⟩
    have hdis : Disjoint (B.filter fun p => p ∈ L) ((T \ B).filter fun p => p ∈ L) :=
      Finset.disjoint_left.mpr fun _ hp hq => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2 (Finset.mem_filter.mp hp).1
    have hpart : onLine B L + onLine (T \ B) L = onLine T L := by
      unfold onLine
      rw [← Finset.card_union_of_disjoint hdis, ← Finset.filter_union, Finset.union_sdiff_of_subset hBT]
    change onLine B L + onLine (T \ B) L ≤ 4
    rw [hpart]
    by_contra! hlarge
    obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (show 5 ≤ (T.filter fun p => p ∈ L).card from hlarge)
    apply h5 (A : Set ℝ²) (fun p hp => (Finset.mem_filter.mp (hA hp)).1) A.finite_toSet
      (by simpa using hAc)
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b-a, fun p hp => ?_⟩
    obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hA hp)).2
    exact ⟨t, by rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub]⟩

  have degree_two {T B : Finset ℝ²} (h : Reconstructed T B) {p} (hp : p ∈ T \ B) :
      2 ≤ degree B p := by
    obtain ⟨hT,hn⟩ := Finset.mem_sdiff.mp hp
    obtain hB | ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,hne,hp1,hp2⟩ := h p hT
    · exact (hn hB).elim
    let F := (carriers B).filter fun L => p ∈ L
    have hpair : {line[ℝ,a,b], line[ℝ,c,d]} ⊆ F := by
      intro L hL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨mem_carriers.mpr ⟨a,ha,b,hb,hab,rfl⟩,hp1⟩
      · exact Finset.mem_filter.mpr ⟨mem_carriers.mpr ⟨c,hc,d,hd,hcd,rfl⟩,hp2⟩
    change 2 ≤ F.card
    exact (Finset.card_pair hne).ge.trans (Finset.card_le_card hpair)

  have incidence (X B : Finset ℝ²) :
      (∑ L ∈ carriers B, onLine X L) = ∑ p ∈ X, degree B p :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (L : AffineSubspace ℝ ℝ²) (p : ℝ²) => p ∈ L)

  have accounting {T B : Finset ℝ²} (h5 : NonCollinearFor 5 (T : Set ℝ²))
      (hBT : B ⊆ T) (hrec : Reconstructed T B) :
      B.card * (B.card - 1) =
        2 * (T \ B).card +
        5 * ((carriers B).filter fun L => onLine B L = 3).card +
        12 * ((carriers B).filter fun L => onLine B L = 4).card +
        (∑ L ∈ carriers B, (4 - onLine B L - onLine (T \ B) L)) +
        (∑ p ∈ T \ B, (degree B p - 2)) := by
    let X := T \ B
    let F := carriers B
    have hlocal (L) (hL : L ∈ F) :
        onLine B L * (onLine B L - 1) =
          onLine X L + (if onLine B L = 3 then 5 else 0) +
          (if onLine B L = 4 then 12 else 0) + (4 - onLine B L - onLine X L) := by
      obtain ⟨hl,hu⟩ := capacity h5 hBT hL
      change onLine B L + onLine X L ≤ 4 at hu
      have hg : onLine B L = 2 ∨ onLine B L = 3 ∨ onLine B L = 4 := by omega
      rcases hg with hg | hg | hg <;> simp [hg] at hu ⊢ <;> omega
    have hds : (∑ p ∈ X, degree B p) = 2 * X.card + ∑ p ∈ X, (degree B p - 2) := by
      calc
        _ = ∑ p ∈ X, (2 + (degree B p - 2)) := Finset.sum_congr rfl fun p hp => by
          have := degree_two hrec (show p ∈ T \ B from hp)
          omega
        _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]
    rw [← pair_count B]
    change (∑ L ∈ F, onLine B L * (onLine B L - 1)) = _
    rw [Finset.sum_congr rfl hlocal]
    simp only [Finset.sum_add_distrib]
    have h3 : (∑ L ∈ F, (if onLine B L = 3 then 5 else 0 : ℕ)) =
        5 * (F.filter fun L => onLine B L = 3).card := by
      rw [← Finset.sum_filter]; simp [Nat.mul_comm]
    have h4 : (∑ L ∈ F, (if onLine B L = 4 then 12 else 0 : ℕ)) =
        12 * (F.filter fun L => onLine B L = 4).card := by
      rw [← Finset.sum_filter]; simp [Nat.mul_comm]
    rw [h3, h4, show (∑ L ∈ F, onLine X L) = ∑ p ∈ X, degree B p from incidence X B, hds]
    dsimp only [X,F]
    omega
  exact ⟨accounting h5 hBT hrec,fun _ hL => capacity h5 hBT hL,fun _ hp => degree_two hrec hp⟩

set_option maxHeartbeats 3000000 in
/-- The exterior points of irregular reconstruction, their first neighborhood,
and the degrees of all other exterior points. -/
theorem secant_data {T B : Finset ℝ²} (h5 : NonCollinearFor 5 (T : Set ℝ²))
    (hBT : B ⊆ T)
    (hrec : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
    :
    let X : Finset ℝ² := T \ B
    let K : Finset (AffineSubspace ℝ ℝ²) := B.offDiag.image fun z => line[ℝ,z.1,z.2]
    let regular : ℝ² → Prop := fun p => (K.filter fun L => p ∈ L).card = 2 ∧
      ∀ L ∈ K, p ∈ L → (X.filter fun q => q ∈ L).card = 2
    let E : Finset ℝ² := X.filter fun p : ℝ² => ¬ regular p
    let adjacent : ℝ² → ℝ² → Prop := fun p q => p ≠ q ∧ ∃ L ∈ K, p ∈ L ∧ q ∈ L
    let expand := fun S : Finset ℝ² =>
      S ∪ (X.filter fun q => ∃ p ∈ S, adjacent p q)
    let d := B.card*(B.card-1) - 2*X.card
    E.card ≤ d ∧ (expand E).card ≤ E.card+3*d ∧
      ∀ p ∈ X, p ∉ E → (X.filter (adjacent p)).card ≤ 2 := by
  let carriers (B : Finset ℝ²) := B.offDiag.image fun z => line[ℝ, z.1, z.2]
  let onLine (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) := (S.filter fun p => p ∈ L).card
  let degree (B : Finset ℝ²) (p : ℝ²) := ((carriers B).filter fun L => p ∈ L).card
  let Regular (T B : Finset ℝ²) (p : ℝ²) : Prop :=
    degree B p = 2 ∧ ∀ L ∈ carriers B, p ∈ L → onLine (T \ B) L = 2
  let faults (T B : Finset ℝ²) := (T \ B).filter fun p => ¬ Regular T B p
  let Adjacent (B : Finset ℝ²) (p q : ℝ²) : Prop :=
    p ≠ q ∧ ∃ L ∈ carriers B, p ∈ L ∧ q ∈ L
  let expand (T B S : Finset ℝ²) := S ∪ ((T \ B).filter fun q => ∃ p ∈ S, Adjacent B p q)
  let affected (T B : Finset ℝ²) := expand T B (faults T B)
  let defect (T B : Finset ℝ²) := B.card * (B.card-1) - 2*(T \ B).card
  obtain ⟨hid,cap,low⟩ := anchor_accounting h5 hBT hrec
  have accounting : B.card*(B.card-1) =
      2*(T \ B).card + 5*((carriers B).filter fun L => onLine B L = 3).card +
      12*((carriers B).filter fun L => onLine B L = 4).card +
      (∑ L ∈ carriers B, (4-onLine B L-onLine (T \ B) L)) +
      (∑ p ∈ T \ B, (degree B p-2)) := hid
  have capacity {L} (hL : L ∈ carriers B) :
      2 ≤ onLine B L ∧ onLine B L + onLine (T \ B) L ≤ 4 := cap L hL
  have degree_two {p} (hp : p ∈ T \ B) : 2 ≤ degree B p := low p hp

  have fault_bound : (faults T B).card ≤ defect T B := by
    let X := T \ B
    let F := carriers B
    let H := X.filter fun p => 2 < degree B p
    let J := F.filter fun L => onLine X L ≠ 2
    let P := J.biUnion fun L => X.filter fun p => p ∈ L
    have cover : faults T B ⊆ H ∪ P := by
      intro p hp
      obtain ⟨hpX, hn⟩ := Finset.mem_filter.mp hp
      change ¬ Regular T B p at hn
      by_cases hh : 2 < degree B p
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpX, hh⟩)
      · have h2 := degree_two hpX
        have he : degree B p = 2 := by omega
        have badL : ∃ L ∈ F, p ∈ L ∧ onLine X L ≠ 2 := by
          by_contra! hc
          exact hn ⟨he,hc⟩
        obtain ⟨L,hL,hpL,hj⟩ := badL
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨L,Finset.mem_filter.mpr ⟨hL,hj⟩,Finset.mem_filter.mpr ⟨hpX,hpL⟩⟩)
    have hH : H.card ≤ ∑ p ∈ X, (degree B p - 2) := calc
      _ = ∑ _ ∈ H, 1 := by simp
      _ ≤ ∑ p ∈ H, (degree B p - 2) := Finset.sum_le_sum fun p hp => by
        have hh := (Finset.mem_filter.mp hp).2
        change 2 < degree B p at hh
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
    let cost := fun L => (if onLine B L = 3 then 5 else 0) +
      (if onLine B L = 4 then 12 else 0) + (4 - onLine B L - onLine X L)
    have hP : P.card ≤ ∑ L ∈ F, cost L := calc
      _ ≤ ∑ L ∈ J, onLine X L := Finset.card_biUnion_le
      _ ≤ ∑ L ∈ J, cost L := Finset.sum_le_sum fun L hL => by
        obtain ⟨hLF,hj⟩ := Finset.mem_filter.mp hL
        change onLine X L ≠ 2 at hj
        obtain ⟨hl,hu⟩ := capacity hLF
        change onLine B L + onLine X L ≤ 4 at hu
        dsimp only [cost]
        split_ifs <;> omega
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
    have costs : (∑ L ∈ F, cost L) =
        5 * (F.filter fun L => onLine B L = 3).card +
        12 * (F.filter fun L => onLine B L = 4).card +
        ∑ L ∈ F, (4 - onLine B L - onLine X L) := by
      simp only [cost, Finset.sum_add_distrib]
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      simp [Nat.mul_comm]
    have total := accounting
    have hc := (Finset.card_le_card cover).trans (Finset.card_union_le H P)
    rw [costs] at hP
    dsimp only [X,F] at hP hH
    unfold defect
    omega

  have adjacency_bound {p : ℝ²} (hp : p ∈ T \ B) :
      ((T \ B).filter fun q => Adjacent B p q).card ≤ degree B p := by
    let X := T \ B
    let K := (carriers B).filter fun L => p ∈ L
    let others := fun L : AffineSubspace ℝ ℝ² => (X.filter fun q => q ∈ L).erase p
    have hsub : (X.filter fun q => Adjacent B p q) ⊆ K.biUnion others := by
      intro q hq
      obtain ⟨hqX,hne,L,hLF,hpL,hqL⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_biUnion.mpr ⟨L,Finset.mem_filter.mpr ⟨hLF,hpL⟩,
        Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_filter.mpr ⟨hqX,hqL⟩⟩⟩
    calc
      _ ≤ (K.biUnion others).card := Finset.card_le_card hsub
      _ ≤ ∑ L ∈ K, (others L).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ K, 1 := Finset.sum_le_sum fun L hL => by
        obtain ⟨hLF,hpL⟩ := Finset.mem_filter.mp hL
        obtain ⟨hl,hu⟩ := capacity hLF
        change onLine B L + onLine X L ≤ 4 at hu
        change ((X.filter fun q => q ∈ L).erase p).card ≤ 1
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp,hpL⟩)]
        change onLine X L - 1 ≤ 1
        omega
      _ = _ := by simp [degree,K]

  have affected_bound : (affected T B).card ≤ (faults T B).card + 3 * defect T B := by
    let X := T \ B
    let E := faults T B
    have hsub : E ⊆ X := Finset.filter_subset ..
    let N := X.filter fun q => ∃ p ∈ E, Adjacent B p q
    have cover : N ⊆ E.biUnion (fun p => X.filter fun q => Adjacent B p q) := by
      intro q hq
      obtain ⟨hqX,p,hp,hpq⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hqX,hpq⟩⟩
    have hN : N.card ≤ ∑ p ∈ E, degree B p :=
      (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun p hp => adjacency_bound (hsub hp)))
    have degrees : (∑ p ∈ E, degree B p) = 2 * E.card + ∑ p ∈ E, (degree B p - 2) := calc
      _ = ∑ p ∈ E, (2 + (degree B p - 2)) := Finset.sum_congr rfl fun p hp => by
        have := degree_two (hsub hp)
        omega
      _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]
    have excess : (∑ p ∈ E, (degree B p - 2)) ≤ ∑ p ∈ X, (degree B p - 2) :=
      Finset.sum_le_sum_of_subset hsub
    have total := accounting
    have he : E.card ≤ defect T B := fault_bound
    change (E ∪ N).card ≤ E.card + 3 * defect T B
    have hu := Finset.card_union_le E N
    dsimp only [X] at excess
    unfold defect at *
    omega
  refine ⟨fault_bound,affected_bound,?_⟩
  intro p hp hx
  change p ∉ faults T B at hx
  have good : Regular T B p := by
    by_contra h
    exact hx (Finset.mem_filter.mpr ⟨hp,h⟩)
  exact (adjacency_bound hp).trans good.1.le

set_option maxHeartbeats 1800000 in
/-- Outside the exceptional set every vertex has degree at most two. Each
distance layer after the first then injects into the preceding layer by
counting outward incidences. -/
theorem linear_growth {α : Type*} [DecidableEq α] (X E : Finset α) (R : α → α → Prop)
    [∀ a b, Decidable (R a b)] (d r : ℕ)
    (sub : E ⊆ X) (symm : ∀ {a b}, R a b → R b a)
    (size : E.card ≤ d)
    (first : (E ∪ (X.filter fun q => ∃ p ∈ E, R p q)).card ≤ E.card + 3*d)
    (outside : ∀ p ∈ X, p ∉ E → (X.filter (R p)).card ≤ 2) :
    let expand := fun S : Finset α => S ∪ (X.filter fun q => ∃ p ∈ S, R p q)
    let Y := Nat.rec (motive := fun _ => Finset α) E (fun _ S => expand S) r
    Y ⊆ X ∧ Y.card ≤ (1+3*r)*d := by
  let expand := fun S : Finset α => S ∪ (X.filter fun q => ∃ p ∈ S, R p q)
  let B (k : ℕ) := Nat.rec (motive := fun _ => Finset α) E (fun _ S => expand S) k
  let A (k : ℕ) := B (k+1) \ B k
  have next (k) : B k ⊆ B (k+1) := Finset.subset_union_left
  have eball (k) : E ⊆ B k := by
    induction k with
    | zero => exact Finset.Subset.rfl
    | succ k ih => exact ih.trans (next k)
  have inX (k) : B k ⊆ X := by
    induction k with
    | zero => exact sub
    | succ k ih => exact Finset.union_subset ih (Finset.filter_subset ..)
  have layer_in (k : ℕ) (q : α) (hq : q ∈ A k) : q ∈ B (k+1) :=
    (Finset.mem_sdiff.mp (show q ∈ B (k+1) \ B k from hq)).1
  have layer_out (k : ℕ) (q : α) (hq : q ∈ A k) : q ∉ B k :=
    (Finset.mem_sdiff.mp (show q ∈ B (k+1) \ B k from hq)).2
  have pred (k : ℕ) (q : α) (hq : q ∈ A k) : ∃ p ∈ B k, R p q := by
    have hi : q ∈ expand (B k) := layer_in k q hq
    exact (Finset.mem_filter.mp ((Finset.mem_union.mp hi).resolve_left (layer_out k q hq))).2
  have step (k : ℕ) {p q : α} (hp : p ∈ B k) (hq : q ∈ X) (h : R p q) : q ∈ B (k+1) :=
    Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq,p,hp,h⟩)
  have decreasing (k) : (A (k+1)).card ≤ (A k).card := by
    let C := A (k+1)
    let children := fun p => C.filter (R p)
    have hCX : C ⊆ X := Finset.sdiff_subset.trans (inX (k+2))
    have cover : C ⊆ (A k).biUnion children := by
      intro q hq
      obtain ⟨p,hp,hpq⟩ := pred (k+1) q hq
      have hout := layer_out (k+1) q hq
      have hpout : p ∉ B k := fun h => hout (step k h (hCX hq) hpq)
      exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_sdiff.mpr ⟨hp,hpout⟩,
        Finset.mem_filter.mpr ⟨hq,hpq⟩⟩
    have one (p) (hp : p ∈ A k) : (children p).card ≤ 1 := by
      have hpX : p ∈ X := inX (k+1) (layer_in k p hp)
      have hpE : p ∉ E := fun h => layer_out k p hp (eball k h)
      obtain ⟨a,ha,hap⟩ := pred k p hp
      let near := X.filter (R p)
      have hnear : a ∈ near := Finset.mem_filter.mpr ⟨inX k ha,symm hap⟩
      have restr : children p ⊆ near.erase a := by
        intro q hq
        obtain ⟨hqC,hrq⟩ := Finset.mem_filter.mp hq
        have hqout := layer_out (k+1) q hqC
        exact Finset.mem_erase.mpr ⟨fun eq => hqout (eq ▸ next k ha),
          Finset.mem_filter.mpr ⟨hCX hqC,hrq⟩⟩
      have bound : near.card ≤ 2 := outside p hpX hpE
      have hc := Finset.card_le_card restr
      rw [Finset.card_erase_of_mem hnear] at hc
      omega
    calc
      _ ≤ ((A k).biUnion children).card := Finset.card_le_card cover
      _ ≤ ∑ p ∈ A k, (children p).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ A k, 1 := Finset.sum_le_sum one
      _ = _ := by simp
  have add (k) : (A k).card + (B k).card = (B (k+1)).card :=
    Finset.card_sdiff_add_card_eq_card (next k)
  have width (k) : (A k).card ≤ 3*d := by
    induction k with
    | zero =>
      have eq := add 0
      change (A 0).card + E.card = (E ∪ (X.filter fun q => ∃ p ∈ E, R p q)).card at eq
      omega
    | succ k ih => exact (decreasing k).trans ih
  refine ⟨inX r, ?_⟩
  change (B r).card ≤ _
  induction r with
  | zero => simpa [B] using size
  | succ r ih =>
    calc
      _ = (A r).card + (B r).card := (add r).symm
      _ ≤ 3*d + (1+3*r)*d := Nat.add_le_add (width r) ih
      _ = _ := by ring

/-- The radius-r set consists of exterior points. Its first layer has
at most three times the defect and each subsequent layer is no larger. -/
theorem neighborhood_bound {T B : Finset ℝ²} (h5 : NonCollinearFor 5 (T : Set ℝ²))
    (hBT : B ⊆ T)
    (hrec : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
    (r : ℕ) :
    let X : Finset ℝ² := T \ B
    let K : Finset (AffineSubspace ℝ ℝ²) := B.offDiag.image fun z => line[ℝ,z.1,z.2]
    let regular : ℝ² → Prop := fun p => (K.filter fun L => p ∈ L).card = 2 ∧
      ∀ L ∈ K, p ∈ L → (X.filter fun q => q ∈ L).card = 2
    let E : Finset ℝ² := X.filter fun p : ℝ² => ¬ regular p
    let adjacent : ℝ² → ℝ² → Prop := fun p q => p ≠ q ∧ ∃ L ∈ K, p ∈ L ∧ q ∈ L
    let expand := fun S : Finset ℝ² =>
      S ∪ (X.filter fun q => ∃ p ∈ S, adjacent p q)
    let Y := Nat.rec (motive := fun _ => Finset ℝ²) E (fun _ S => expand S) r
    Y ⊆ X ∧ Y.card ≤ (1+3*r)*(B.card*(B.card-1) - 2*X.card) := by
  let X : Finset ℝ² := T \ B
  let K : Finset (AffineSubspace ℝ ℝ²) := B.offDiag.image fun z => line[ℝ,z.1,z.2]
  let regular : ℝ² → Prop := fun p => (K.filter fun L => p ∈ L).card = 2 ∧
    ∀ L ∈ K, p ∈ L → (X.filter fun q => q ∈ L).card = 2
  let E : Finset ℝ² := X.filter fun p : ℝ² => ¬ regular p
  let adjacent : ℝ² → ℝ² → Prop := fun p q => p ≠ q ∧ ∃ L ∈ K, p ∈ L ∧ q ∈ L
  let expand := fun S : Finset ℝ² =>
    S ∪ (X.filter fun q => ∃ p ∈ S, adjacent p q)
  have hE : E ⊆ X := Finset.filter_subset ..
  have symmetric : ∀ {a b}, adjacent a b → adjacent b a := by
    rintro a b ⟨hn,L,hL,ha,hb⟩
    exact ⟨hn.symm,L,hL,hb,ha⟩
  obtain ⟨hsize,hfirst,hd⟩ := secant_data h5 hBT hrec
  exact linear_growth X E adjacent _ r hE symmetric hsize hfirst hd

-- Pencil bound as in the sibling R3.H2.R9, originating in R1.
private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

/-- Distinct lines through p use disjoint triples among the other points. -/
private lemma pencil_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p : ℝ²} (hp : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    exact hne ((line_through (hA L hLA) hpL (Finset.mem_filter.mp hqL').2 hqp.symm).symm.trans
      (line_through (hA M hMA) hpM (Finset.mem_filter.mp hqM').2 hqp.symm))
  have hcard (L) (hL : L ∈ pencil) : (others L).card = 3 := by
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), four_points (hA L hLA)]
  have hsub : pencil.biUnion others ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hmem).1⟩
  calc
    3 * pencil.card = ∑ L ∈ pencil, (others L).card := by
      simp [Finset.sum_congr rfl hcard, mul_comm]
    _ = (pencil.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hp


/-- A four-point line meeting Y can be charged to one of its points in Y.
Each such point lies on at most (|X|−1)/3 of the four-point lines. -/
theorem touched_lines {X Y : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hY : Y ⊆ X) (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (X : Set ℝ²))
    (meet : ∀ L ∈ A, ∃ p ∈ Y, p ∈ L) :
    3*A.card ≤ Y.card*(X.card-1) := by
  have hc : A.card ≤ ∑ p ∈ Y, (A.filter fun L => p ∈ L).card := calc
    _ = ∑ _ ∈ A, 1 := by simp
    _ ≤ ∑ L ∈ A, (Y.filter fun p => p ∈ L).card := Finset.sum_le_sum fun L hL => by
      obtain ⟨p,hp,hpL⟩ := meet L hL
      exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp,hpL⟩⟩
    _ = _ := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (L : AffineSubspace ℝ ℝ²) (p : ℝ²) => p ∈ L)
  calc
    _ ≤ 3 * ∑ p ∈ Y, (A.filter fun L => p ∈ L).card := Nat.mul_le_mul_left _ hc
    _ = ∑ p ∈ Y, 3*(A.filter fun L => p ∈ L).card := Finset.mul_sum ..
    _ ≤ ∑ _ ∈ Y, (X.card-1) := Finset.sum_le_sum fun p hp => pencil_bound hA (hY hp)
    _ = _ := by simp

/-- Sparsity when every line avoids all irregular exterior points to secant distance s. -/
def H1 : Prop :=
  ∀ s : ℕ, 4 ≤ s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ 4 * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
        ∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      T.card ^ 2 ≤ 8 * s * (linesWithPointsFor 2 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard →
      3 * T.card ^ 2 ≤ s * ((T \ B).card * ((T \ B).card - 1)) →
      let X : Finset ℝ² := T \ B
      let K : Finset (AffineSubspace ℝ ℝ²) := B.offDiag.image fun z => line[ℝ,z.1,z.2]
      let regular : ℝ² → Prop := fun p => (K.filter fun L => p ∈ L).card = 2 ∧
        ∀ L ∈ K, p ∈ L → (X.filter fun q => q ∈ L).card = 2
      let E : Finset ℝ² := X.filter fun p : ℝ² => ¬ regular p
      let adjacent : ℝ² → ℝ² → Prop := fun p q => p ≠ q ∧ ∃ L ∈ K, p ∈ L ∧ q ∈ L
      let expand := fun S : Finset ℝ² =>
        S ∪ (X.filter fun q => ∃ p ∈ S, adjacent p q)
      let Y := Nat.rec (motive := fun _ => Finset ℝ²) E (fun _ S => expand S) s
      (∀ L ∈ A, ∀ p ∈ Y, p ∉ L) →
      8 * s * A.card < T.card ^ 2

/-- Sparsity for lines supported near irregular points, at a positive defect density. -/
def H2 : Prop :=
  ∀ s : ℕ, 4 ≤ s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ 4 * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
        ∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      T.card ^ 2 ≤ 8 * s * (linesWithPointsFor 2 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard →
      3 * T.card ^ 2 ≤ s * ((T \ B).card * ((T \ B).card - 1)) →
      let X : Finset ℝ² := T \ B
      let K : Finset (AffineSubspace ℝ ℝ²) := B.offDiag.image fun z => line[ℝ,z.1,z.2]
      let regular : ℝ² → Prop := fun p => (K.filter fun L => p ∈ L).card = 2 ∧
        ∀ L ∈ K, p ∈ L → (X.filter fun q => q ∈ L).card = 2
      let E : Finset ℝ² := X.filter fun p : ℝ² => ¬ regular p
      let adjacent : ℝ² → ℝ² → Prop := fun p q => p ≠ q ∧ ∃ L ∈ K, p ∈ L ∧ q ∈ L
      let expand := fun S : Finset ℝ² =>
        S ∪ (X.filter fun q => ∃ p ∈ S, adjacent p q)
      let Y := Nat.rec (motive := fun _ => Finset ℝ²) E (fun _ S => expand S) s
      (∀ L ∈ A, ∃ p ∈ Y, p ∈ L) →
      3 * T.card ^ 2 ≤ 8 * s * (1 + 3*s) * (B.card*(B.card-1) - 2*X.card) * (X.card - 1) →
      8 * s * A.card < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R1.H1 := by
  intro clean near s _ hs
  obtain ⟨N₁,h₁⟩ := clean s hs
  obtain ⟨N₂,h₂⟩ := near s hs
  refine ⟨max N₁ N₂, ?_⟩
  intro T B hsize h5 hBT budget recn hered A adm ordinary pairs
  let X : Finset ℝ² := T \ B
  let K : Finset (AffineSubspace ℝ ℝ²) := B.offDiag.image fun z => line[ℝ,z.1,z.2]
  let regular : ℝ² → Prop := fun p => (K.filter fun L => p ∈ L).card = 2 ∧
    ∀ L ∈ K, p ∈ L → (X.filter fun q => q ∈ L).card = 2
  let E : Finset ℝ² := X.filter fun p : ℝ² => ¬ regular p
  let adjacent : ℝ² → ℝ² → Prop := fun p q => p ≠ q ∧ ∃ L ∈ K, p ∈ L ∧ q ∈ L
  let expand := fun S : Finset ℝ² =>
    S ∪ (X.filter fun q => ∃ p ∈ S, adjacent p q)
  let Y := Nat.rec (motive := fun _ => Finset ℝ²) E (fun _ S => expand S) s
  let delta := B.card*(B.card-1) - 2*X.card
  let meets := fun L : AffineSubspace ℝ ℝ² => ∃ p ∈ Y, p ∈ L
  let D := A.filter meets
  let G := A.filter fun L => ¬ meets L
  have nd : N₂ ≤ T.card := (le_max_right _ _).trans hsize
  have ng : N₁ ≤ T.card := (le_max_left _ _).trans hsize
  have hD : D ⊆ A := Finset.filter_subset ..
  have hG : G ⊆ A := Finset.filter_subset ..
  have hmeet : ∀ L ∈ D, ∃ p ∈ Y, p ∈ L := fun _ h => (Finset.mem_filter.mp h).2
  have hclean : ∀ L ∈ G, ∀ p ∈ Y, p ∉ L :=
    fun _ h p hp hL => (Finset.mem_filter.mp h).2 ⟨p,hp,hL⟩
  have hpart : D.card + G.card = A.card := Finset.card_filter_add_card_filter_not ..
  by_contra! dense
  by_cases hd : T.card ^ 2 ≤ 8 * s * D.card
  · obtain ⟨hYX,hY⟩ := neighborhood_bound h5 hBT recn s
    have lineBound := touched_lines (show Y ⊆ X from hYX) (fun L h => (adm L (hD h)).1) hmeet
    have hl : 3 * T.card ^ 2 ≤ 8 * s * (1 + 3*s) * delta * (X.card - 1) := calc
      _ ≤ 8*s*(3*D.card) := by nlinarith only [Nat.mul_le_mul_left 3 hd]
      _ ≤ 8*s*(Y.card*(X.card-1)) := Nat.mul_le_mul_left _ lineBound
      _ ≤ 8*s*(((1+3*s)*delta)*(X.card-1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hY)
      _ = _ := by ring
    exact (h₂ T B nd h5 hBT budget recn hered D (fun L h => adm L (hD h)) ordinary pairs hmeet hl).not_ge hd
  · have hg := h₁ T B ng h5 hBT budget recn hered G (fun L h => adm L (hG h)) ordinary pairs hclean
    have hscaled := congrArg (fun v : ℕ => 8*s*v) hpart
    nlinarith only [hd,hg,hscaled,dense]

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R1_H1_R1
