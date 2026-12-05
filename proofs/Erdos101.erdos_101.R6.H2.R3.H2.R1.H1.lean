import OMAReductions.R_Erdos101_erdos_101_R6_H2_R3_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R6.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R6.H2.R3.H2.R1

/-! Take the members of `Q` incident to a point of `B`. Each point of `B` is incident to at least `c |A|` of
them and each member is incident to at most four points of `B`, so there are at least `c ^ 2 |A| ^ 2 / 4`.
Then prune: while some point of `A` is incident to fewer than `(c ^ 2 / 8) |A|` of the remaining members (and
to at least one), delete the members incident to it. Each point is used at most once, so fewer than
`(c ^ 2 / 8) |A| ^ 2` members are deleted. `A'` is the set of points still incident to a member. A surviving
member keeps its four points. The size of `A'` comes from `dual_pair_packing` of this reduction. -/

namespace OMA.W9E101CoreI

/-- Pruning by a degree threshold `d`: lines through low-degree points are deleted, each point once. -/
theorem prune {α β : Type} (inc : α → β → Prop) [∀ p, DecidablePred (inc p)] (d : ℝ) (hd : 0 ≤ d) :
    ∀ (n : ℕ) (S : Finset α), S.card ≤ n → ∀ A : Finset β,
      ∃ C ⊆ A, (A.card : ℝ) - d * (S.card : ℝ) ≤ (C.card : ℝ) ∧
        ∀ p ∈ S, 0 < (C.filter (fun L => inc p L)).card →
          d ≤ ((C.filter (fun L => inc p L)).card : ℝ) := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS A
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    refine ⟨A, Finset.Subset.refl A, ?_, ?_⟩
    · rw [hS0]
      simp
    · intro p hp
      rw [hS0] at hp
      simp at hp
  | succ n ih =>
    intro S hS A
    by_cases hbad : ∃ p ∈ S, 0 < (A.filter (fun L => inc p L)).card ∧
        ((A.filter (fun L => inc p L)).card : ℝ) < d
    · obtain ⟨p, hpS, _, hlt⟩ := hbad
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hpS⟩
      have hcardS : (S.erase p).card ≤ n := by
        rw [Finset.card_erase_of_mem hpS]
        omega
      obtain ⟨C, hCA, hCcard, hCdeg⟩ :=
        ih (S.erase p) hcardS (A.filter (fun L => ¬ inc p L))
      refine ⟨C, hCA.trans (Finset.filter_subset _ _), ?_, ?_⟩
      · have hsplit : (A.filter (fun L => inc p L)).card
            + (A.filter (fun L => ¬ inc p L)).card = A.card := by
          first
            | exact Finset.card_filter_add_card_filter_not _
            | exact Finset.filter_card_add_filter_neg_card_eq_card _
        have hsplitR : ((A.filter (fun L => inc p L)).card : ℝ)
            + ((A.filter (fun L => ¬ inc p L)).card : ℝ) = (A.card : ℝ) := by
          exact_mod_cast hsplit
        have hSc : ((S.erase p).card : ℝ) = (S.card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hpS, Nat.cast_sub hSpos, Nat.cast_one]
        rw [hSc] at hCcard
        nlinarith
      · intro q hqS hq
        by_cases hqp : q = p
        · exfalso
          rw [hqp] at hq
          obtain ⟨L, hL⟩ := Finset.card_pos.mp hq
          have hL' := Finset.mem_filter.mp hL
          exact (Finset.mem_filter.mp (hCA hL'.1)).2 hL'.2
        · exact hCdeg q (Finset.mem_erase.mpr ⟨hqp, hqS⟩) hq
    · refine ⟨A, Finset.Subset.refl A, ?_, ?_⟩
      · have h0 : 0 ≤ d * (S.card : ℝ) := mul_nonneg hd (Nat.cast_nonneg _)
        linarith
      · intro p hp hpos
        by_contra hlt
        exact hbad ⟨p, hp, hpos, not_le.mp hlt⟩

/-- The same pruning, stated without a fixed decidability instance for the degree. -/
theorem prune2 {α β : Type} (inc : α → β → Prop) (d : ℝ) (hd : 0 ≤ d)
    (S : Finset α) (A : Finset β) :
    ∃ C ⊆ A, (A.card : ℝ) - d * (S.card : ℝ) ≤ (C.card : ℝ) ∧
      ∀ p ∈ S, ∀ F : Finset β, (∀ L, L ∈ F ↔ L ∈ C ∧ inc p L) → 0 < F.card →
        d ≤ (F.card : ℝ) := by
  classical
  obtain ⟨C, hCA, hCcard, hCdeg⟩ := prune inc d hd S.card S le_rfl A
  refine ⟨C, hCA, hCcard, ?_⟩
  intro p hp F hF hpos
  have hFe : F = C.filter (fun L => inc p L) := by
    ext L
    rw [hF L, Finset.mem_filter]
  rw [hFe] at hpos ⊢
  exact hCdeg p hp hpos

end OMA.W9E101CoreI

open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R3_H2_R1.H1 := by
  delta OMA.R_Erdos101_erdos_101_R6_H2_R3_H2_R1.H1
  intro inc c hc _ A Q B hBA hQ4s hBcard hdegs
  classical
  have hQ4 : ∀ q ∈ Q, (A.filter (fun a : ℝ² => q 1 = a 0 * q 0 - a 1)).card = 4 := by
    intro q hq
    have h := hQ4s q hq
    convert h
  have hdeg : ∀ b ∈ B, c * (A.card : ℝ)
      ≤ ((Q.filter (fun q : ℝ² => q 1 = b 0 * q 0 - b 1)).card : ℝ) := by
    intro b hb
    have h := hdegs b hb
    convert h
  obtain ⟨Q0, hQ0⟩ : ∃ Q0 : Finset ℝ²,
      Q0 = Q.filter (fun q => ∃ b ∈ B, q 1 = b 0 * q 0 - b 1) := ⟨_, rfl⟩
  have hQ0Q : Q0 ⊆ Q := by
    rw [hQ0]
    exact Finset.filter_subset _ _
  -- many members
  have hinc : c ^ 2 * (A.card : ℝ) ^ 2 ≤ 4 * (Q0.card : ℝ) := by
    have h1 : ∀ b ∈ B, (Q.filter (fun q : ℝ² => q 1 = b 0 * q 0 - b 1)).card
        ≤ (Q0.filter (fun q : ℝ² => q 1 = b 0 * q 0 - b 1)).card := by
      intro b hb
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hqQ, hqb⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr ⟨?_, hqb⟩
      rw [hQ0]
      exact Finset.mem_filter.mpr ⟨hqQ, b, hb, hqb⟩
    have hcount : (∑ b ∈ B, (Q0.filter (fun q : ℝ² => q 1 = b 0 * q 0 - b 1)).card)
        = ∑ q ∈ Q0, (B.filter (fun b : ℝ² => q 1 = b 0 * q 0 - b 1)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have h2 : ∀ q ∈ Q0, (B.filter (fun b : ℝ² => q 1 = b 0 * q 0 - b 1)).card ≤ 4 := by
      intro q hq
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hBA)).trans
        (hQ4 q (hQ0Q hq)).le
    have h3 : ∑ b ∈ B, (Q.filter (fun q : ℝ² => q 1 = b 0 * q 0 - b 1)).card
        ≤ Q0.card * 4 := by
      calc ∑ b ∈ B, (Q.filter (fun q : ℝ² => q 1 = b 0 * q 0 - b 1)).card
          ≤ ∑ b ∈ B, (Q0.filter (fun q : ℝ² => q 1 = b 0 * q 0 - b 1)).card :=
            Finset.sum_le_sum h1
        _ = ∑ q ∈ Q0, (B.filter (fun b : ℝ² => q 1 = b 0 * q 0 - b 1)).card := hcount
        _ ≤ ∑ _q ∈ Q0, 4 := Finset.sum_le_sum h2
        _ = Q0.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
    have h4 : (B.card : ℝ) * (c * (A.card : ℝ))
        ≤ ∑ b ∈ B, ((Q.filter (fun q : ℝ² => q 1 = b 0 * q 0 - b 1)).card : ℝ) := by
      calc (B.card : ℝ) * (c * (A.card : ℝ)) = ∑ _b ∈ B, (c * (A.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ B, ((Q.filter (fun q : ℝ² => q 1 = b 0 * q 0 - b 1)).card : ℝ) :=
            Finset.sum_le_sum hdeg
    have h5 : (∑ b ∈ B, ((Q.filter (fun q : ℝ² => q 1 = b 0 * q 0 - b 1)).card : ℝ))
        ≤ (Q0.card : ℝ) * 4 := by
      exact_mod_cast h3
    have hV0 : (0 : ℝ) ≤ c * (A.card : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg _)
    have h6 : c * (A.card : ℝ) * (c * (A.card : ℝ)) ≤ (B.card : ℝ) * (c * (A.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hBcard hV0
    nlinarith
  -- prune
  have hd : (0 : ℝ) ≤ (c ^ 2 / 8) * (A.card : ℝ) := by positivity
  obtain ⟨C, hCQ0, hCcard, hCdeg⟩ := OMA.W9E101CoreI.prune2
    (fun (a q : ℝ²) => q 1 = a 0 * q 0 - a 1)
    ((c ^ 2 / 8) * (A.card : ℝ)) hd A Q0
  obtain ⟨A', hA'⟩ : ∃ A' : Finset ℝ²,
      A' = A.filter (fun a => ∃ q ∈ C, q 1 = a 0 * q 0 - a 1) := ⟨_, rfl⟩
  have hA'A : A' ⊆ A := by
    rw [hA']
    exact Finset.filter_subset _ _
  have hC4 : ∀ q ∈ C, (A'.filter (fun a : ℝ² => q 1 = a 0 * q 0 - a 1)).card = 4 := by
    intro q hq
    have heq : A'.filter (fun a : ℝ² => q 1 = a 0 * q 0 - a 1)
        = A.filter (fun a : ℝ² => q 1 = a 0 * q 0 - a 1) := by
      ext a
      rw [Finset.mem_filter, Finset.mem_filter, hA', Finset.mem_filter]
      constructor
      · rintro ⟨⟨ha, _⟩, hinc⟩
        exact ⟨ha, hinc⟩
      · rintro ⟨ha, hinc⟩
        exact ⟨⟨ha, q, hq, hinc⟩, hinc⟩
    rw [heq]
    exact hQ4 q (hQ0Q (hCQ0 hq))
  have hCbig : (c ^ 2 / 8) * (A.card : ℝ) ^ 2 ≤ (C.card : ℝ) := by
    nlinarith
  have hpb : 12 * C.card ≤ A'.card * A'.card :=
    (OMA.R_Erdos101_erdos_101_R6_H2_R3_H2_R1.dual_pair_packing hC4).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hpbR : (12 : ℝ) * (C.card : ℝ) ≤ (A'.card : ℝ) * (A'.card : ℝ) := by
    exact_mod_cast hpb
  refine ⟨A', C, hA'A, hCQ0.trans hQ0Q, ?_, hCbig, ?_, ?_⟩
  · intro q hq
    have h := hC4 q hq
    convert h
  · nlinarith
  · intro a ha
    rw [hA'] at ha
    obtain ⟨haA, q, hq, hinc⟩ := Finset.mem_filter.mp ha
    refine hCdeg a haA _ (fun L => Finset.mem_filter) ?_
    exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hinc⟩⟩
