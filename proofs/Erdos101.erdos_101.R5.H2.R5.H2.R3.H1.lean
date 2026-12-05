import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R5.H2.R5.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R5.H2.R3

/-! Take all four-point lines of `V` through the points of `W'`. Each point of `W'` lies on at least
`D ≥ η |V|` of them and each line holds at most four points of `W'`, so there are at least
`c η |V| ^ 2 / 4` lines. Then prune: while some point lies on fewer than `(c η / 8) |V|` of the remaining
lines (and on at least one), delete the lines through it. Each point is used at most once, so fewer than
`(c η / 8) |V| ^ 2` lines are deleted. `V'` is the set of points still on a line. A surviving line keeps its
four points, so it is a four-point line of `V'`. The size of `V'` comes from the pair-counting bound
`12 |L'| ≤ |V'| (|V'| - 1)` of the merged reduction `Erdos101.erdos_101.R5`
(`four_points`, `line_mem_four_of_subset`, `pair_bound` are its lemmas). -/

namespace OMA.W9E101CoreF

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

end OMA.W9E101CoreF

open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R3.H1 := by
  classical
  intro η c hη _ hc _ V W' D hW'V _ hW'card hD hstar
  obtain ⟨St, hStdef⟩ : ∃ St : ℝ² → Finset (AffineSubspace ℝ ℝ²), ∀ p,
      St p = (OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.filter
        (fun L => p ∈ L) := ⟨_, fun _ => rfl⟩
  have hStcard : ∀ p ∈ W', η * (V.card : ℝ) ≤ ((St p).card : ℝ) := by
    intro p hp
    have h1 := hstar p hp
    rw [← hStdef p] at h1
    have h2 : (D : ℝ) ≤ ((St p).card : ℝ) := by exact_mod_cast h1
    linarith
  have hStmem : ∀ p, ∀ L ∈ St p, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    intro p L hL
    rw [hStdef p] at hL
    obtain ⟨hL1, hL2⟩ := Finset.mem_filter.mp hL
    exact ⟨hL2, (Set.Finite.mem_toFinset _).mp hL1⟩
  obtain ⟨L0, hL0⟩ : ∃ L0 : Finset (AffineSubspace ℝ ℝ²), L0 = W'.biUnion St := ⟨_, rfl⟩
  have hL0four : ∀ L ∈ L0, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    intro L hL
    rw [hL0] at hL
    obtain ⟨p, _, hLp⟩ := Finset.mem_biUnion.mp hL
    exact (hStmem p L hLp).2
  -- many lines
  have hinc : c * η * (V.card : ℝ) ^ 2 ≤ 4 * (L0.card : ℝ) := by
    have h1 : ∀ p ∈ W', (St p).card ≤ (L0.filter (fun L => p ∈ L)).card := by
      intro p hp
      apply Finset.card_le_card
      intro L hL
      refine Finset.mem_filter.mpr ⟨?_, (hStmem p L hL).1⟩
      rw [hL0]
      exact Finset.mem_biUnion.mpr ⟨p, hp, hL⟩
    have hcount : (∑ L ∈ L0, (W'.filter (fun p => p ∈ L)).card)
        = ∑ p ∈ W', (L0.filter (fun L => p ∈ L)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
    have h2 : ∀ L ∈ L0, (W'.filter (fun p => p ∈ L)).card ≤ 4 := by
      intro L hL
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hW'V)).trans
        (OMA.R_Erdos101_erdos_101_R5.four_points (hL0four L hL)).le
    have h3 : ∑ p ∈ W', (St p).card ≤ L0.card * 4 := by
      calc ∑ p ∈ W', (St p).card
          ≤ ∑ p ∈ W', (L0.filter (fun L => p ∈ L)).card := Finset.sum_le_sum h1
        _ = ∑ L ∈ L0, (W'.filter (fun p => p ∈ L)).card := hcount.symm
        _ ≤ ∑ _L ∈ L0, 4 := Finset.sum_le_sum h2
        _ = L0.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
    have h4 : (W'.card : ℝ) * (η * (V.card : ℝ)) ≤ ∑ p ∈ W', ((St p).card : ℝ) := by
      calc (W'.card : ℝ) * (η * (V.card : ℝ)) = ∑ _p ∈ W', (η * (V.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ W', ((St p).card : ℝ) := Finset.sum_le_sum hStcard
    have h5 : (∑ p ∈ W', ((St p).card : ℝ)) ≤ (L0.card : ℝ) * 4 := by
      exact_mod_cast h3
    have hV0 : (0 : ℝ) ≤ η * (V.card : ℝ) := mul_nonneg hη.le (Nat.cast_nonneg _)
    have h6 : c * (V.card : ℝ) * (η * (V.card : ℝ)) ≤ (W'.card : ℝ) * (η * (V.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hW'card hV0
    nlinarith
  -- prune
  have hd : (0 : ℝ) ≤ (c * η / 8) * (V.card : ℝ) := by positivity
  obtain ⟨C, hCL0, hCcard, hCdeg⟩ := OMA.W9E101CoreF.prune
    (fun (p : ℝ²) (L : AffineSubspace ℝ ℝ²) => p ∈ L)
    ((c * η / 8) * (V.card : ℝ)) hd V.card V le_rfl L0
  have hCfour : ∀ L ∈ C, L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
    fun L hL => hL0four L (hCL0 hL)
  obtain ⟨V', hV'⟩ : ∃ V' : Finset ℝ²,
      V' = V.filter (fun p => 0 < (C.filter (fun L => p ∈ L)).card) := ⟨_, rfl⟩
  have hV'V : V' ⊆ V := by
    rw [hV']
    exact Finset.filter_subset _ _
  have hC4' : ∀ l ∈ C, l ∈ linesWithPointsFor 4 (V' : Set ℝ²) := by
    intro l hl
    apply OMA.R_Erdos101_erdos_101_R5.line_mem_four_of_subset hV'V (hCfour l hl)
    intro p hp
    obtain ⟨hpV, hpl⟩ := Finset.mem_filter.mp hp
    rw [hV']
    exact Finset.mem_filter.mpr
      ⟨hpV, Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, hpl⟩⟩⟩
  have hCbig : (c * η / 8) * (V.card : ℝ) ^ 2 ≤ (C.card : ℝ) := by
    nlinarith
  have hpb : 12 * C.card ≤ V'.card * V'.card :=
    (OMA.R_Erdos101_erdos_101_R5.pair_bound hC4').trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hpbR : (12 : ℝ) * (C.card : ℝ) ≤ (V'.card : ℝ) * (V'.card : ℝ) := by
    exact_mod_cast hpb
  refine ⟨V', C, hV'V, hC4', hCbig, ?_, ?_⟩
  · nlinarith
  · intro p hp
    rw [hV'] at hp
    obtain ⟨hpV, hpos⟩ := Finset.mem_filter.mp hp
    exact hCdeg p hpV hpos
