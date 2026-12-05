import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R9.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R9.H2.R2.H2.R2

/-! Prune by degree. While some vector of `V` is orthogonal to fewer than `(ε / 2) |V|` of the remaining
normals (and to at least one), delete the normals orthogonal to it. Each vector is used at most once, so
fewer than `(ε / 2) |V| ^ 2` normals are deleted and more than `(ε / 2) |V| ^ 2` survive. `V'` is the set of
vectors still orthogonal to a surviving normal. A surviving normal keeps its four vectors. The size of `V'`
comes from the pair-packing bound `central_plane_pair_packing` of the merged reduction
`Erdos101.erdos_101.R9.H2.R2`, applied to `(V', W')`. -/

namespace OMA.W9E101CoreB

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

end OMA.W9E101CoreB

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R2.H1 := by
  classical
  intro ε hε _ V W hV0 hVind hW4 hWind hdense
  have hd : (0 : ℝ) ≤ (ε / 2) * (V.card : ℝ) := by positivity
  obtain ⟨C, hCW, hCcard, hCdeg⟩ := OMA.W9E101CoreB.prune
    (fun (v w : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)
    ((ε / 2) * (V.card : ℝ)) hd V.card V le_rfl W
  obtain ⟨V', hV'⟩ : ∃ V' : Finset (Fin 3 → ℝ),
      V' = V.filter (fun v =>
        0 < (C.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card) := ⟨_, rfl⟩
  have hV'V : V' ⊆ V := by
    rw [hV']
    exact Finset.filter_subset _ _
  -- a surviving normal keeps its four vectors
  have hfilt : ∀ w ∈ C, V'.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)
      = V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) := by
    intro w hw
    ext v
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hv, hdot⟩
      exact ⟨hV'V hv, hdot⟩
    · rintro ⟨hv, hdot⟩
      refine ⟨?_, hdot⟩
      rw [hV']
      exact Finset.mem_filter.mpr
        ⟨hv, Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hdot⟩⟩⟩
  have hC4 : ∀ w ∈ C, w ≠ 0 ∧
      (V'.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4 := by
    intro w hw
    refine ⟨(hW4 w (hCW hw)).1, ?_⟩
    rw [hfilt w hw]
    exact (hW4 w (hCW hw)).2
  have hCbig : (ε / 2) * (V.card : ℝ) ^ 2 ≤ (C.card : ℝ) := by
    nlinarith
  have hpb : 12 * C.card ≤ V'.card * V'.card :=
    (OMA.R_Erdos101_erdos_101_R9_H2_R2.central_plane_pair_packing
      (fun v hv => hV0 v (hV'V hv))
      (fun u hu v hv => hVind u (hV'V hu) v (hV'V hv))
      hC4
      (fun w1 h1 w2 h2 => hWind w1 (hCW h1) w2 (hCW h2))).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hpbR : (12 : ℝ) * (C.card : ℝ) ≤ (V'.card : ℝ) * (V'.card : ℝ) := by
    exact_mod_cast hpb
  refine ⟨V', C, hV'V, hCW, fun w hw => (hC4 w hw).2, hCbig, ?_, ?_⟩
  · nlinarith
  · intro v hv
    rw [hV'] at hv
    obtain ⟨hvV, hpos⟩ := Finset.mem_filter.mp hv
    exact hCdeg v hvV hpos
