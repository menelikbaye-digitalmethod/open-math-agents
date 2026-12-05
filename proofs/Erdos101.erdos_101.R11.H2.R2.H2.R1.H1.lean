import OMAReductions.R_Erdos101_erdos_101_R11_H2_R2_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R11.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R11.H2.R2.H2.R1

/-! Prune by degree. While some point of `Z` lies in fewer than `(η / 2) |Z|` of the remaining four-sets (and
in at least one), delete the four-sets through it. Each point is used at most once, so fewer than
`(η / 2) |Z| ^ 2` four-sets are deleted and at least `(η / 2) |Z| ^ 2` survive. `Z'` is the set of points
still in a four-set, so every surviving four-set lies in `Z'`. The size of `Z'` comes from the pair-packing
bound `complex_pair_packing` of this reduction, applied to `(Z', Q')`. -/

namespace OMA.W9E101CoreG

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

end OMA.W9E101CoreG

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R1.H1 := by
  classical
  intro η hη _ Z Q hQ4 hpair hdense
  have hd : (0 : ℝ) ≤ (η / 2) * (Z.card : ℝ) := by positivity
  obtain ⟨C, hCQ, hCcard, hCdeg⟩ := OMA.W9E101CoreG.prune2
    (fun (z : ℂ) (F : Finset ℂ) => z ∈ F)
    ((η / 2) * (Z.card : ℝ)) hd Z Q
  obtain ⟨Z', hZ'⟩ : ∃ Z' : Finset ℂ,
      Z' = Z.filter (fun z => ∃ F ∈ C, z ∈ F) := ⟨_, rfl⟩
  have hZ'Z : Z' ⊆ Z := by
    rw [hZ']
    exact Finset.filter_subset _ _
  have hC4 : ∀ F ∈ C, F ⊆ Z' ∧ F.card = 4 := by
    intro F hF
    refine ⟨?_, (hQ4 F (hCQ hF)).2⟩
    intro z hz
    rw [hZ']
    exact Finset.mem_filter.mpr ⟨(hQ4 F (hCQ hF)).1 hz, F, hF, hz⟩
  have hCbig : (η / 2) * (Z.card : ℝ) ^ 2 ≤ (C.card : ℝ) := by
    nlinarith
  have hpb : 12 * C.card ≤ Z'.card * Z'.card :=
    (OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R1.complex_pair_packing hC4
      (fun F1 h1 F2 h2 => hpair F1 (hCQ h1) F2 (hCQ h2))).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hpbR : (12 : ℝ) * (C.card : ℝ) ≤ (Z'.card : ℝ) * (Z'.card : ℝ) := by
    exact_mod_cast hpb
  refine ⟨Z', C, hZ'Z, hCQ, hC4, hCbig, ?_, ?_⟩
  · nlinarith
  · intro z hz
    rw [hZ'] at hz
    obtain ⟨hzZ, F, hF, hzF⟩ := Finset.mem_filter.mp hz
    refine hCdeg z hzZ _ (fun L => Finset.mem_filter) ?_
    exact Finset.card_pos.mpr ⟨F, Finset.mem_filter.mpr ⟨hF, hzF⟩⟩
