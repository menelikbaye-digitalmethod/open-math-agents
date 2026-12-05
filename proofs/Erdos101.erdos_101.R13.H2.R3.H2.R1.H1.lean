import OMAReductions.R_Erdos101_erdos_101_R13_H2_R3_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R13.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R13.H2.R3.H2.R1

/-! Prune by degree on `S = P0 ∪ P1 ∪ P2 ∪ P3`, with `N = |P0| + |P1| + |P2| + |P3| ≥ |S|`. While some point
of `S` is incident to fewer than `(3 / 64) η N` of the remaining members of `Q` (and to at least one), delete
the members incident to it. Each point is used at most once, so fewer than `(3 / 64) η N ^ 2` members are
deleted and at least `(3 / 64) η N ^ 2` survive. `Pi'` is the set of points of `Pi` still incident to a
member. A surviving member keeps its point in each `Pi`, so it meets each `Pi'` once. -/

namespace OMA.W9E101CoreH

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

end OMA.W9E101CoreH

open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R13_H2_R3_H2_R1.H1 := by
  delta OMA.R_Erdos101_erdos_101_R13_H2_R3_H2_R1.H1
  intro inc η hη _ P0 P1 P2 P3 Q _ _ _ _ _ _ hrain hdense
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = P0.card + P1.card + P2.card + P3.card := ⟨_, rfl⟩
  rw [← hN] at hdense ⊢
  have hd : (0 : ℝ) ≤ (3 / 64 : ℝ) * η * (N : ℝ) := by positivity
  obtain ⟨S, hS⟩ : ∃ S : Finset ℝ², S = P0 ∪ P1 ∪ P2 ∪ P3 := ⟨_, rfl⟩
  have hScard : S.card ≤ N := by
    rw [hS, hN]
    calc (P0 ∪ P1 ∪ P2 ∪ P3).card ≤ (P0 ∪ P1 ∪ P2).card + P3.card := Finset.card_union_le _ _
      _ ≤ (P0 ∪ P1).card + P2.card + P3.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ P0.card + P1.card + P2.card + P3.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  have hScR : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hScard
  obtain ⟨C, hCQ, hCcard, hCdeg⟩ := OMA.W9E101CoreH.prune2 inc
    ((3 / 64 : ℝ) * η * (N : ℝ)) hd S Q
  have hCbig : (3 / 64 : ℝ) * η * (N : ℝ) ^ 2 ≤ (C.card : ℝ) := by
    have h1 : (3 / 64 : ℝ) * η * (N : ℝ) * (S.card : ℝ)
        ≤ (3 / 64 : ℝ) * η * (N : ℝ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hScR hd
    nlinarith
  obtain ⟨Uf, hUf⟩ : ∃ Uf : Finset ℝ² → Finset ℝ², ∀ Pi,
      Uf Pi = Pi.filter (fun p => ∃ q ∈ C, inc p q) := ⟨_, fun _ => rfl⟩
  have hsub : ∀ Pi, Uf Pi ⊆ Pi := by
    intro Pi
    rw [hUf]
    exact Finset.filter_subset _ _
  have hone : ∀ (Pi : Finset ℝ²) (q : ℝ²), q ∈ C → ∀ (A B : Finset ℝ²),
      (∀ p, p ∈ A ↔ p ∈ Uf Pi ∧ inc p q) → (∀ p, p ∈ B ↔ p ∈ Pi ∧ inc p q) → A = B := by
    intro Pi q hq A B hA hB
    ext p
    rw [hA p, hB p, hUf, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, hinc⟩
      exact ⟨hp, hinc⟩
    · rintro ⟨hp, hinc⟩
      exact ⟨⟨hp, q, hq, hinc⟩, hinc⟩
  refine ⟨Uf P0, Uf P1, Uf P2, Uf P3, C, hsub P0, hsub P1, hsub P2, hsub P3, hCQ, hCbig,
    ?_, ?_⟩
  · intro q hq
    have h := hrain q (hCQ hq)
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Eq.trans (congrArg Finset.card (hone P0 q hq _ _ ?_ ?_)) h.1
      · intro p
        exact Finset.mem_filter
      · intro p
        exact Finset.mem_filter
    · refine Eq.trans (congrArg Finset.card (hone P1 q hq _ _ ?_ ?_)) h.2.1
      · intro p
        exact Finset.mem_filter
      · intro p
        exact Finset.mem_filter
    · refine Eq.trans (congrArg Finset.card (hone P2 q hq _ _ ?_ ?_)) h.2.2.1
      · intro p
        exact Finset.mem_filter
      · intro p
        exact Finset.mem_filter
    · refine Eq.trans (congrArg Finset.card (hone P3 q hq _ _ ?_ ?_)) h.2.2.2
      · intro p
        exact Finset.mem_filter
      · intro p
        exact Finset.mem_filter
  · intro p hp
    have hpS : p ∈ S ∧ ∃ q ∈ C, inc p q := by
      rw [hS]
      rcases Finset.mem_union.mp hp with h | h
      · rcases Finset.mem_union.mp h with h | h
        · rcases Finset.mem_union.mp h with h | h
          · rw [hUf] at h
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
            exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ h1)), h2⟩
          · rw [hUf] at h
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
            exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ h1)), h2⟩
        · rw [hUf] at h
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
          exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ h1), h2⟩
      · rw [hUf] at h
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
        exact ⟨Finset.mem_union_right _ h1, h2⟩
    obtain ⟨hpS', q, hq, hinc⟩ := hpS
    refine hCdeg p hpS' _ (fun L => Finset.mem_filter) ?_
    exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hinc⟩⟩
