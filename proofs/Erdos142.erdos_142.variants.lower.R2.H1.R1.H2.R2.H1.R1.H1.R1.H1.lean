import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1



namespace Erdos142Separated

open Erdos142 Filter Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R2
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

private lemma join_blocks {L B : ℕ} (hB : 2 * L ≤ B) {X Y : Finset ℕ}
    (hX : X ⊆ Icc 1 L) (hY : Y ⊆ Icc 1 L)
    (fX : (X : Set ℕ).IsAPOfLengthFree 4) (fY : (Y : Set ℕ).IsAPOfLengthFree 4) :
    ∃ Z : Finset ℕ, X ⊆ Z ∧ Z ⊆ Icc 1 (B + L) ∧
      (Z : Set ℕ).IsAPOfLengthFree 4 ∧ Z.card = X.card + Y.card := by
  let V := Y.image (B + ·)
  have left {x : ℕ} (hx : x ∈ X) := mem_Icc.mp (hX hx)
  have right {x : ℕ} (hx : x ∈ V) : B < x ∧ x ≤ B + L := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨_, _⟩ := mem_Icc.mp (hY hy)
    omega
  have separated : Disjoint X V := disjoint_left.mpr fun _ hx hy ↦ by
    have := (left hx).2
    have := (right hy).1
    omega
  refine ⟨X ∪ V, subset_union_left, ?_, free_of_noAP (by decide) ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_Icc.mpr ⟨(left hx).1, by have := (left hx).2; omega⟩
    · obtain ⟨_, _⟩ := right hx
      exact mem_Icc.mpr ⟨by omega, by omega⟩
  · rintro ⟨a, d, hd, h⟩
    have last : a + 3 * d ≤ B + L := by
      rcases mem_union.mp (h 3 (by decide)) with hx | hx
      · have := (left hx).2
        omega
      · exact (right hx).2
    have first : a ∈ X ∨ a ∈ V := by simpa using h 0 (by decide)
    rcases first with ha | ha
    · refine no_positive_step (by decide) fX ⟨a, d, hd, ?_⟩
      intro i
      induction i with
      | zero => simpa using ha
      | succ i ih =>
        intro hi
        have hp := (left (ih (by omega))).2
        rcases mem_union.mp (h (i + 1) hi) with hx | hx
        · exact hx
        · have hgap := (right hx).1
          rw [Nat.add_mul, one_mul] at hgap
          omega
    · have haB := (right ha).1
      refine no_positive_step (by decide) fY ⟨a - B, d, hd, ?_⟩
      intro i hi
      rcases mem_union.mp (h i hi) with hx | hx
      · have := (left hx).2
        omega
      · obtain ⟨y, hy, he⟩ := mem_image.mp hx
        rwa [show a - B + i * d = y by omega]
  · rw [card_union_of_disjoint separated, card_image_of_injective _ (fun _ _ ↦ Nat.add_left_cancel)]

private lemma ternary (j : ℕ) : 2 ^ j ≤ r 4 (3 ^ j) := by
  induction j with
  | zero =>
    have hs : ({1} : Finset ℕ) ⊆ Icc 1 1 := by simp
    have hf : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
      apply free_of_noAP (by decide)
      rintro ⟨a, d, hd, h⟩
      have h0 := h 0 (by decide)
      have h1 := h 1 (by decide)
      simp at h0 h1
      omega
    simpa using card_le_maxCard hs hf
  | succ j ih =>
    obtain ⟨S, hS, fS, hc⟩ := extremizer (k := 4) (by decide) (3 ^ j)
    obtain ⟨Z, _, hZ, fZ, hcard⟩ := join_blocks (B := 2 * 3 ^ j) le_rfl hS hS fS fS
    have he : 2 * 3 ^ j + 3 ^ j = 3 ^ (j + 1) := by rw [pow_succ]; omega
    rw [he] at hZ
    have hb := card_le_maxCard hZ fZ
    change Z.card ≤ r 4 (3 ^ (j + 1)) at hb
    rw [pow_succ]
    omega

private lemma scale (j : ℕ) : 9 ≤ j → 4 * 3 ^ (j + 1) ≤ (2 ^ j) ^ 2 := by
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj
    by_cases h : 9 ≤ j
    · have hp := ih h
      rw [pow_succ, pow_succ (2 : ℕ) j, mul_pow]
      norm_num
      omega
    · obtain rfl : j = 8 := by omega
      decide

end Erdos142Separated

open Erdos142 Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1.H1 := by
  filter_upwards [eventually_ge_atTop (3 ^ 9 : ℕ)] with L hL
  intro X hX fX
  obtain ⟨Y, hY, fY, hc⟩ := extremizer (k := 4) (by decide) L
  obtain ⟨Z, hinc, hsub, hfree, hcard⟩ :=
    Erdos142Separated.join_blocks (B := 3 * L) (by omega) hX hY fX fY
  rw [hc] at hcard
  have hlo := Nat.pow_log_le_self 3 (by omega : L ≠ 0)
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 3) L
  have hj := Nat.le_log_of_pow_le (by decide : 1 < 3) hL
  have hsize : 2 ^ Nat.log 3 L ≤ Z.card :=
    (Erdos142Separated.ternary _).trans
      ((maxCard_monotone 4 hlo).trans (hcard.symm ▸ Nat.le_add_left _ _))
  rw [show 3 * L + L = 4 * L by omega] at hsub
  exact ⟨Z, hinc, hsub, hfree, by rw [hcard, Nat.add_comm], (Nat.mul_lt_mul_of_pos_left hhi (by decide)).trans_le
    ((Erdos142Separated.scale _ hj).trans (Nat.pow_le_pow_left hsize 2))⟩
