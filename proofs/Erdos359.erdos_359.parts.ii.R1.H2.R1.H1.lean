import OMAReductions.R_Erdos359_erdos_359_parts_ii_R1_H2_R1
import Mathlib

/-!
# Reciprocal mass in the MacMahon sequence

The counting argument of @BulletproofXXII bounds the number of short block sums
by their possible starting and ending indices.
-/

open Finset
open scoped BigOperators

private theorem index_succ_le {A : ℕ → ℕ} (hA : Erdos359.IsGoodFor A 1) (i : ℕ) :
    i + 1 ≤ A i := by
  induction i with
  | zero => simp [hA.1]
  | succ i ih =>
    have hlt : A i < A (i + 1) := hA.2.1 (Nat.lt_succ_self i)
    omega

private theorem exists_block_sum {A : ℕ → ℕ} (hA : Erdos359.IsGoodFor A 1)
    {m : ℕ} (hm : 0 < m) : ∃ a b : ℕ, a ≤ b ∧ m = ∑ i ∈ Icc a b, A i := by
  have hex : ∃ k, m ≤ A k := ⟨m, (Nat.le_succ m).trans (index_succ_le hA m)⟩
  by_cases heq : m = A (Nat.find hex)
  · exact ⟨Nat.find hex, Nat.find hex, le_rfl, by simpa using heq⟩
  have hlt : m < A (Nat.find hex) := lt_of_le_of_ne (Nat.find_spec hex) heq
  cases hfind : Nat.find hex with
  | zero => simp [hfind, hA.1] at hlt; omega
  | succ k =>
    have hk : A k < m := lt_of_not_ge (Nat.find_min hex (by rw [hfind]; omega))
    have hnext : m < A (k + 1) := by simpa [hfind] using hlt
    by_contra hblock
    apply (not_le_of_gt hnext) ((hA.2.2 k).2 ?_)
    refine ⟨hk, fun a b _ hsum => hblock ⟨a, b, ?_, hsum⟩⟩
    by_contra hab
    rw [Icc_eq_empty_of_lt (lt_of_not_ge hab), sum_empty] at hsum
    omega

private theorem block_sum_lower_bound {A : ℕ → ℕ} (hA : Monotone A) (a b : ℕ) :
    (b + 1 - a) * A a ≤ ∑ i ∈ Icc a b, A i := by
  calc
    _ = ∑ _ ∈ Icc a b, A a := by simp [Nat.card_Icc]
    _ ≤ _ := sum_le_sum fun i hi => hA (mem_Icc.mp hi).1

theorem OMA.solution : OMA.R_Erdos359_erdos_359_parts_ii_R1_H2_R1.H1 := by
  intro A hA B hB
  let X : ℕ := 16 * B ^ 2
  let block (a b : ℕ) := ∑ i ∈ Icc a b, A i
  let early := (range B ×ˢ range (8 * B)).image (fun p => block p.1 p.2)
  let late := (Ico B (X + 1)).biUnion (fun a => (Ico a (a + X / A a)).image (block a))
  have hmono := hA.2.1.monotone
  have hcover : Icc 1 X ⊆ early ∪ late := by
    intro m hm
    obtain ⟨hmpos, hmX⟩ := mem_Icc.mp hm
    obtain ⟨a, b, hab, hsum⟩ := exists_block_sum hA hmpos
    have hblock : block a b ≤ X := by
      change (∑ i ∈ Icc a b, A i) ≤ X
      rwa [← hsum]
    by_cases haB : a < B
    · have hb : b < 8 * B := by
        by_contra hb
        have hsubset : Icc (4 * B) b ⊆ Icc a b := Icc_subset_Icc_left (by omega)
        have htail : (∑ i ∈ Icc (4 * B) b, A i) ≤ block a b :=
          sum_le_sum_of_subset hsubset
        have hlarge : (4 * B) * (4 * B + 1) ≤ (b + 1 - 4 * B) * A (4 * B) :=
          Nat.mul_le_mul (by omega) (index_succ_le hA _)
        have hle := hlarge.trans ((block_sum_lower_bound hmono _ _).trans (htail.trans hblock))
        dsimp [X] at hle
        nlinarith only [hle, hB]
      apply mem_union_left late
      exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨mem_range.mpr haB, mem_range.mpr hb⟩,
        hsum.symm⟩
    · have hcount : (b + 1 - a) * A a ≤ X := (block_sum_lower_bound hmono a b).trans hblock
      have haX : a ≤ X := calc
        a ≤ A a := (Nat.le_succ a).trans (index_succ_le hA a)
        _ ≤ (b + 1 - a) * A a := by
          simpa using Nat.mul_le_mul_right (A a) (show 1 ≤ b + 1 - a by omega)
        _ ≤ X := hcount
      have hpos : 0 < A a := (Nat.succ_pos a).trans_le (index_succ_le hA a)
      have hwidth := (Nat.le_div_iff_mul_le hpos).mpr hcount
      apply mem_union_right early
      refine mem_biUnion.mpr ⟨a, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      exact mem_image.mpr ⟨b, mem_Ico.mpr ⟨hab, by omega⟩, hsum.symm⟩
  have hEarly : early.card ≤ B * (8 * B) := calc
    early.card ≤ (range B ×ˢ range (8 * B)).card := card_image_le
    _ = _ := by simp
  have hLate : late.card ≤ ∑ a ∈ Ico B (X + 1), X / A a := by
    refine card_biUnion_le.trans (sum_le_sum fun a _ => card_image_le.trans ?_)
    rw [Nat.card_Ico, Nat.add_sub_cancel_left]
  have hcount : X ≤ B * (8 * B) + ∑ a ∈ Ico B (X + 1), X / A a := calc
    X = (Icc 1 X).card := by simp
    _ ≤ (early ∪ late).card := card_le_card hcover
    _ ≤ early.card + late.card := card_union_le _ _
    _ ≤ _ := Nat.add_le_add hEarly hLate
  have hcountReal : (X : ℝ) ≤ (B : ℝ) * (8 * (B : ℝ)) +
      ∑ a ∈ Ico B (X + 1), ((X / A a : ℕ) : ℝ) := by
    exact_mod_cast hcount
  have hsumReal : (∑ a ∈ Ico B (X + 1), ((X / A a : ℕ) : ℝ)) ≤
      (X : ℝ) * ∑ a ∈ Ico B (X + 1), (1 : ℝ) / A a := by
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [mul_one_div]
    exact Nat.cast_div_le
  have hhalf : (B : ℝ) * (8 * (B : ℝ)) = (X : ℝ) / 2 := by
    push_cast [X]
    ring
  rw [hhalf] at hcountReal
  have hX : (0 : ℝ) < X := by positivity
  change (1 / 2 : ℝ) ≤ ∑ a ∈ Ico B (X + 1), (1 : ℝ) / A a
  refine le_of_mul_le_mul_left ?_ hX
  linarith only [hcountReal, hsumReal]
