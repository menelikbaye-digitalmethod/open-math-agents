import OMAStatements.S_mo_478343
import Mathlib

open Finset OMA.S_mo_478343

private def blk (m x : ℕ) : ℕ := (x - 1) / (2 * m)

private def blocks (m : ℕ) : Finset ℕ :=
  (range m).biUnion fun j => Ico (2 * m * j + 1) (2 * m * j + m + 1)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478343.main) := by
  intro h
  obtain ⟨b, hb, hgood⟩ := h (1 / 2) (by norm_num)
  let m : ℕ := ⌈1 / b⌉₊ + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hb1 : 1 / b ≤ (⌈1 / b⌉₊ : ℝ) := Nat.le_ceil _
  have hsub : blocks m ⊆ Icc 1 (2 * m * m) := fun x hx => by
    obtain ⟨j, hj, hx⟩ := mem_biUnion.mp hx
    rw [mem_range] at hj; rw [mem_Ico] at hx; rw [mem_Icc]
    exact ⟨by omega, by have := Nat.mul_le_mul_left (2 * m) hj; nlinarith⟩
  have hcardA : (blocks m).card = m * m := by
    rw [blocks, card_biUnion]
    · simp
    · intro i _ j _ hij
      dsimp only [Function.onFun]; rw [disjoint_iff_ne]; intro x hx y hy
      rw [mem_Ico] at hx hy
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · have := Nat.mul_le_mul_left (2 * m) hlt; nlinarith
      · have := Nat.mul_le_mul_left (2 * m) hgt; nlinarith
  obtain ⟨I, hIA, hIc, hIg⟩ := hgood (2 * m * m) (by nlinarith) (blocks m) hsub
    (by rw [hcardA]; push_cast; nlinarith)
  have hbig : (m : ℝ) < b * ((2 * m * m : ℕ) : ℝ) := by
    have hbL : 1 < (m : ℝ) * b := (div_lt_iff₀ hb).mp (show 1 / b < (m : ℝ) by dsimp [m]; push_cast; linarith)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    push_cast; nlinarith
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · simp only [card_empty, Nat.cast_zero] at hIc
    have : (0 : ℝ) < m := by exact_mod_cast hm1
    linarith
  have hmod {x : ℕ} (hx : x ∈ blocks m) : 1 ≤ x ∧ (x - 1) % (2 * m) < m := by
    obtain ⟨j, -, hxj⟩ := mem_biUnion.mp hx
    rw [mem_Ico] at hxj
    refine ⟨by omega, ?_⟩
    rw [show x - 1 = (x - 1 - 2 * m * j) + 2 * m * j by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
    omega
  let j0 := blk m (I.min' hIne)
  have hone : ∀ y ∈ I, blk m y = j0 := by
    by_contra! hcon
    let S := I.filter fun y => blk m y ≠ j0
    have hSne : S.Nonempty := let ⟨y, hy, hy2⟩ := hcon; ⟨y, mem_filter.mpr ⟨hy, hy2⟩⟩
    set y := S.min' hSne
    have hyS : y ∈ S := S.min'_mem hSne
    have hyI : y ∈ I := (mem_filter.mp hyS).1; have hy2 : blk m y ≠ j0 := (mem_filter.mp hyS).2
    have hxy : I.min' hIne < y := lt_of_le_of_ne (I.min'_le y hyI) fun he => hy2 (by rw [← he])
    let P := I.filter (· < y)
    have hPne : P.Nonempty := ⟨I.min' hIne, mem_filter.mpr ⟨I.min'_mem hIne, hxy⟩⟩
    set x' := P.max' hPne
    have hx'P : x' ∈ P := P.max'_mem hPne
    have hx'I : x' ∈ I := (mem_filter.mp hx'P).1; have hx'y : x' < y := (mem_filter.mp hx'P).2
    have hx'b : blk m x' = j0 := by
      by_contra hne; exact not_lt_of_ge (S.min'_le x' (mem_filter.mpr ⟨hx'I, hne⟩)) hx'y
    have hcons : ∀ z ∈ I, ¬ (x' < z ∧ z < y) := fun z hz ⟨h1, h2⟩ =>
      not_lt_of_ge (P.le_max' z (mem_filter.mpr ⟨hz, h2⟩)) h1
    have hgy : y ≤ x' + m := by
      have h1 := hIg x' hx'I y hyI hx'y hcons
      have h2 : ((y - x' : ℕ) : ℝ) ≤ ⌈1 / b⌉₊ := by rw [Nat.cast_sub hx'y.le]; linarith
      have h3 : y - x' ≤ ⌈1 / b⌉₊ := by exact_mod_cast h2
      omega
    obtain ⟨hx1, hxm⟩ := hmod (hIA hx'I); obtain ⟨hy1, hym⟩ := hmod (hIA hyI)
    have hdx := Nat.div_add_mod (x' - 1) (2 * m)
    have hdy := Nat.div_add_mod (y - 1) (2 * m)
    have hlt : (x' - 1) / (2 * m) < (y - 1) / (2 * m) := lt_of_le_of_ne
      (Nat.div_le_div_right (by omega)) (hx'b.trans_ne hy2.symm)
    have hmul : 2 * m * ((x' - 1) / (2 * m)) + 2 * m ≤ 2 * m * ((y - 1) / (2 * m)) := by
      simpa only [Nat.succ_eq_add_one, mul_add, mul_one] using Nat.mul_le_mul_left (2 * m) hlt
    omega
  have hIsub : I ⊆ Ico (2 * m * j0 + 1) (2 * m * j0 + m + 1) := fun y hy => by
    obtain ⟨hy1, hym⟩ := hmod (hIA hy)
    have hdy := Nat.div_add_mod (y - 1) (2 * m)
    rw [show (y - 1) / (2 * m) = j0 from hone y hy] at hdy
    rw [mem_Ico]; omega
  have hIcard : (I.card : ℝ) ≤ m := by
    exact_mod_cast (card_le_card hIsub).trans_eq (by simp)
  linarith
