import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3_H2_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R9.H2.R3.H2.R2.H1

Partition the occupied abscissas `X = S.image Prod.fst` into `2 * D` consecutive blocks of at most
`B = S.card / D` abscissas using left-rank `rk x = (X.filter (· < x)).card`, where
`D = ⌈6 / δ⌉₊ + 1`. By averaging, some block `C_k` contains more than `(δ / (2 * D)) * S.card`
elements of `C`, and its span `[a, b]` intersects `X` inside that block, hence contains at most
`3 * B ≤ δ * S.card / 2` points of `S`.
-/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R2.H1 := by
  intro δ hδ
  let D : ℕ := ⌈6 / δ⌉₊ + 1
  have hDδ : 6 / δ ≤ (D : ℝ) := by
    have h1 : 6 / δ ≤ (⌈6 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈6 / δ⌉₊ : ℝ) ≤ (D : ℝ) := by
      dsimp only [D]
      push_cast
      linarith
    exact h1.trans h2
  have hD1 : 1 ≤ D := Nat.le_add_left 1 _
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  refine ⟨δ / (2 * (D : ℝ)), by positivity, 2 * D, ?_⟩
  intro S C hSM hCX hfib hCcard
  let n : ℕ := S.card
  let B : ℕ := n / D
  have hB1 : 1 ≤ B := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hBpos : 0 < B := by omega
  let X : Finset ℝ := S.image Prod.fst
  let rk : ℝ → ℕ := fun x => (X.filter (fun y => y < x)).card
  have hrk_mono : Monotone rk := by
    intro x y hxy
    apply Finset.card_le_card
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzX, hzx⟩
    exact Finset.mem_filter.mpr ⟨hzX, lt_of_lt_of_le hzx hxy⟩
  have hrk_strict : ∀ x ∈ X, ∀ y ∈ X, x < y → rk x < rk y := by
    intro x hx y _ hxy
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩,
        fun hx' => lt_irrefl x (Finset.mem_filter.mp hx').2⟩
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzX, hzx⟩
      exact Finset.mem_filter.mpr ⟨hzX, hzx.trans hxy⟩
  have hrk_lt : ∀ x ∈ X, rk x < n := by
    intro x hx
    have h1 : rk x < X.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨x, hx, fun hx' => lt_irrefl x (Finset.mem_filter.mp hx').2⟩
    have h2 : X.card ≤ n := Finset.card_image_le
    omega
  have hrk_bkt : ∀ x ∈ X, rk x / B < 2 * D := by
    intro x hx
    have hxn : rk x < n := hrk_lt x hx
    have hda : D * B + n % D = n := Nat.div_add_mod n D
    have hmod : n % D < D := Nat.mod_lt n (by omega)
    have hDB : D ≤ D * B := Nat.le_mul_of_pos_right D hBpos
    have hlt : rk x < B * (2 * D) := by nlinarith
    exact Nat.div_lt_of_lt_mul hlt
  have hC_split : C.card = ∑ k ∈ Finset.range (2 * D), (C.filter (fun x => rk x / B = k)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro x hx
    exact Finset.mem_range.mpr (hrk_bkt x (hCX hx))
  have hex_k : ∃ k ∈ Finset.range (2 * D),
      (δ / (2 * (D : ℝ))) * (n : ℝ) < ((C.filter (fun x => rk x / B = k)).card : ℝ) := by
    by_contra hnone
    have hall : ∀ k ∈ Finset.range (2 * D),
        ((C.filter (fun x => rk x / B = k)).card : ℝ) ≤ (δ / (2 * (D : ℝ))) * (n : ℝ) := by
      intro k hk
      exact le_of_not_gt (fun hgt => hnone ⟨k, hk, hgt⟩)
    have hsum : (C.card : ℝ) ≤ ∑ _k ∈ Finset.range (2 * D), (δ / (2 * (D : ℝ))) * (n : ℝ) := by
      have hc : (C.card : ℝ) = ∑ k ∈ Finset.range (2 * D),
          ((C.filter (fun x => rk x / B = k)).card : ℝ) := by
        exact_mod_cast hC_split
      rw [hc]
      exact Finset.sum_le_sum hall
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hsimp : ((2 * D : ℕ) : ℝ) * (δ / (2 * (D : ℝ)) * (n : ℝ)) = δ * (n : ℝ) := by
      push_cast
      field_simp
    rw [hsimp] at hsum
    linarith
  obtain ⟨k, _hk, hk_card⟩ := hex_k
  let Ck : Finset ℝ := C.filter (fun x => rk x / B = k)
  let Xk : Finset ℝ := X.filter (fun x => rk x / B = k)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hCk_ne : Ck.Nonempty := by
    have hpos_real : (0 : ℝ) < (Ck.card : ℝ) := lt_trans (by positivity) hk_card
    have hpos_nat : 0 < Ck.card := by exact_mod_cast hpos_real
    exact Finset.card_pos.mp hpos_nat
  let a : ℝ := Ck.min' hCk_ne
  let b : ℝ := Ck.max' hCk_ne
  have ha_mem : a ∈ Ck := Finset.min'_mem Ck hCk_ne
  have hb_mem : b ∈ Ck := Finset.max'_mem Ck hCk_ne
  have hab : a ≤ b := Finset.min'_le Ck b hb_mem
  have ha_bkt : rk a / B = k := (Finset.mem_filter.mp ha_mem).2
  have hb_bkt : rk b / B = k := (Finset.mem_filter.mp hb_mem).2
  have hX_icc : X.filter (fun x => x ∈ Set.Icc a b) ⊆ Xk := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxX, hax, hxb⟩
    refine Finset.mem_filter.mpr ⟨hxX, ?_⟩
    have h1 : k ≤ rk x / B := ha_bkt ▸ Nat.div_le_div_right (hrk_mono hax)
    have h2 : rk x / B ≤ k := hb_bkt ▸ Nat.div_le_div_right (hrk_mono hxb)
    omega
  have hXk_card : Xk.card ≤ B := by
    have hle : Xk.card ≤ (Finset.Ico (B * k) (B * k + B)).card := by
      apply Finset.card_le_card_of_injOn rk
      · intro x hx
        have hxb : rk x / B = k := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        have hda := Nat.div_add_mod (rk x) B
        have hml := Nat.mod_lt (rk x) hBpos
        rw [hxb] at hda
        exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      · intro x hx y hy heq
        have hxX : x ∈ X := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
        have hyX : y ∈ X := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
        rcases lt_trichotomy x y with h | h | h
        · exact absurd heq (hrk_strict x hxX y hyX h).ne
        · exact h
        · exact absurd heq.symm (hrk_strict y hyX x hxX h).ne
    simpa using hle
  have hS_icc : (S.filter (fun p => p.1 ∈ Set.Icc a b)).card ≤ 3 * Xk.card := by
    have hsplit : (S.filter (fun p => p.1 ∈ Set.Icc a b)).card =
        ∑ x ∈ Xk, ((S.filter (fun p => p.1 ∈ Set.Icc a b)).filter (fun p => p.1 = x)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hpIcc⟩
      exact hX_icc (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Prod.fst hpS, hpIcc⟩)
    rw [hsplit]
    calc ∑ x ∈ Xk, ((S.filter (fun p => p.1 ∈ Set.Icc a b)).filter (fun p => p.1 = x)).card
        ≤ ∑ x ∈ Xk, (S.filter (fun p => p.1 = x)).card := by
          apply Finset.sum_le_sum
          intro x _
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      _ ≤ ∑ _x ∈ Xk, 3 := Finset.sum_le_sum (fun x _ => hfib x)
      _ = 3 * Xk.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hS_bound : ((S.filter (fun p => p.1 ∈ Set.Icc a b)).card : ℝ) ≤ δ * (n : ℝ) / 2 := by
    have hnat : (S.filter (fun p => p.1 ∈ Set.Icc a b)).card ≤ 3 * B :=
      hS_icc.trans (Nat.mul_le_mul_left 3 hXk_card)
    have hreal : ((S.filter (fun p => p.1 ∈ Set.Icc a b)).card : ℝ) ≤ 3 * (B : ℝ) := by
      exact_mod_cast hnat
    have h6 : 6 ≤ (D : ℝ) * δ := (div_le_iff₀ hδ).mp hDδ
    have hBD : (B : ℝ) * (D : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n D
    have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have h6B : 6 * (B : ℝ) ≤ δ * (n : ℝ) := calc
      6 * (B : ℝ) ≤ ((D : ℝ) * δ) * (B : ℝ) := mul_le_mul_of_nonneg_right h6 hB0
      _ = δ * ((B : ℝ) * (D : ℝ)) := by ring
      _ ≤ δ * (n : ℝ) := mul_le_mul_of_nonneg_left hBD hδ.le
    linarith
  have hC_sub : Ck ⊆ C.filter (fun x => x ∈ Set.Icc a b) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
      Finset.min'_le Ck x hx, Finset.le_max' Ck x hx⟩
  have hC_bound : (δ / (2 * (D : ℝ))) * (n : ℝ) <
      ((C.filter (fun x => x ∈ Set.Icc a b)).card : ℝ) :=
    lt_of_lt_of_le hk_card (Nat.cast_le.mpr (Finset.card_le_card hC_sub))
  refine ⟨a, b, hab, ?_, ?_⟩
  · exact (le_of_eq (congrArg (fun s : Finset _ => (s.card : ℝ)) (by ext p; simp))).trans hS_bound
  · exact lt_of_lt_of_le hC_bound
      (le_of_eq (congrArg (fun s : Finset _ => (s.card : ℝ)) (by ext x; simp)))
