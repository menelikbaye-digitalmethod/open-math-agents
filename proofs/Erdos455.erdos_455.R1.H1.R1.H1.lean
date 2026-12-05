import OMAReductions.R_Erdos455_erdos_455_R1_H1_R1
import Mathlib

/-!
# Erdos455.erdos_455.R1.H1.R1.H1: dyadic block decay gives density zero

Pick m > 4/ε and K0 with m |S ∩ [2^k, 2^(k+1))| ≤ 2^k for k ≥ K0. With G(k) = |S ∩ [0, 2^k)|,
induction gives m G(K0 + j) ≤ m 2^K0 + 2^(K0+j). For D ≥ 2^K0 with L = Nat.log 2 D,
m |S ∩ [0, D]| ≤ m G(L+1) ≤ m 2^K0 + 2D, and for D ≥ 2 2^K0 / ε this is at most m ε D.
-/

open Filter

theorem OMA.solution : OMA.R_Erdos455_erdos_455_R1_H1_R1.H1 := by
  classical
  intro S hS ε hε
  obtain ⟨m0, hm0⟩ := exists_nat_gt (4 / ε)
  set m := m0 + 1 with hmdef
  have hm : 0 < m := by omega
  have hmR : (4 : ℝ) / ε < m := by rw [hmdef]; push_cast; linarith
  have hεm : 4 ≤ ε * m := by
    rw [div_lt_iff₀ hε] at hmR; linarith
  obtain ⟨K0, hK0⟩ := (hS m hm).exists_forall_of_atTop
  let Bk : ℕ → ℕ := fun k => ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ S)).card
  let G : ℕ → ℕ := fun k => ((Finset.range (2 ^ k)).filter (· ∈ S)).card
  have hB : ∀ k, {v : ℕ | v ∈ Set.Ico (2 ^ k) (2 ^ (k + 1)) ∧ v ∈ S}.ncard = Bk k := by
    intro k
    show _ = ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ S)).card
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp
  have hG : ∀ k, G (k + 1) = G k + Bk k := by
    intro k
    have hle : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    show ((Finset.range (2 ^ (k + 1))).filter (· ∈ S)).card =
      ((Finset.range (2 ^ k)).filter (· ∈ S)).card + ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ S)).card
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico, ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hle,
      Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)
  have hind : ∀ j, m * G (K0 + j) ≤ m * 2 ^ K0 + 2 ^ (K0 + j) := by
    intro j
    induction j with
    | zero =>
      have : G K0 ≤ 2 ^ K0 := by
        show ((Finset.range (2 ^ K0)).filter (· ∈ S)).card ≤ 2 ^ K0
        exact le_trans (Finset.card_filter_le _ _) (by simp)
      have := Nat.mul_le_mul_left m this
      simp only [Nat.add_zero]
      omega
    | succ j ih =>
      have hb := hK0 (K0 + j) (by omega)
      rw [hB] at hb
      rw [show K0 + (j + 1) = (K0 + j) + 1 by omega, hG, pow_succ]
      nlinarith
  filter_upwards [eventually_ge_atTop (2 ^ K0), eventually_ge_atTop ⌈2 * 2 ^ K0 / ε⌉₊] with D hD hD2
  have hD0 : D ≠ 0 := by
    have : 1 ≤ 2 ^ K0 := Nat.one_le_two_pow
    omega
  set L := Nat.log 2 D with hL
  have hKL : K0 ≤ L := Nat.le_log_of_pow_le (by norm_num) hD
  have hDL : D < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) D
  have hLD : 2 ^ (L + 1) ≤ 2 * D := by
    rw [hL, pow_succ]; have := Nat.pow_log_le_self 2 hD0; omega
  have hcount : {v : ℕ | v ≤ D ∧ v ∈ S}.ncard ≤ G (L + 1) := by
    have e : {v : ℕ | v ≤ D ∧ v ∈ S} = ↑((Finset.range (D + 1)).filter (· ∈ S)) := by
      ext v; simp [Nat.lt_succ_iff]
    rw [e, Set.ncard_coe_finset]
    exact Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.range_subset_range.mpr (by omega)))
  have hmain : m * {v : ℕ | v ≤ D ∧ v ∈ S}.ncard ≤ m * 2 ^ K0 + 2 * D := by
    have := hind (L + 1 - K0)
    rw [show K0 + (L + 1 - K0) = L + 1 by omega] at this
    have := Nat.mul_le_mul_left m hcount
    omega
  have hmainR : (m : ℝ) * ({v : ℕ | v ≤ D ∧ v ∈ S}.ncard : ℝ) ≤ (m : ℝ) * 2 ^ K0 + 2 * D := by
    exact_mod_cast hmain
  have hD2R : 2 * 2 ^ K0 / ε ≤ (D : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hD2)
  have hK : (2 : ℝ) * 2 ^ K0 ≤ ε * D := by
    rw [div_le_iff₀ hε] at hD2R; linarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hD0R : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have h1 : (m : ℝ) * 2 ^ K0 ≤ m * (ε * D / 2) := by
    apply mul_le_mul_of_nonneg_left _ hmpos.le; linarith
  have h2 : (2 : ℝ) * D ≤ m * (ε * D / 2) := by nlinarith
  have h3 : (m : ℝ) * ({v : ℕ | v ≤ D ∧ v ∈ S}.ncard : ℝ) ≤ m * (ε * D) := by nlinarith
  exact le_of_mul_le_mul_left h3 hmpos
