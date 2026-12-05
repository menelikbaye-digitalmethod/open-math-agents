import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R1_H1_R1
import Mathlib

open Filter in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R1_H1_R1.H2 := by
  intro C s₀
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 4 * (C + 1) := ⟨_, rfl⟩
  have hK : (0 : ℝ) < 81 * 2 ^ D := by positivity
  have hev := (tendsto_pow_const_div_const_pow_of_one_lt D (one_lt_two : (1 : ℝ) < 2)).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (81 * 2 ^ D)))
  obtain ⟨S1, hS1⟩ := eventually_atTop.mp hev
  obtain ⟨S, hSdef⟩ : ∃ S : ℕ, S = max (max s₀ S1) 1 := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop (2 ^ S * 2 ^ (S ^ C))] with N hN
  have two_pow_gt : ∀ n : ℕ, n < 2 ^ n := fun n => Nat.lt_two_pow_self
  have hSN : S ≤ N :=
    (two_pow_gt S).le.trans (le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hN)
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ, s = Nat.findGreatest (fun s => 2 ^ s * 2 ^ (s ^ C) ≤ N) N :=
    ⟨_, rfl⟩
  have hPs : 2 ^ s * 2 ^ (s ^ C) ≤ N := by
    rw [hsdef]
    exact Nat.findGreatest_spec (P := fun s => 2 ^ s * 2 ^ (s ^ C) ≤ N) hSN hN
  have hSs : S ≤ s := by
    rw [hsdef]
    exact Nat.le_findGreatest (P := fun s => 2 ^ s * 2 ^ (s ^ C) ≤ N) hSN hN
  have hsN : s < N :=
    lt_of_lt_of_le (two_pow_gt s) (le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hPs)
  have hlt : N < 2 ^ (s + 1) * 2 ^ ((s + 1) ^ C) := by
    have := Nat.findGreatest_is_greatest (P := fun s => 2 ^ s * 2 ^ (s ^ C) ≤ N)
      (n := N) (k := s + 1) (by rw [← hsdef]; exact Nat.lt_succ_self s) hsN
    exact not_le.mp this
  have hs0 : s₀ ≤ s := by rw [hSdef] at hSs; exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hSs
  have hsS1 : S1 ≤ s := by rw [hSdef] at hSs; exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hSs
  have hs1 : 1 ≤ s := by rw [hSdef] at hSs; exact le_trans (le_max_right _ _) hSs
  refine ⟨s, hs0, ?_, hPs⟩
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ, T = (s + 1) + (s + 1) ^ C := ⟨_, rfl⟩
  have hNpos : 0 < N := by omega
  have hlt' : N < 2 ^ T := by rw [hTdef, pow_add]; exact hlt
  have h1 : (N : ℝ) < (2 : ℝ) ^ T := by exact_mod_cast hlt'
  have h2 : Real.log N < T * Real.log 2 := by
    have := Real.log_lt_log (by exact_mod_cast hNpos) h1
    rwa [Real.log_pow] at this
  have h3 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hlog : Real.log N ≤ T := by nlinarith [Nat.cast_nonneg (α := ℝ) T]
  have hceil : ⌈Real.log N⌉₊ ≤ T := Nat.ceil_le.mpr hlog
  have a1 : s + 1 ≤ (s + 1) ^ (C + 1) := by
    calc s + 1 = (s + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have a2 : (s + 1) ^ C ≤ (s + 1) ^ (C + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have a3 : 1 ≤ (s + 1) ^ (C + 1) := Nat.one_le_pow _ _ (by omega)
  have h5 : (s + 1) ^ (C + 1) ≤ (2 * s) ^ (C + 1) := Nat.pow_le_pow_left (by omega) _
  have hbase : ⌈Real.log N⌉₊ + 1 ≤ 3 * (2 * s) ^ (C + 1) := by omega
  have hreal : (81 : ℝ) * 2 ^ D * (s : ℝ) ^ D < 2 ^ s := by
    have h := hS1 s hsS1
    rw [div_lt_iff₀ (by positivity)] at h
    calc (81 : ℝ) * 2 ^ D * (s : ℝ) ^ D < 81 * 2 ^ D * (1 / (81 * 2 ^ D) * 2 ^ s) :=
          mul_lt_mul_of_pos_left h hK
      _ = 2 ^ s := by field_simp
  have hnat : 81 * 2 ^ D * s ^ D ≤ 2 ^ s := by exact_mod_cast hreal.le
  calc (⌈Real.log N⌉₊ + 1) ^ 4 ≤ (3 * (2 * s) ^ (C + 1)) ^ 4 := Nat.pow_le_pow_left hbase 4
    _ = 81 * 2 ^ D * s ^ D := by rw [hD]; ring
    _ ≤ 2 ^ s := hnat
