import OMAReductions.R_Green61_green_61_R2
import Mathlib

/-! The integer power bounds imply the asymptotic cardinality bound in Green's Problem 61. -/

open scoped Pointwise Topology
open Filter

theorem OMA.solution : OMA.R_Green61_green_61_R2.H1 := by
  classical
  unfold OMA.R_Green61_green_61_R2.H1
  intro hcore
  let squares (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).image (· ^ 2)
  let covers (n : ℕ) (A : Finset ℕ) : Prop := squares n ⊆ A + A
  have hexists (n : ℕ) : ∃ k : ℕ, ∃ A : Finset ℕ, A.card = k ∧ covers n A := by
    let A := insert 0 (squares n)
    refine ⟨A.card, A, rfl, ?_⟩
    intro x hx
    exact Finset.mem_add.mpr
      ⟨0, Finset.mem_insert_self _ _, x, Finset.mem_insert_of_mem hx, zero_add x⟩
  let m (n : ℕ) : ℕ := Nat.find (hexists n)
  have hattain (n : ℕ) : ∃ A : Finset ℕ, A.card = m n ∧ covers n A :=
    Nat.find_spec (hexists n)
  have hmin (n : ℕ) (A : Finset ℕ) (hA : covers n A) : m n ≤ A.card :=
    Nat.find_min' (hexists n) ⟨A, rfl, hA⟩
  -- The square 1 forces every covering set to be nonempty (Green61.green_61.R1.H2).
  have hcard {n : ℕ} (hn : 1 ≤ n) {A : Finset ℕ} (hA : covers n A) : 1 ≤ A.card := by
    have hone : 1 ∈ A + A :=
      hA (Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, by norm_num⟩)
    obtain ⟨a, ha, _⟩ := Finset.mem_add.mp hone
    exact Finset.card_pos.mpr ⟨a, ha⟩
  have hmpos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < m n := by
    obtain ⟨A, hsize, hA⟩ := hattain n
    exact_mod_cast hsize ▸ hcard hn hA
  let f (n : ℕ) : ℝ := max 0 (1 - Real.log (m n) / Real.log n)
  refine ⟨f, ?_, ?_⟩
  · refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hcore j
    filter_upwards [eventually_ge_atTop (max N 2)] with n hn
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
    have hnReal : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hlogn := Real.log_pos hnReal
    have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    obtain ⟨A, hsize, hA⟩ := hattain n
    have hpow : (n : ℝ) ^ j ≤ (m n : ℝ) ^ (j + 1) := by
      rw [← hsize]
      exact_mod_cast hN n hnN A hA
    have hlogs := Real.log_le_log (pow_pos (zero_lt_one.trans hnReal) _) hpow
    rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one, mul_comm _ (Real.log (m n))] at hlogs
    have hratio : (j : ℝ) / (j + 1) ≤ Real.log (m n) / Real.log n :=
      (div_le_div_iff₀ hjpos hlogn).mpr hlogs
    have hf : f n ≤ 1 / (j + 1 : ℝ) := by
      apply max_le (by positivity)
      calc
        1 - Real.log (m n) / Real.log n ≤ 1 - (j : ℝ) / (j + 1) :=
          sub_le_sub_left hratio 1
        _ = 1 / (j + 1) := by
          field_simp
          ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)]
    exact hf.trans_lt hj
  · intro n hn A hA
    by_cases hn1 : n = 1
    · subst n
      rw [Nat.cast_one, Real.one_rpow]
      exact_mod_cast hcard hn hA
    have hnReal : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hnpos := zero_lt_one.trans hnReal
    have hexponent : 1 - f n ≤ Real.log (m n) / Real.log n := by
      have h := le_max_right 0 (1 - Real.log (m n) / Real.log n)
      change 1 - Real.log (m n) / Real.log n ≤ f n at h
      linarith
    calc
      (n : ℝ) ^ (1 - f n) ≤ (m n : ℝ) := by
        apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hnpos _) (hmpos hn)).mp
        rw [Real.log_rpow hnpos]
        exact (le_div_iff₀ (Real.log_pos hnReal)).mp hexponent
      _ ≤ A.card := by exact_mod_cast hmin n A hA
