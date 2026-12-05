import OMAReductions.R_Erdos5_erdos_5_variants_limit_point_set_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_limit_point_set_R1.H1 := by
  intro h
  apply Set.Subset.antisymm Erdos5.limitPointSet_subset_Ici
  intro x hx
  rw [Set.mem_Ici] at hx
  show MapClusterPt x atTop Erdos5.normalizedGap
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := Nat.cast_pos.mp hmpos
  obtain ⟨n, hnN, hn2, hgap⟩ := h ⌊x * m⌋₊ m m N hm1 hm1
  refine ⟨n, hnN, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hg : Erdos5.normalizedGap n =
      ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) / Real.log n := rfl
  rw [hg]
  generalize ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) = G at hgap ⊢
  generalize hA : ((⌊x * m⌋₊ : ℕ) : ℝ) = a at hgap
  have ha1 : a ≤ x * m := by rw [← hA]; exact Nat.floor_le (by positivity)
  have ha2 : x * m < a + 1 := by rw [← hA]; exact Nat.lt_floor_add_one _
  have hmL : 0 < (m : ℝ) * Real.log n := by positivity
  have hd : (G / Real.log n - a / m) * (m * Real.log n) = G * m - a * Real.log n := by
    field_simp <;> ring
  have habs : |G / Real.log n - a / m| * (m * Real.log n) = |G * m - a * Real.log n| := by
    rw [← hd, abs_mul, abs_of_pos hmL]
  have h1 : |G / Real.log n - a / m| < 1 / m := by
    rw [lt_div_iff₀ hmpos]
    have h3 : |G / Real.log n - a / m| * (m * Real.log n) * m < m * Real.log n := by
      rw [habs]; exact hgap
    have key : (|G / Real.log n - a / m| * m) * (m * Real.log n) < 1 * (m * Real.log n) := by
      rw [one_mul]
      calc (|G / Real.log n - a / m| * m) * (m * Real.log n)
          = |G / Real.log n - a / m| * (m * Real.log n) * m := by ring
        _ < m * Real.log n := h3
    exact lt_of_mul_lt_mul_right key hmL.le
  have hx1 : a / m ≤ x := by rw [div_le_iff₀ hmpos]; linarith
  have hx2 : x < a / m + 1 / m := by rw [← add_div, lt_div_iff₀ hmpos]; linarith
  have h2m : 2 / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hε] at hm
    rw [div_lt_iff₀ hmpos]; linarith
  have hsum : (1 : ℝ) / m + 1 / m = 2 / m := by ring
  rw [abs_sub_lt_iff] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]
