import OMAReductions.R_Erdos5_erdos_5_variants_dense_R1
import Mathlib

namespace Erdos5Transfer

open Filter Topology in
private theorem rat_mem
    (h : ∀ a b k N : ℕ, 1 ≤ b → 1 ≤ k → ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
      |((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) * (b : ℝ) -
        (a : ℝ) * Real.log (n : ℝ)| * (k : ℝ) < (b : ℝ) * Real.log (n : ℝ))
    (a b : ℕ) (hb : 1 ≤ b) : ((a : ℝ) / (b : ℝ)) ∈ Erdos5.limitPointSet := by
  show MapClusterPt ((a : ℝ) / (b : ℝ)) atTop Erdos5.normalizedGap
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hnN, hn2, hlt⟩ := h a b (k + 1) N hb (by omega)
  refine ⟨n, hnN, hball ?_⟩
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Metric.mem_ball, Real.dist_eq]
  have hgap : Erdos5.normalizedGap n =
      ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) / Real.log (n : ℝ) := rfl
  rw [hgap, div_sub_div _ _ hlog.ne' hbR.ne', abs_div, abs_of_pos (mul_pos hlog hbR),
    div_lt_iff₀ (mul_pos hlog hbR)]
  push_cast at hlt
  have h1 : |((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) * (b : ℝ) -
      Real.log (n : ℝ) * (a : ℝ)| < (b : ℝ) * Real.log (n : ℝ) / ((k : ℝ) + 1) := by
    rw [lt_div_iff₀ hk1, mul_comm (Real.log (n : ℝ)) (a : ℝ)]
    exact hlt
  have h2 : (b : ℝ) * Real.log (n : ℝ) / ((k : ℝ) + 1) < ε * (Real.log (n : ℝ) * (b : ℝ)) := by
    have : (b : ℝ) * Real.log (n : ℝ) / ((k : ℝ) + 1) =
        1 / ((k : ℝ) + 1) * (Real.log (n : ℝ) * (b : ℝ)) := by ring
    rw [this]
    exact mul_lt_mul_of_pos_right hk (mul_pos hlog hbR)
  exact lt_trans h1 h2

private theorem dense_of
    (h : ∀ a b k N : ℕ, 1 ≤ b → 1 ≤ k → ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
      |((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) * (b : ℝ) -
        (a : ℝ) * Real.log (n : ℝ)| * (k : ℝ) < (b : ℝ) * Real.log (n : ℝ)) :
    Set.Ici (0 : ℝ) ⊆ closure Erdos5.limitPointSet := by
  intro C hC
  rw [Set.mem_Ici] at hC
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show C < C + ε by linarith)
  have hq0 : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt hC hq1
  have hq0' : 0 < q := by exact_mod_cast hq0
  have hnum : 0 ≤ q.num := (Rat.num_nonneg).2 hq0'.le
  have hcast : (q : ℝ) = ((q.num.toNat : ℕ) : ℝ) / ((q.den : ℕ) : ℝ) := by
    have e : ((q.num.toNat : ℕ) : ℝ) = ((q.num : ℤ) : ℝ) := by
      have : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg hnum
      exact_mod_cast this
    rw [e]
    exact Rat.cast_def q
  refine ⟨_, rat_mem h q.num.toNat q.den (Nat.one_le_iff_ne_zero.2 q.den_nz), ?_⟩
  rw [← hcast, Real.dist_eq, abs_lt]
  constructor <;> linarith

end Erdos5Transfer

open Erdos5Transfer in
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_dense_R1.H1 := by
  unfold OMA.R_Erdos5_erdos_5_variants_dense_R1.H1
  exact dense_of
