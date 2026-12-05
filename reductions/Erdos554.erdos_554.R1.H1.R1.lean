import OMAReductions.R_Erdos554_erdos_554_R1

/-! Eliminates real numbers and asymptotic limits from the remaining short-cycle cases
of Erdős #554, separating the `C_5` and `C_7` multicolor Ramsey bounds into two
pure-`ℕ` inequalities. -/

namespace OMA.R_Erdos554_erdos_554_R1_H1_R1

open Filter SimpleGraph
open scoped Topology

private lemma ratio_tendsto_zero_of_nat_mul_le (a b : ℕ → ℕ)
    (h : ∀ m : ℕ, 0 < m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → m * a k ≤ b k) :
    Tendsto (fun k : ℕ => (a k : ℝ) / (b k : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (1 / ε)
  have hm_pos : 0 < m := by
    have h1 : (0 : ℝ) < 1 / ε := one_div_pos.mpr hε
    exact_mod_cast h1.trans hm_gt
  obtain ⟨K, hK⟩ := h m hm_pos
  refine ⟨K, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  by_cases hbk : b k = 0
  · simp [hbk, hε]
  · have hbk_pos : (0 : ℝ) < (b k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hbk)
    have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hmul : (m : ℝ) * (a k : ℝ) ≤ (b k : ℝ) := by exact_mod_cast hK k hk
    have hle : (a k : ℝ) / (b k : ℝ) ≤ 1 / (m : ℝ) := by
      rw [div_le_div_iff₀ hbk_pos hm_real, one_mul, mul_comm]
      exact hmul
    have hlt : 1 / (m : ℝ) < ε := (one_div_lt hm_real hε).mpr hm_gt
    exact hle.trans_lt hlt

/-- For every `m > 0`, `m * R_k(C_5) ≤ R_k(K_3)` for all sufficiently large `k`. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
  m * multicolourGraphRamsey k (cycleGraph 5) ≤ multicolourGraphRamsey k (completeGraph (Fin 3))

/-- For every `m > 0`, `m * R_k(C_7) ≤ R_k(K_3)` for all sufficiently large `k`. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
  m * multicolourGraphRamsey k (cycleGraph 7) ≤ multicolourGraphRamsey k (completeGraph (Fin 3))

theorem main : H1 → H2 → OMA.R_Erdos554_erdos_554_R1.H1 := by
  intro h5 h7 n hn
  rcases hn with rfl | rfl
  · exact ratio_tendsto_zero_of_nat_mul_le
      (fun k => multicolourGraphRamsey k (cycleGraph 5))
      (fun k => multicolourGraphRamsey k (completeGraph (Fin 3))) h5
  · exact ratio_tendsto_zero_of_nat_mul_le
      (fun k => multicolourGraphRamsey k (cycleGraph 7))
      (fun k => multicolourGraphRamsey k (completeGraph (Fin 3))) h7

end OMA.R_Erdos554_erdos_554_R1_H1_R1
