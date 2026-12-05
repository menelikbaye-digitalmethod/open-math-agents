import OMAReductions.R_oeis_a375575_R1

open Filter

lemma OMA.a375575_bridge (f g : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |10 * ((f N : ℕ) : ℤ) - 1 * ((g N : ℕ) : ℤ)| < 10 * ((g N : ℕ) : ℤ)) :
    Tendsto (fun N : ℕ => ((f N : ℝ) / (g N : ℝ))) atTop (nhds (1 / 10 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN⟩ := h k
  refine ⟨N₀, fun N hN' => ?_⟩
  have h1 := hN N hN'
  show dist ((f N : ℝ) / (g N : ℝ)) (1 / 10) < ε
  generalize f N = A at h1 ⊢
  generalize g N = B at h1 ⊢
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h4 : ((((k : ℤ) + 1) * |10 * (A : ℤ) - 1 * (B : ℤ)| : ℤ) : ℝ)
      < ((10 * (B : ℤ) : ℤ) : ℝ) := Int.cast_lt.mpr h1
  have h2 : ((k : ℝ) + 1) * |10 * (A : ℝ) - (B : ℝ)| < 10 * (B : ℝ) := by
    push_cast at h4
    simpa using h4
  have h0 : (0 : ℝ) ≤ ((k : ℝ) + 1) * |10 * (A : ℝ) - (B : ℝ)| := by positivity
  have hB : (0 : ℝ) < (B : ℝ) := by linarith
  have h10 : (0 : ℝ) < 10 * (B : ℝ) := by linarith
  rw [Real.dist_eq]
  have heq : (A : ℝ) / (B : ℝ) - 1 / 10
      = (10 * (A : ℝ) - (B : ℝ)) / (10 * (B : ℝ)) := by
    rw [div_sub_div _ _ (ne_of_gt hB) (by norm_num : (10 : ℝ) ≠ 0)]
    congr 1 <;> ring
  rw [heq, abs_div, abs_of_pos h10]
  calc |10 * (A : ℝ) - (B : ℝ)| / (10 * (B : ℝ)) < 1 / ((k : ℝ) + 1) := by
        rw [div_lt_div_iff₀ h10 hk1]
        have h5 : |10 * (A : ℝ) - (B : ℝ)| * ((k : ℝ) + 1)
            = ((k : ℝ) + 1) * |10 * (A : ℝ) - (B : ℝ)| := mul_comm _ _
        rw [h5, one_mul]
        exact h2
    _ < ε := hk

theorem OMA.solution : OMA.R_oeis_a375575_R1.H1 := by
  intro h d hd
  exact OMA.a375575_bridge
    (fun N => ((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n = (d : ℤ))).card)
    (fun N => ((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n ≠ -1)).card)
    (h d hd)
