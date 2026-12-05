import OMAReductions.R_mo_479710_R1

open Filter

lemma OMA.mo479710_bridge (s : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |2 * ((s n : ℕ) : ℤ) - 1 * ((n : ℕ) : ℤ)| < 2 * ((n : ℕ) : ℤ)) :
    Tendsto (fun n : ℕ => ((s n : ℕ) : ℝ) / n) atTop (nhds (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have h2 : ((((k : ℤ) + 1) * |2 * ((s n : ℕ) : ℤ) - 1 * ((n : ℕ) : ℤ)| : ℤ) : ℝ)
      < (((2 * ((n : ℕ) : ℤ)) : ℤ) : ℝ) := Int.cast_lt.mpr h1
  push_cast at h2
  have h3 : ((k : ℝ) + 1) * |2 * (s n : ℝ) - (n : ℝ)| < 2 * (n : ℝ) := by
    simpa only [one_mul] using h2
  have hA : 0 ≤ |2 * (s n : ℝ) - (n : ℝ)| := abs_nonneg _
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have : 0 ≤ ((k : ℝ) + 1) * |2 * (s n : ℝ) - (n : ℝ)| := mul_nonneg hk1.le hA
    linarith
  have hne : (n : ℝ) ≠ 0 := hn0.ne'
  rw [Real.dist_eq]
  have e : (s n : ℝ) / n - 1 / 2 = (2 * (s n : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) := by
    field_simp <;> ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ)),
    div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
  rw [div_lt_iff₀ hk1] at hk
  have h4 := mul_lt_mul_of_pos_left h3 hε
  have h5 : 0 ≤ |2 * (s n : ℝ) - (n : ℝ)| * (ε * ((k : ℝ) + 1) - 1) :=
    mul_nonneg hA (by linarith)
  nlinarith

theorem OMA.solution : OMA.R_mo_479710_R1.H1 := by
  intro h
  exact OMA.mo479710_bridge (fun n => ∑ i ∈ Finset.range (n + 1), OMA.S_mo_479710.f i) h
