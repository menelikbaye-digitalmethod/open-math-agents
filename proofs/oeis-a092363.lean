import OMAStatements.S_oeis_a092363
import Mathlib

open OMA.S_oeis_a092363 in
lemma OMA.rd_nonneg_a092363 (n k : ℕ) : 0 ≤ rootDistance n k := by
  unfold rootDistance
  apply le_min
  · linarith [Int.floor_le ((n : ℝ) ^ (1 / (k : ℝ)))]
  · linarith [Int.le_ceil ((n : ℝ) ^ (1 / (k : ℝ)))]

open OMA.S_oeis_a092363 in
lemma OMA.rd_sq_a092363 (m : ℕ) : rootDistance (m ^ 2) 2 = 0 := by
  unfold rootDistance
  have h : ((m ^ 2 : ℕ) : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = m := by
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  simp only [h, Int.floor_natCast, Int.ceil_natCast, Int.cast_natCast, sub_self, min_self]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a092363.main) := by
  rintro ⟨a, ha, hlim⟩
  have key : ∀ m : ℕ, 2 ≤ m → a (m ^ 2) = 2 := by
    intro m hm
    have h2 : 2 ≤ m ^ 2 := by nlinarith
    obtain ⟨hlo, -, hk⟩ := ha (m ^ 2) h2
    obtain ⟨h1, h3⟩ := hk 2 le_rfl h2
    rw [OMA.rd_sq_a092363] at h1 h3
    have h0 := OMA.rd_nonneg_a092363 (m ^ 2) (a (m ^ 2))
    have := h3 (by linarith)
    omega
  have hT : Filter.Tendsto (fun m : ℕ => ((m ^ 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_pow_atTop two_ne_zero)
  have h1 : Filter.Tendsto (fun m : ℕ => (a (m ^ 2) : ℝ) / ((m ^ 2 : ℕ) : ℝ)) Filter.atTop (nhds 1) :=
    hlim.comp (Filter.tendsto_pow_atTop two_ne_zero)
  have h0 : Filter.Tendsto (fun m : ℕ => (a (m ^ 2) : ℝ) / ((m ^ 2 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    have : Filter.Tendsto (fun m : ℕ => (2 : ℝ) / ((m ^ 2 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hT
    refine this.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    rw [key m hm]
    norm_num
  exact one_ne_zero (tendsto_nhds_unique h1 h0)
