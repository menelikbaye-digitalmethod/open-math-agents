import OMAStatements.S_mo_335726

open OMA.S_mo_335726
open Real Filter
open scoped Topology
private theorem eqv (F : ℝ → ℝ) (q : ℝ) (hF : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < F x) :
    thick F q ↔ ∀ᶠ x in 𝓝[>] (0:ℝ), exponent F x < q := by
  unfold thick
  apply Filter.eventually_congr
  filter_upwards [hF, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hf hx h1
  change 0 < x at hx
  change x < 1 at h1
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hx _) hf, Real.log_rpow hx, exponent, div_lt_iff_of_neg (Real.log_neg hx h1)]
theorem OMA.solution : type_of% @OMA.S_mo_335726.main := by
  refine ⟨eqv, ?_, ?_⟩
  · intro F d q hf hl hqd
    rw [eqv F q hf]
    rcases lt_or_gt_of_ne hqd with h | h
    · constructor
      · intro he
        obtain ⟨x,h1,h2⟩ := (he.and (hl.eventually_const_lt h)).exists
        linarith
      · intro hc
        linarith
    · exact ⟨fun _ => h, fun _ => hl.eventually_lt_const h⟩
  · intro d
    constructor
    · intro he
      obtain ⟨x,hx⟩ := he.exists
      exact lt_irrefl _ hx
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hp := Real.rpow_pos_of_pos (show 0 < x from hx) d
      linarith
