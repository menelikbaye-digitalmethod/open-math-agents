import OMAReductions.R_Erdos950_erdos_950_parts_ii_R1

/-! Proof of H1. -/

open Filter

private lemma f_eq_shift_sum (n : ℕ) :
    Erdos950.f n =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d)), (1 : ℝ) / (d : ℝ) := by
  unfold Erdos950.f
  symm
  refine Finset.sum_nbij (fun d => n - d) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hd ⊢
    exact ⟨by omega, Nat.prime_iff.mp hd.2⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hd₁ hd₂
    dsimp only at heq
    omega
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp
    refine ⟨n - p, ?_, by dsimp only; omega⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, by rw [Nat.sub_sub_self (le_of_lt hp.1)]; exact Nat.prime_iff.mpr hp.2⟩
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    have hsub : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub hd.1.2
    rw [hsub]
    ring

theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_ii_R1.H1 := by
  intro h2
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  obtain ⟨M, hM⟩ := exists_nat_gt y
  have hfreq : ∃ᶠ n : ℕ in atTop, (((M : ℝ) : EReal) ≤ (Erdos950.f n : EReal)) := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hnN, hq⟩ := h2 M N
    refine ⟨n, hnN, ?_⟩
    have hr : (M : ℝ) ≤
        ∑ d ∈ (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d)), (1 : ℝ) / (d : ℝ) := by
      have hcast : (((M : ℚ) : ℝ)) ≤
          ((∑ d ∈ (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d)), (1 : ℚ) / (d : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast hq
      simpa only [Rat.cast_natCast, Rat.cast_sum, Rat.cast_div, Rat.cast_one] using hcast
    rw [← f_eq_shift_sum n] at hr
    exact_mod_cast hr
  have hle : ((M : ℝ) : EReal) ≤ atTop.limsup (fun n : ℕ ↦ (Erdos950.f n : EReal)) :=
    Filter.le_limsup_of_frequently_le hfreq (by isBoundedDefault)
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hM) hle
