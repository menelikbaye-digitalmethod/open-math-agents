import OMAReductions.R_Erdos688_erdos_688_parts_ii_R1

/-! The sieve obstruction bounds every admissible exponent by `1/k`. The
same bound supplies boundedness for the supremum, and any cover admits exponent zero. -/

open Filter Asymptotics Erdos688

theorem OMA.solution : OMA.R_Erdos688_erdos_688_parts_ii_R1.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨k, hk⟩ := exists_nat_ge (max (1 / c) 1)
  have hk₁ : 1 ≤ k := by exact_mod_cast (le_max_right (1 / c) 1).trans hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkc : 1 / (k : ℝ) ≤ c := by
    rw [div_le_iff₀ hkR]
    have := (div_le_iff₀ hc).mp ((le_max_left (1 / c) 1).trans hk)
    linarith
  obtain ⟨N, hN⟩ := h k hk₁
  rw [eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 1).trans hn
  let S : Set ℝ := {e | Erdos688Prop n e}
  have hbound (e : ℝ) (he : e ∈ S) : e ≤ 1 / (k : ℝ) := by
    by_contra! hgt
    obtain ⟨a, ha⟩ := he
    obtain ⟨m, hm, hmn, hmiss⟩ := hN n ((le_max_left N 1).trans hn) a
    obtain ⟨p, hp, hlt, hpn, hmod⟩ := ha m hm hmn
    have hthreshold := (Real.rpow_le_rpow_of_exponent_le hn₁ hgt.le).trans_lt hlt
    have hpow := pow_lt_pow_left₀ hthreshold (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (by omega : k ≠ 0)
    rw [← Real.rpow_natCast ((n : ℝ) ^ _) k, ← Real.rpow_mul (Nat.cast_nonneg n),
      one_div_mul_cancel hkR.ne', Real.rpow_one] at hpow
    exact hmiss p hp (by exact_mod_cast hpow) hpn hmod
  change ‖sSup S‖ ≤ c * ‖(1 : ℝ)‖
  rw [norm_one, mul_one]
  by_cases hS : S.Nonempty
  · obtain ⟨e, a, ha⟩ := hS
    have hzero : 0 ∈ S := by
      refine ⟨a, fun m hm hmn => ?_⟩
      obtain ⟨p, hp, _, hpn, hmod⟩ := ha m hm hmn
      refine ⟨p, hp, ?_, hpn, hmod⟩
      rw [Real.rpow_zero]
      exact_mod_cast hp.one_lt
    have hSbdd : BddAbove S := ⟨1 / (k : ℝ), fun e he => hbound e he⟩
    have hnonneg := le_csSup hSbdd hzero
    rw [Real.norm_of_nonneg hnonneg]
    exact (csSup_le ⟨0, hzero⟩ hbound).trans hkc
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty, norm_zero]
    exact hc.le
