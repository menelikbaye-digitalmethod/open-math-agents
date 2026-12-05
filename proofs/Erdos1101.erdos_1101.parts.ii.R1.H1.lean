import OMAReductions.R_Erdos1101_erdos_1101_parts_ii_R1

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos1101_erdos_1101_parts_ii_R1.H1 := by
  rintro ⟨u,hu,hcop,⟨C,hC⟩,gap,growth⟩
  have su := strictMono_nat_of_lt_succ hu
  have prodpos : 0 ≤ ∏' i : ℕ, (1 - 1 / (u i : ℝ)) := by
    apply tprod_nonneg
    intro i
    by_cases hz : u i=0
    · simp [hz]
    · have hp : (1:ℝ)≤u i := by exact_mod_cast (show 1≤u i by omega)
      exact sub_nonneg.mpr ((div_le_iff₀ (lt_of_lt_of_le zero_lt_one hp)).2 (by simpa using hp))
  refine ⟨u,⟨su,hcop,summable_of_sum_range_le (fun _ => by positivity) hC,?_⟩,?_⟩
  · intro ε hε
    obtain ⟨q,hq⟩ := exists_nat_one_div_lt hε
    obtain ⟨X,hX⟩ := gap (q+1) (by omega)
    apply eventually_atTop.2
    refine ⟨X,fun x hx k hk => (hX x hx k hk).trans_le ?_⟩
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr prodpos)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    push_cast
    linarith
  · apply isLittleO_iff.2
    intro ε hε
    obtain ⟨q,hq⟩ := exists_nat_one_div_lt hε
    obtain ⟨N,hN⟩ := growth (q+1) (by omega)
    apply eventually_atTop.2
    refine ⟨max N 1,fun n hn => ?_⟩
    have hpu : 0 < u n := (Nat.zero_le (u 0)).trans_lt (su (by omega : 0<n))
    have p : (0:ℝ)<u n := by exact_mod_cast hpu
    have hp : (u n : ℝ)^(q+1) ≤ (2:ℝ)^n := by exact_mod_cast hN n (by omega)
    have hlog := Real.log_le_log (pow_pos p _) hp
    rw [Real.log_pow,Real.log_pow] at hlog
    push_cast at hlog
    have ln2 : Real.log 2 ≤ 1 := by simpa only [show (2:ℝ)-1=1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have ht : ((q:ℝ)+1)*Real.log (u n:ℝ) ≤ n := by
      exact hlog.trans (by simpa using mul_le_mul_of_nonneg_left ln2 (Nat.cast_nonneg n))
    have nonneg : 0 ≤ Real.log (u n:ℝ) := Real.log_nonneg (by exact_mod_cast hpu)
    change ‖Real.log (u n:ℝ)‖ ≤ ε * ‖(n:ℝ)‖
    rw [Real.norm_of_nonneg nonneg,Real.norm_of_nonneg (Nat.cast_nonneg n)]
    apply le_trans _ (mul_le_mul_of_nonneg_right hq.le (Nat.cast_nonneg n))
    have qpos : (0:ℝ)<q+1 := by positivity
    field_simp
    linarith only [ht]
