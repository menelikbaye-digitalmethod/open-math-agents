import OMAStatements.S_mo_381229

open ArithmeticFunction Finset Filter OMA.S_mo_381229
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Topology

theorem OMA.solution : type_of% @OMA.S_mo_381229.main := by
  classical
  constructor
  · intro f g hf hmul hfg hsum
    let g₀ : ArithmeticFunction ℂ := ⟨fun n => f n*(μ n:ℂ),by simp⟩
    have hconv : f * g₀ = 1 := by
      ext n
      rw [ArithmeticFunction.mul_apply]
      calc
        _ = ∑ xy ∈ n.divisorsAntidiagonal, f n*(μ xy.2:ℂ) := by
          apply sum_congr rfl
          intro xy hxy
          change f xy.1*(f xy.2*(μ xy.2:ℂ)) = _
          rw [← mul_assoc,← hmul,(Nat.mem_divisorsAntidiagonal.mp hxy).1]
        _ = f n*((ζ * μ : ArithmeticFunction ℂ) n) := by
          rw [ArithmeticFunction.mul_apply,mul_sum]
          apply sum_congr rfl
          intro xy hxy
          rw [natCoe_apply,intCoe_apply,zeta_apply_ne (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hxy)]
          simp
        _ = _ := by
          rw [coe_zeta_mul_coe_moebius]
          by_cases h : n=1 <;> simp [h,hf,one_apply]
    have he : g = g₀ := by
      calc
        g = (f*g₀)*g := by rw [hconv,one_mul]
        _ = (f*g)*g₀ := by ring
        _ = g₀ := by rw [hfg,one_mul]
    rw [he]
    unfold AbsSummable at *
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hsum
    intro n
    change ‖f n*(μ n:ℂ)‖ ≤ ‖f n‖
    have hm : ‖(μ n:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast,← Int.cast_abs]
      exact_mod_cast (abs_moebius_le_one (n := n))
    calc
      _ = ‖f n‖ * ‖(μ n:ℂ)‖ := norm_mul _ _
      _ ≤ ‖f n‖ * 1 := mul_le_mul_of_nonneg_left hm (norm_nonneg (f n))
      _ = _ := mul_one _
  · let P : PowerSeries ℂ := 1-PowerSeries.X
    let Q : PowerSeries ℂ := PowerSeries.mk (fun _ => 1)
    let f := ArithmeticFunction.ofPowerSeries 2 P
    let g := ArithmeticFunction.ofPowerSeries 2 Q
    have htwo : 1 < (2:ℕ) := by decide
    refine ⟨f,g,?_,?_,?_⟩
    · have hPQ : P*Q=1 := by
        simpa [P,Q,mul_comm] using (PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℂ (d := 0))
      simpa only [f,g,map_mul,map_one] using congrArg (ArithmeticFunction.ofPowerSeries 2) hPQ
    · unfold AbsSummable
      apply summable_of_hasFiniteSupport
      apply ((Set.finite_singleton (2:ℕ)).insert 1).subset
      intro n hn
      by_contra h
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at h
      have hz : f n = 0 := by
        by_cases hp : ∃ k : ℕ, (2:ℕ)^k = n
        · obtain ⟨k,rfl⟩ := hp
          have h₀ : k ≠ 0 := by rintro rfl; exact h.1 (by simp)
          have h₁ : k ≠ 1 := by rintro rfl; exact h.2 (by simp)
          rw [show f = ArithmeticFunction.ofPowerSeries 2 P from rfl,ofPowerSeries_apply_pow htwo]
          simp [P,PowerSeries.coeff_one,PowerSeries.coeff_X,h₀,h₀.symm,h₁,h₁.symm]
        · rw [show f = ArithmeticFunction.ofPowerSeries 2 P from rfl,ofPowerSeries_apply htwo,
            Function.extend_apply' _ _ _ hp]
          rfl
      exact hn (by simp [hz])
    · intro h
      have hg : ∀ k : ℕ, ‖g ((2:ℕ)^k)‖ = 1 := fun k => by
        simp [g,Q,ofPowerSeries_apply_pow htwo]
      have ht := (h.comp_injective (Nat.pow_right_injective htwo)).tendsto_atTop_zero
      change Tendsto (fun k : ℕ => ‖g ((2:ℕ)^k)‖) atTop (𝓝 0) at ht
      simp only [hg] at ht
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
