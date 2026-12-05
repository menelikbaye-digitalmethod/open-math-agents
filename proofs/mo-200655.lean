import OMAStatements.S_mo_200655
import Mathlib

open Filter Set OMA.S_mo_200655

theorem OMA.solution : type_of% @OMA.S_mo_200655.main := by
  have hunif (f : ℝ → ℝ) :
      (∃ g, TendstoUniformlyOn (partialSum f) g atTop (Ioi 0)) ↔ ∀ x > 0, f x = 0 := by
    constructor
    · rintro ⟨g, hg⟩ y hy
      by_contra hne
      rw [Metric.tendstoUniformlyOn_iff] at hg
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hg |f y| (abs_pos.mpr hne))
      let x := y / ((N : ℝ) + 1)
      have hx : x ∈ Ioi (0 : ℝ) := div_pos hy (by positivity)
      have hyx : ((N : ℝ) + 1) * x = y := by dsimp [x]; field_simp
      have hdiff : partialSum f (N + 1) x - partialSum f N x = 2 * f y := by
        simp only [partialSum, Finset.sum_range_succ, hyx]
        ring
      have htri := dist_triangle (partialSum f (N + 1) x) (g x) (partialSum f N x)
      have hlarge : dist (partialSum f (N + 1) x) (partialSum f N x) = 2 * |f y| := by
        rw [Real.dist_eq, hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hlarge, dist_comm (partialSum f (N + 1) x) (g x)] at htri
      linarith [hN N le_rfl x hx, hN (N + 1) (Nat.le_succ N) x hx]
    · intro hf
      refine ⟨fun _ => f 0, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
      intro e he
      filter_upwards with N x hx
      have hsum : (∑ k ∈ Finset.range N, f (((k : ℝ) + 1) * x)) = 0 :=
        Finset.sum_eq_zero fun k _ => hf _ (mul_pos (by positivity) hx)
      simpa [partialSum, hsum] using he
  refine ⟨hunif, fun μ hμ => ⟨?_, ?_⟩⟩
  · intro x hx
    let G (y : ℝ) := y ^ 2 * Real.exp (-(Real.pi ^ 2) * y ^ 2)
    have hG (a : ℝ) (ha : 0 < a) : Summable (fun k : ℕ => G (((k : ℝ) + 1) * a)) := by
      have hr : 0 < Real.pi ^ 2 * a ^ 2 := by positivity
      have hcompare := (Real.summable_pow_mul_exp_neg_nat_mul 2 hr).mul_left (a ^ 2)
      have hbase : Summable (fun k : ℕ => G ((k : ℝ) * a)) := by
        apply hcompare.of_nonneg_of_le (fun k => by dsimp [G]; positivity)
        intro k
        dsimp only [G]
        rw [mul_pow]
        have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) k
        calc
          _ ≤ ((k : ℝ) ^ 2 * a ^ 2) * Real.exp (-(Real.pi ^ 2 * a ^ 2) * k) := by
            apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            nlinarith only [mul_le_mul_of_nonneg_right hk hr.le]
          _ = _ := by ring
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase
    refine ((hG x hx).sub ((hG (μ * x) (mul_pos hμ hx)).mul_left μ)).congr fun k => ?_
    simp only [gaussianDifference, G]
    ring_nf
  · rw [hunif]
    constructor
    · intro hf
      let H (x : ℝ) :=
        Real.exp (-(Real.pi ^ 2) * x ^ 2) -
          μ ^ 3 * Real.exp (-(Real.pi ^ 2) * μ ^ 2 * x ^ 2)
      have hc : Continuous H := by dsimp [H]; fun_prop
      have hzero (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : H x = 0 := by
        have he : gaussianDifference μ x = x ^ 2 * H x := by
          dsimp [gaussianDifference, H]
          ring
        have hp : x ^ 2 * H x = 0 := he.symm.trans (hf x hx)
        exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ (ne_of_gt hx))
      have hg : Tendsto H (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact (hzero x hx).symm)
      have hH := tendsto_nhds_unique hc.continuousAt.continuousWithinAt hg
      have hsub : 1 - μ ^ 3 = 0 := by simpa [H] using hH
      have hpow : μ ^ 3 = (1 : ℝ) ^ 3 := by simpa using (sub_eq_zero.mp hsub).symm
      exact (pow_left_inj₀ hμ.le zero_le_one (by decide : 3 ≠ 0)).mp hpow
    · rintro rfl x _
      simp [gaussianDifference]
