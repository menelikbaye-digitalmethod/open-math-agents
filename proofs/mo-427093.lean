import OMAStatements.S_mo_427093
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter Topology OMA.S_mo_427093

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427093.main) := by
  intro hmain
  classical
  let f : ℝ → ℝ := fun t => if ∃ n : ℕ, t = (n : ℝ) then 0 else 1
  have hae : ∀ s : ℝ,
      (fun t : ℝ => Real.exp (-(s * t)) * f t) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t : ℝ => Real.exp (-(s * t))) := by
    intro s
    have hcnt : (Set.range (fun n : ℕ => (n : ℝ))).Countable := Set.countable_range _
    have hzero : volume (Set.range (fun n : ℕ => (n : ℝ))) = 0 := hcnt.measure_zero volume
    have hcompl : ∀ᵐ t ∂volume, t ∉ Set.range (fun n : ℕ => (n : ℝ)) := by
      rw [ae_iff]
      convert hzero using 2
      ext t
      simp
    filter_upwards [ae_restrict_of_ae hcompl] with t ht
    have hnot : ¬ ∃ n : ℕ, t = (n : ℝ) := by
      rintro ⟨n, rfl⟩
      exact ht ⟨n, rfl⟩
    simp [f, hnot]
  have hint : ∀ s : ℝ, 0 < s →
      IntegrableOn (fun t => Real.exp (-(s * t)) * f t) (Ioi (0 : ℝ)) := by
    intro s hs
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(s * t))) (Ioi (0 : ℝ)) := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
    exact h1.congr_fun_ae (hae s).symm
  have hlap : ∀ s : ℝ, 0 < s → laplace f s = 1 / s := by
    intro s hs
    unfold laplace
    rw [integral_congr_ae (hae s)]
    have h1 := integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
    simp only [neg_mul, mul_zero, Real.exp_zero] at h1
    have h2 : ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) = -(1 / -s) := by
      simpa [neg_mul] using h1
    rw [h2]
    field_simp [hs.ne']
  have hnonneg : ∀ t : ℝ, 0 < t → 0 ≤ f t := by
    intro t _
    dsimp only [f]
    split_ifs <;> norm_num
  have hlim : ∀ lam : ℝ, 0 < lam →
      Tendsto (fun τ => laplace f (τ * lam) / laplace f τ) (𝓝[>] 0) (𝓝 (lam ^ (-(1 : ℝ)))) := by
    intro lam hlam
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτpos : 0 < τ := hτ
    rw [hlap (τ * lam) (mul_pos hτpos hlam), hlap τ hτpos, Real.rpow_neg_one]
    field_simp [hτpos.ne', hlam.ne']
  have hequiv := hmain 1 f one_pos hnonneg hint hlim
  have hbound : ∀ᶠ t : ℝ in atTop,
      ‖laplace f (1 / t) - t * f t * Real.Gamma 1‖ ≤ (1 / 2 : ℝ) * ‖t * f t * Real.Gamma 1‖ :=
    hequiv.bound (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hbound
  obtain ⟨n, hn⟩ := exists_nat_gt (max M 1)
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ max M 1 := le_max_right M 1
    linarith
  have hMle : M ≤ (n : ℝ) := le_trans (le_max_left M 1) hn.le
  have hspec := hM (n : ℝ) hMle
  have hfn : f (n : ℝ) = 0 := by simp [f]
  rw [hlap (1 / (n : ℝ)) (one_div_pos.mpr hnpos), one_div_one_div, hfn] at hspec
  simp only [mul_zero, zero_mul, sub_zero, norm_zero, Real.norm_eq_abs, abs_of_pos hnpos] at hspec
  linarith
