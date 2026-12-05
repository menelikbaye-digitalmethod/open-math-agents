import OMAStatements.S_mo_14898
import Mathlib
open OMA.S_mo_14898
private theorem bounds (n m : ℝ) (hn : 0≤n) (hN : n≤1/50) (hm : 0 ≤ m) (hM : m≤1/50) : Real.pi/2 ≤ P n m ∧ P n m ≤ 11/10*(Real.pi/2) := by
  let f := fun x : ℝ => 1 / ((1-n*(Real.sin x)^2)*Real.sqrt (1-m*(Real.sin x)^2))
  have aux (x : ℝ) : 0 ≤ n*(Real.sin x)^2 ∧ n*(Real.sin x)^2 ≤ 1/50 ∧ 0 ≤ m*(Real.sin x)^2 ∧ m*(Real.sin x)^2 ≤ 1/50 := by
    have hs := Real.sin_sq_le_one x
    exact ⟨by positivity, (mul_le_of_le_one_right hn hs).trans hN, by positivity, (mul_le_of_le_one_right hm hs).trans hM⟩
  have rt (x : ℝ) : 49/50 ≤ Real.sqrt (1-m*(Real.sin x)^2) ∧ Real.sqrt (1-m*(Real.sin x)^2) ≤ 1 := by
    obtain ⟨_,_,h,k⟩ := aux x
    have := Real.sq_sqrt (show 0 ≤ 1-m*(Real.sin x)^2 by linarith)
    have := Real.sqrt_nonneg (1-m*(Real.sin x)^2)
    constructor <;> nlinarith
  have den (x : ℝ) : (49/50:ℝ)^2 ≤ (1-n*(Real.sin x)^2)*Real.sqrt (1-m*(Real.sin x)^2) ∧ (1-n*(Real.sin x)^2)*Real.sqrt (1-m*(Real.sin x)^2) ≤ 1 := by
    obtain ⟨h,k,_,_⟩ := aux x
    obtain ⟨u,v⟩ := rt x
    constructor
    · rw [pow_two]; exact mul_le_mul (by linarith) u (by norm_num) (by linarith)
    · calc
        _ ≤ 1*1 := mul_le_mul (by linarith) v (by positivity) (by norm_num)
        _ = _ := by ring
  have dp (x : ℝ) : 0 < (1-n*(Real.sin x)^2)*Real.sqrt (1-m*(Real.sin x)^2) := lt_of_lt_of_le (by norm_num) (den x).1
  have cf : Continuous f := by unfold f; fun_prop (disch := intro x; exact (dp x).ne')
  have ord : (0:ℝ) ≤ Real.pi/2 := by positivity
  constructor
  · have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ord (continuous_const.intervalIntegrable ..) (cf.intervalIntegrable ..) (fun x _ => (le_div_iff₀ (dp x)).2 (by simpa using (den x).2) : ∀ x ∈ Set.Icc 0 (Real.pi/2), (1:ℝ) ≤ f x)
    simpa [P,f] using h
  · have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ord (cf.intervalIntegrable ..) (continuous_const.intervalIntegrable ..) (fun x _ => (div_le_iff₀ (dp x)).2 (by linarith [(den x).1]) : ∀ x ∈ Set.Icc 0 (Real.pi/2), f x ≤ 11/10)
    simp [P,f,mul_comm] at h ⊢
    linarith only [h] 
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_14898.main) := by
  intro h
  specialize h (1/2) (1/3) (17/100)
  norm_num [M,N,R] at h
  have b (n : ℝ) (hn : 0 ≤ n) (hN : n ≤ 1/50) := bounds n (60229799/3672000000) hn hN (by norm_num) (by norm_num)
  linarith [(b 0 (by norm_num) (by norm_num)).1, (b (401/30600) (by norm_num) (by norm_num)).1, (b (436689/136000000) (by norm_num) (by norm_num)).1, (b (301/30600) (by norm_num) (by norm_num)).1, (b (722701/688500000) (by norm_num) (by norm_num)).2, Real.pi_pos]
