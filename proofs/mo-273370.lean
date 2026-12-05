import OMAStatements.S_mo_273370
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_273370

theorem OMA.solution : type_of% @OMA.S_mo_273370.main := by
  intro Ω m P p N hm hp _hi law mean
  have htop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have small (T : ℝ) : Tendsto (fun n : ℕ => T / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  constructor
  · filter_upwards [hp] with ω hω
    intro T hT
    have hrc := hω.2.2.1 0 le_rfl
    have he : ∀ᶠ j in 𝓝 (N 0 ω), j ∈ ({N 0 ω} : Set ℕ) := isOpen_discrete _ |>.mem_nhds (Set.mem_singleton _)
    have hzero : ∀ᶠ u in 𝓝[Set.Ici (0:ℝ)] 0, N u ω = 0 := by
      simpa [hω.1] using hrc.tendsto.eventually he
    have hTlim : Tendsto (fun n : ℕ => T / ((n:ℝ)+1)) atTop (𝓝[Set.Ici 0] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨small T, Eventually.of_forall (fun n => div_nonneg hT (by positivity))⟩
    filter_upwards [hTlim.eventually hzero] with n hn
    intro t ht
    have hd : (0:ℝ) ≤ (n:ℝ)+1 := by positivity
    have hle : N (t/((n:ℝ)+1)) ω ≤ N (T/((n:ℝ)+1)) ω :=
      hω.2.1 (div_nonneg ht.1 hd) (div_nonneg hT hd) (div_le_div_of_nonneg_right ht.2 hd)
    rw [show N (T / ((n:ℝ)+1)) ω = 0 from hn] at hle
    simp [driver, Nat.eq_zero_of_le_zero hle]
  · intro hz
    have prob0 (n : ℕ) : P.real {ω | N (1 / ((n:ℝ)+1)) ω = 0} = Real.exp (-(1/((n:ℝ)+1))) := by
      have hh := law 0 (1 / ((n:ℝ)+1)) le_rfl (by positivity) 0
      have he : {ω | N (1 / ((n:ℝ)+1)) ω - N 0 ω = 0} =ᵐ[P] {ω | N (1 / ((n:ℝ)+1)) ω = 0} := by
        filter_upwards [hp] with ω h
        change (N _ ω - N 0 ω = 0) = (N _ ω = 0)
        simp [h.1]
      rw [← measureReal_congr he]
      simpa using hh
    have bound (n : ℕ) : Real.exp (-(1/((n:ℝ)+1))) ≤ P.real {ω | (1/2 : ℝ) < |integralOne P N n 1 ω|} := by
      rw [← prob0]
      refine measureReal_mono ?_ (measure_ne_top P _)
      intro ω hw
      change N _ ω = 0 at hw
      change (1/2 : ℝ) < |driver N n 1 ω - ∫ v, driver N n 1 v ∂P|
      simp only [driver, hw, Nat.cast_zero, mul_zero, integral_const_mul, mean _ (by positivity : (0:ℝ) ≤ 1 / (n+1))]
      rw [mul_div_cancel₀ _ (by positivity)]
      norm_num
    have he : Tendsto (fun n : ℕ => Real.exp (-(1/((n:ℝ)+1)))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp (small 1).neg
    have := le_of_tendsto_of_tendsto' he hz bound
    norm_num at this
