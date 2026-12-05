import OMAStatements.S_mo_410709

open MeasureTheory Set Filter Topology Real Function
open scoped BigOperators Real

namespace OMA.P_mo_410709

private noncomputable abbrev rpi : ℝ := Real.pi
private noncomputable abbrev I : ℂ := Complex.I
private abbrev fr := Finset.range
private abbrev fI {α : Type} [Preorder α] [LocallyFiniteOrder α] (a b : α) : Finset α := Finset.Icc a b

open OMA.S_mo_410709

/-! ### Section 1: Basic Fourier coefficient and periodicity helpers -/

private lemma fourier_coe_one (n : ℤ) (t : ℝ) :
    fourier (T := (1 : ℝ)) n (t : AddCircle (1 : ℝ)) =
      Complex.exp (2 * rpi * I * n * t) := by
  rw [fourier_coe_apply]
  simp

private lemma fourier_neg_coe_one (n : ℤ) (t : ℝ) :
    fourier (T := (1 : ℝ)) (-n) (t : AddCircle (1 : ℝ)) =
      Complex.exp (-2 * rpi * I * n * t) := by
  rw [fourier_coe_one]
  congr 1
  push_cast
  ring

private lemma fourierCoeff1_eq_fourierCoeffOn (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeff1 f n = fourierCoeffOn zero_lt_one f n := by
  rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul, fourierCoeff1]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [smul_eq_mul, fourier_neg_coe_one]

private lemma periodic_continuous_of_continuousOn_Icc {f : ℝ → ℂ}
    (hper : Periodic f 1) (hcont : ContinuousOn f (Icc 0 1)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  let k : ℤ := ⌊x⌋
  have hk_le : (k : ℝ) ≤ x := Int.floor_le x
  have hx_lt : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  have hshift' : ∀ y : ℝ, f (y - (k : ℝ)) = f y := fun y => by
    have := hper.int_mul k (y - (k : ℝ))
    simpa [smul_eq_mul, mul_one, sub_add_cancel] using this.symm
  by_cases hxk : (k : ℝ) < x
  · have hmem : x - (k : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hca : ContinuousAt f (x - (k : ℝ)) :=
      hcont.continuousAt (Icc_mem_nhds hmem.1 hmem.2)
    have hsub : ContinuousAt (fun y : ℝ => y - (k : ℝ)) x :=
      (continuous_id.sub continuous_const).continuousAt
    have hcomp : ContinuousAt (fun y : ℝ => f (y - (k : ℝ))) x :=
      ContinuousAt.comp (g := f) (f := fun y : ℝ => y - (k : ℝ)) hca hsub
    exact hcomp.congr (Eventually.of_forall hshift')
  · have hx_eq : x = (k : ℝ) := le_antisymm (not_lt.mp hxk) hk_le
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · have hmem1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hleft1 : ContinuousWithinAt f (Iic 1) 1 := by
        have h1 : ContinuousWithinAt f (Icc 0 1) 1 := hcont 1 hmem1
        have heq : 𝓝[Icc (0 : ℝ) 1] (1 : ℝ) = 𝓝[Iic (1 : ℝ)] (1 : ℝ) := by
          rw [nhdsWithin_eq_iff_eventuallyEq]
          filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with y hy
          exact propext ⟨fun h => h.2, fun h => ⟨le_of_lt hy, h⟩⟩
        rwa [ContinuousWithinAt, heq] at h1
      have hmaps : MapsTo (fun y : ℝ => y - ((k : ℝ) - 1)) (Iic x) (Iic 1) := by
        intro y hy
        simp only [mem_Iic] at hy ⊢
        linarith
      have hsub : ContinuousWithinAt (fun y : ℝ => y - ((k : ℝ) - 1)) (Iic x) x :=
        (continuous_id.sub continuous_const).continuousWithinAt
      have hval : x - ((k : ℝ) - 1) = 1 := by linarith
      have hleft' : ContinuousWithinAt f (Iic 1) (x - ((k : ℝ) - 1)) := by
        rwa [hval]
      have hcomp : ContinuousWithinAt (fun y : ℝ => f (y - ((k : ℝ) - 1))) (Iic x) x :=
        ContinuousWithinAt.comp (g := f) (f := fun y : ℝ => y - ((k : ℝ) - 1)) hleft' hsub hmaps
      have hshift_km1 : ∀ y : ℝ, f (y - ((k : ℝ) - 1)) = f y := fun y => by
        have := hper.int_mul (k - 1) (y - ((k : ℝ) - 1))
        have heq : y - ((k : ℝ) - 1) + ((k - 1 : ℤ) : ℝ) * 1 = y := by push_cast; ring
        simpa [smul_eq_mul, heq] using this.symm
      exact (hcomp.congr (fun y _ => (hshift_km1 y).symm) (hshift_km1 x).symm).mono Iio_subset_Iic_self
    · have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hright0 : ContinuousWithinAt f (Ici 0) 0 := by
        have h0 : ContinuousWithinAt f (Icc 0 1) 0 := hcont 0 hmem0
        have heq : 𝓝[Icc (0 : ℝ) 1] (0 : ℝ) = 𝓝[Ici (0 : ℝ)] (0 : ℝ) := by
          rw [nhdsWithin_eq_iff_eventuallyEq]
          filter_upwards [Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with y hy
          exact propext ⟨fun h => h.1, fun h => ⟨h, le_of_lt hy⟩⟩
        rwa [ContinuousWithinAt, heq] at h0
      have hmaps : MapsTo (fun y : ℝ => y - (k : ℝ)) (Ici x) (Ici 0) := by
        intro y hy
        simp only [mem_Ici] at hy ⊢
        linarith
      have hsub : ContinuousWithinAt (fun y : ℝ => y - (k : ℝ)) (Ici x) x :=
        (continuous_id.sub continuous_const).continuousWithinAt
      have hval : x - (k : ℝ) = 0 := by linarith
      have hright' : ContinuousWithinAt f (Ici 0) (x - (k : ℝ)) := by
        rwa [hval]
      have hcomp : ContinuousWithinAt (fun y : ℝ => f (y - (k : ℝ))) (Ici x) x :=
        ContinuousWithinAt.comp (g := f) (f := fun y : ℝ => y - (k : ℝ)) hright' hsub hmaps
      exact (hcomp.congr (fun y _ => (hshift' y).symm) (hshift' x).symm).mono Ioi_subset_Ici_self

private lemma periodic_bounded_of_continuous {f : ℝ → ℂ}
    (hper : Periodic f 1) (hcont : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  have hmem : x - (⌊x⌋ : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
  have heq : f x = f (x - (⌊x⌋ : ℝ)) := by
    have := hper.int_mul ⌊x⌋ (x - (⌊x⌋ : ℝ))
    simpa [smul_eq_mul, mul_one, sub_add_cancel] using this
  rw [heq]
  exact (hM _ hmem).trans (le_max_left _ _)

private lemma periodic_uniformContinuous_of_continuous {f : ℝ → ℂ}
    (hper : Periodic f 1) (hcont : Continuous f) : UniformContinuous f := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (0 : ℝ) 2) hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := huc ε hε
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun x y hxy => ?_⟩
  have hxy_lt_one : |x - y| < 1 := by
    rw [dist_eq] at hxy
    exact hxy.trans_le (min_le_right _ _)
  have hxy_lt_δ : |x - y| < δ := by
    rw [dist_eq] at hxy
    exact hxy.trans_le (min_le_left _ _)
  let k : ℤ := ⌊min x y⌋
  have hk_le : (k : ℝ) ≤ min x y := Int.floor_le (min x y)
  have hk_lt : min x y < (k : ℝ) + 1 := Int.lt_floor_add_one (min x y)
  have hx' : x - (k : ℝ) ∈ Icc (0 : ℝ) 2 := by
    constructor
    · linarith [min_le_left x y]
    · rcases le_total x y with hle | hle
      · rw [min_eq_left hle] at hk_lt; linarith
      · rw [min_eq_right hle] at hk_lt
        have : x - y < 1 := (le_abs_self _).trans_lt hxy_lt_one
        linarith
  have hy' : y - (k : ℝ) ∈ Icc (0 : ℝ) 2 := by
    constructor
    · linarith [min_le_right x y]
    · rcases le_total x y with hle | hle
      · rw [min_eq_left hle] at hk_lt
        have : y - x < 1 := by
          have := neg_le_abs (x - y)
          linarith
        linarith
      · rw [min_eq_right hle] at hk_lt; linarith
  have hfx : f x = f (x - (k : ℝ)) := by
    simpa [smul_eq_mul, mul_one, sub_add_cancel] using hper.int_mul k (x - (k : ℝ))
  have hfy : f y = f (y - (k : ℝ)) := by
    simpa [smul_eq_mul, mul_one, sub_add_cancel] using hper.int_mul k (y - (k : ℝ))
  rw [hfx, hfy]
  apply hδ_prop _ hx' _ hy'
  rw [dist_eq]
  simpa [sub_sub_sub_cancel_right] using hxy_lt_δ

private lemma norm_exp_neg_two_pi_I (n : ℤ) (t : ℝ) :
    ‖Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ))‖ = 1 := by
  have h : (-2 : ℂ) * rpi * I * (n : ℂ) * (t : ℂ) =
      ((-2 * rpi * (n : ℝ) * t : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma periodic_exp_two_pi_I (n : ℤ) :
    Periodic (fun t : ℝ => Complex.exp (2 * rpi * I * (n : ℂ) * (t : ℂ))) 1 := by
  intro t
  dsimp only
  have h : (2 : ℂ) * rpi * I * (n : ℂ) * ((t + 1 : ℝ) : ℂ) =
      2 * rpi * I * (n : ℂ) * (t : ℂ) + (n : ℂ) * (2 * rpi * I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma periodic_exp_neg_two_pi_I (n : ℤ) :
    Periodic (fun t : ℝ => Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ))) 1 := by
  intro t
  dsimp only
  have h : (-2 : ℂ) * rpi * I * (n : ℂ) * ((t + 1 : ℝ) : ℂ) =
      -2 * rpi * I * (n : ℂ) * (t : ℂ) + ((-n : ℤ) : ℂ) * (2 * rpi * I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma periodic_intervalIntegrable_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hper : Periodic f 1)
    (hint : IntervalIntegrable f volume 0 1) (a : ℝ) :
    IntervalIntegrable f volume a (a + 1) := by
  have h0 : IntervalIntegrable f volume 0 (0 + 1) := by simpa using hint
  exact (hper.intervalIntegrable_iff (t₁ := 0) (t₂ := a)).mp h0

private lemma fourierCoeff1_translate {f : ℝ → ℂ} (hper : Periodic f 1)
    (hint : IntervalIntegrable f volume 0 1) (h : ℝ) (n : ℤ) :
    fourierCoeff1 (fun t => f (t + h) - f t) n =
      (Complex.exp (2 * rpi * I * (n : ℂ) * (h : ℂ)) - 1) * fourierCoeff1 f n := by
  have hint_mul : IntervalIntegrable
      (fun t : ℝ => Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f t) volume 0 1 :=
    hint.continuousOn_mul (by fun_prop)
  have hint_shift : IntervalIntegrable (fun t : ℝ => f (t + h)) volume 0 1 := by
    have h1 : IntervalIntegrable f volume h (h + 1) :=
      periodic_intervalIntegrable_shift hper hint h
    simpa [add_comm] using h1.comp_add_right h
  have hint_shift_mul : IntervalIntegrable
      (fun t : ℝ => Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f (t + h))
      volume 0 1 :=
    hint_shift.continuousOn_mul (by fun_prop)
  unfold fourierCoeff1
  have hsub : (fun t : ℝ => Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * (f (t + h) - f t)) =
      fun t : ℝ => Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f (t + h) -
        Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f t := by
    ext t; ring
  rw [hsub, intervalIntegral.integral_sub hint_shift_mul hint_mul]
  have hterm :
      ∫ t in (0 : ℝ)..1, Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f (t + h) =
        Complex.exp (2 * rpi * I * (n : ℂ) * (h : ℂ)) *
          ∫ t in (0 : ℝ)..1, Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f t := by
    have hrew : (fun t : ℝ => Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f (t + h)) =
        fun t : ℝ => Complex.exp (2 * rpi * I * (n : ℂ) * (h : ℂ)) *
          (Complex.exp (-2 * rpi * I * (n : ℂ) * ((t + h : ℝ) : ℂ)) * f (t + h)) := by
      ext t
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hrew, intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_comp_add_right
      (fun u : ℝ => Complex.exp (-2 * rpi * I * (n : ℂ) * (u : ℂ)) * f u) h]
    have hper_prod : Periodic
        (fun u : ℝ => Complex.exp (-2 * rpi * I * (n : ℂ) * (u : ℂ)) * f u) 1 :=
      (periodic_exp_neg_two_pi_I n).mul hper
    simpa [zero_add, add_comm] using hper_prod.intervalIntegral_add_eq h 0
  rw [hterm]
  ring

private lemma tendstoUniformly_of_summable_fourierCoeff1 {f : ℝ → ℂ}
    (hper : Periodic f 1) (hcont : Continuous f)
    (hsumm : Summable (fun n : ℤ => ‖fourierCoeff1 f n‖)) :
    TendstoUniformly (fourierPartialSum f) f atTop := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let g : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨hper.lift, continuous_quot_lift _ hcont⟩
  have hg_coe : ∀ x : ℝ, g (x : AddCircle (1 : ℝ)) = f x := fun x => hper.lift_coe x
  have hfc : ∀ n : ℤ, fourierCoeff g n = fourierCoeff1 f n := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral g n 0, zero_add, div_one, one_smul, fourierCoeff1]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [smul_eq_mul, fourier_neg_coe_one, hg_coe]
  have hsum_g : Summable (fourierCoeff g) := by
    refine Summable.of_norm ?_
    simpa [hfc] using hsumm
  have hhas : HasSum (fun n : ℤ => fourierCoeff g n • fourier (T := (1 : ℝ)) n) g :=
    hasSum_fourier_series_of_summable hsum_g
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hhas' : Tendsto (fun s : Finset ℤ => ∑ n ∈ s, fourierCoeff g n • fourier (T := (1 : ℝ)) n)
      atTop (𝓝 g) := hhas
  rw [Metric.tendsto_atTop] at hhas'
  obtain ⟨s₀, hs₀⟩ := hhas' ε hε
  let N₀ : ℕ := s₀.sup Int.natAbs
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun N hN x => ?_⟩
  have hsub : s₀ ⊆ fI (-(N : ℤ)) (N : ℤ) := by
    intro n hn
    rw [Finset.mem_Icc]
    have hle : n.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hn).trans hN
    omega
  have hdist := hs₀ (fI (-(N : ℤ)) (N : ℤ)) hsub
  rw [dist_eq_norm] at hdist ⊢
  have heval : (∑ n ∈ fI (-(N : ℤ)) (N : ℤ), fourierCoeff g n • fourier (T := (1 : ℝ)) n)
      (x : AddCircle (1 : ℝ)) = fourierPartialSum f N x := by
    rw [ContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, hfc n, fourier_coe_one]
  have hle_norm : ‖f x - fourierPartialSum f N x‖ ≤
      ‖(∑ n ∈ fI (-(N : ℤ)) (N : ℤ), fourierCoeff g n • fourier (T := (1 : ℝ)) n) - g‖ := by
    rw [norm_sub_rev, ← hg_coe x, ← heval]
    exact ContinuousMap.norm_coe_le_norm
      ((∑ n ∈ fI (-(N : ℤ)) (N : ℤ), fourierCoeff g n • fourier (T := (1 : ℝ)) n) - g)
      (x : AddCircle (1 : ℝ))
  exact hle_norm.trans_lt hdist

/-! ### Section 2: Dirichlet kernel, Riemann-Lebesgue lemma, and Dini pointwise criterion -/

private lemma two_mul_I_mul_sin (z : ℂ) :
    2 * I * Complex.sin z = Complex.exp (z * I) - Complex.exp (-z * I) := by
  rw [Complex.sin]
  have hi : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hI2]
  ring

private lemma dirichletKernel_eq_sum (N : ℕ) (t : ℝ) :
    (dirichletKernel N t : ℂ) =
      ∑ n ∈ fI (-(N : ℤ)) (N : ℤ),
        Complex.exp (2 * rpi * I * (n : ℂ) * (t : ℂ)) := by
  unfold dirichletKernel
  split_ifs with hsin
  · obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp hsin
    have ht : t = (k : ℝ) := mul_left_cancel₀ pi_pos.ne' (by linarith)
    have hterm : ∀ n : ℤ,
        Complex.exp (2 * rpi * I * (n : ℂ) * (t : ℂ)) = 1 := by
      intro n
      rw [ht]
      have h : (2 : ℂ) * rpi * I * (n : ℂ) * ((k : ℝ) : ℂ) =
          ((n * k : ℤ) : ℂ) * (2 * rpi * I) := by
        push_cast; ring
      rw [h, Complex.exp_int_mul_two_pi_mul_I]
    simp_rw [hterm]
    rw [Finset.sum_const, Int.card_Icc]
    have hcard : (N : ℤ) + 1 - -(N : ℤ) = (2 * N + 1 : ℕ) := by omega
    rw [hcard, Int.toNat_natCast]
    push_cast
    ring
  · have hsin_c : Complex.sin ((rpi * t : ℝ) : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sin]
      exact Complex.ofReal_ne_zero.mpr hsin
    have hden : Complex.exp (I * rpi * t) - Complex.exp (-I * rpi * t) =
        2 * I * Complex.sin ((rpi * t : ℝ) : ℂ) := by
      rw [two_mul_I_mul_sin]
      congr 2 <;> push_cast <;> ring
    have hdenom : Complex.exp (I * rpi * t) - Complex.exp (-I * rpi * t) ≠ 0 := by
      rw [hden]
      exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsin_c
    have htelescope :
        (Complex.exp (I * rpi * t) - Complex.exp (-I * rpi * t)) *
          ∑ n ∈ fI (-(N : ℤ)) (N : ℤ),
            Complex.exp (2 * rpi * I * (n : ℂ) * (t : ℂ)) =
          Complex.exp ((2 * (N : ℂ) + 1) * I * rpi * t) -
            Complex.exp (-(2 * (N : ℂ) + 1) * I * rpi * t) := by
      rw [Finset.mul_sum]
      have hrew : ∀ n : ℤ,
          (Complex.exp (I * rpi * t) - Complex.exp (-I * rpi * t)) *
            Complex.exp (2 * rpi * I * (n : ℂ) * (t : ℂ)) =
          Complex.exp ((2 * (n : ℂ) + 1) * I * rpi * t) -
            Complex.exp ((2 * ((n - 1 : ℤ) : ℂ) + 1) * I * rpi * t) := by
        intro n
        rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
        congr 2 <;> push_cast <;> ring
      simp_rw [hrew]
      let g : ℤ → ℂ := fun m => Complex.exp ((2 * (m : ℂ) + 1) * I * rpi * t)
      have hbij : ∑ n ∈ fI (-(N : ℤ)) (N : ℤ), (g n - g (n - 1)) =
          ∑ k ∈ fr (2 * N + 1), (g (-(N : ℤ) + k) - g (-(N : ℤ) + k - 1)) := by
        refine Finset.sum_bij (fun n _ => (n + N).toNat) ?_ ?_ ?_ ?_
        · intro n hn
          rw [Finset.mem_Icc] at hn
          rw [Finset.mem_range]
          omega
        · intro n₁ hn₁ n₂ hn₂ h
          rw [Finset.mem_Icc] at hn₁ hn₂
          omega
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨-(N : ℤ) + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn
          rw [Finset.mem_Icc] at hn
          have h1 : -(N : ℤ) + ↑(n + (N : ℤ)).toNat = n := by omega
          rw [h1]
      change ∑ n ∈ fI (-(N : ℤ)) (N : ℤ), (g n - g (n - 1)) = _
      rw [hbij]
      have htel : ∀ m : ℕ,
          ∑ k ∈ fr m, (g (-(N : ℤ) + k) - g (-(N : ℤ) + k - 1)) =
            g (-(N : ℤ) + m - 1) - g (-(N : ℤ) - 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have h1 : -(N : ℤ) + ↑(m + 1) - 1 = -(N : ℤ) + ↑m := by omega
          rw [h1]
          ring
      rw [htel (2 * N + 1)]
      have hhi : -(N : ℤ) + ↑(2 * N + 1) - 1 = (N : ℤ) := by omega
      rw [hhi]
      simp only [g]
      congr 2
      push_cast
      ring
    have hnum : Complex.exp ((2 * (N : ℂ) + 1) * I * rpi * t) -
        Complex.exp (-(2 * (N : ℂ) + 1) * I * rpi * t) =
        2 * I * Complex.sin (((2 * (N : ℝ) + 1) * rpi * t : ℝ) : ℂ) := by
      rw [two_mul_I_mul_sin]
      congr 2 <;> push_cast <;> ring
    have hdiv : ∑ n ∈ fI (-(N : ℤ)) (N : ℤ),
        Complex.exp (2 * rpi * I * (n : ℂ) * (t : ℂ)) =
        (Complex.exp ((2 * (N : ℂ) + 1) * I * rpi * t) -
          Complex.exp (-(2 * (N : ℂ) + 1) * I * rpi * t)) /
        (Complex.exp (I * rpi * t) - Complex.exp (-I * rpi * t)) :=
      eq_div_of_mul_eq hdenom (by rw [mul_comm]; exact htelescope)
    rw [hdiv, hnum, hden, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    rw [← Complex.ofReal_sin, ← Complex.ofReal_sin, ← Complex.ofReal_div]

private lemma continuous_dirichletKernel (N : ℕ) : Continuous (dirichletKernel N) := by
  have hc : Continuous (fun t : ℝ => (dirichletKernel N t : ℂ)) := by
    simp_rw [dirichletKernel_eq_sum]
    fun_prop
  exact Complex.continuous_re.comp hc

private lemma dirichletKernel_neg (N : ℕ) (t : ℝ) : dirichletKernel N (-t) = dirichletKernel N t := by
  unfold dirichletKernel
  simp [mul_neg, sin_neg]

private lemma dirichletKernel_periodic (N : ℕ) : Periodic (dirichletKernel N) 1 := by
  intro t
  apply Complex.ofReal_injective
  rw [dirichletKernel_eq_sum, dirichletKernel_eq_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  exact periodic_exp_two_pi_I n t

private lemma abs_dirichletKernel_le (N : ℕ) (t : ℝ) :
    |dirichletKernel N t| ≤ (2 * N + 1 : ℝ) := by
  have h1 : |dirichletKernel N t| = ‖(dirichletKernel N t : ℂ)‖ := by
    rw [Complex.norm_real, norm_eq_abs]
  rw [h1, dirichletKernel_eq_sum]
  calc
    ‖∑ n ∈ fI (-(N : ℤ)) (N : ℤ),
        Complex.exp (2 * rpi * I * (n : ℂ) * (t : ℂ))‖
      ≤ ∑ n ∈ fI (-(N : ℤ)) (N : ℤ),
          ‖Complex.exp (2 * rpi * I * (n : ℂ) * (t : ℂ))‖ := norm_sum_le _ _
    _ = ∑ _n ∈ fI (-(N : ℤ)) (N : ℤ), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have h : (2 : ℂ) * rpi * I * (n : ℂ) * (t : ℂ) =
            ((2 * rpi * (n : ℝ) * t : ℝ) : ℂ) * I := by push_cast; ring
        rw [h, Complex.norm_exp_ofReal_mul_I]
    _ = (2 * N + 1 : ℝ) := by
        rw [Finset.sum_const, Int.card_Icc]
        have hcard : (N : ℤ) + 1 - -(N : ℤ) = (2 * N + 1 : ℕ) := by omega
        rw [hcard, Int.toNat_natCast, nsmul_eq_mul, mul_one]
        push_cast; ring

private lemma integral_exp_two_pi_I_zero_one (n : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (2 * rpi * I * (n : ℂ) * (t : ℂ)) =
      if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    simp
  · have hc : (2 : ℂ) * rpi * I * (n : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr pi_pos.ne'
      · exact Int.cast_ne_zero.mpr hn
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp (2 * rpi * I * (n : ℂ) * (s : ℂ)) /
          (2 * rpi * I * (n : ℂ)))
          (Complex.exp (2 * rpi * I * (n : ℂ) * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => (2 : ℂ) * rpi * I * (n : ℂ) * (s : ℂ))
          (2 * rpi * I * (n : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
          (2 * rpi * I * (n : ℂ))
      have h2 := (h1.cexp).div_const (2 * rpi * I * (n : ℂ))
      simpa [mul_div_cancel_right₀ _ hc] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ =>
        Complex.exp (2 * rpi * I * (n : ℂ) * (x : ℂ))).intervalIntegrable 0 1)]
    have h1 : Complex.exp (2 * rpi * I * (n : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      have : (2 : ℂ) * rpi * I * (n : ℂ) * ((1 : ℝ) : ℂ) =
          (n : ℂ) * (2 * rpi * I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [h1]
    simp

private lemma integral_dirichletKernel (N : ℕ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2), (dirichletKernel N t : ℂ) = 1 := by
  have hper : Periodic (fun t : ℝ => (dirichletKernel N t : ℂ)) 1 := fun t => by
    dsimp only; rw [dirichletKernel_periodic N t]
  have hshift : ∫ t in (-1 / 2 : ℝ)..(1 / 2), (dirichletKernel N t : ℂ) =
      ∫ t in (0 : ℝ)..1, (dirichletKernel N t : ℂ) := by
    have := hper.intervalIntegral_add_eq (-1 / 2) 0
    have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [h1, zero_add] at this
    exact this
  rw [hshift]
  simp_rw [dirichletKernel_eq_sum]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [integral_exp_two_pi_I_zero_one]
    rw [Finset.sum_ite_eq']
    simp
  · intro n _
    exact (by fun_prop : Continuous fun t : ℝ =>
      Complex.exp (2 * rpi * I * (n : ℂ) * (t : ℂ))).intervalIntegrable _ _

private lemma part1_dirichlet_repr (f : ℝ → ℂ) (hper : Periodic f 1)
    (hint : IntervalIntegrable f volume 0 1) (N : ℕ) (x : ℝ) :
    fourierPartialSum f N x - f x =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2), (f (x + t) - f x) * (dirichletKernel N t : ℂ) := by
  have hS : fourierPartialSum f N x =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2), f (x + t) * (dirichletKernel N t : ℂ) := by
    unfold fourierPartialSum fourierCoeff1
    have hmul : ∀ n : ℤ,
        (∫ u in (0 : ℝ)..1, Complex.exp (-2 * rpi * I * (n : ℂ) * (u : ℂ)) * f u) *
          Complex.exp (2 * rpi * I * (n : ℂ) * (x : ℂ)) =
        ∫ u in (0 : ℝ)..1, f u * Complex.exp (2 * rpi * I * (n : ℂ) * ((x - u : ℝ) : ℂ)) := by
      intro n
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [mul_comm (Complex.exp _) (f u), mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
    simp_rw [hmul]
    rw [← intervalIntegral.integral_finsetSum]
    · simp_rw [← Finset.mul_sum, ← dirichletKernel_eq_sum]
      have hrew : (fun u : ℝ => f u * (dirichletKernel N (x - u) : ℂ)) =
          fun u => f u * (dirichletKernel N (u - x) : ℂ) := by
        ext u
        rw [← dirichletKernel_neg N (x - u), neg_sub]
      rw [hrew]
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun u : ℝ => f u * (dirichletKernel N (u - x) : ℂ)) x (a := -x) (b := 1 - x)
      simp only [add_neg_cancel, add_sub_cancel] at hcomp
      rw [← hcomp]
      have hsimp : (fun t : ℝ => f (x + t) * (dirichletKernel N (x + t - x) : ℂ)) =
          fun t => f (x + t) * (dirichletKernel N t : ℂ) := by
        ext t; simp
      rw [hsimp]
      have hper_prod : Periodic (fun t : ℝ => f (x + t) * (dirichletKernel N t : ℂ)) 1 := by
        intro t
        dsimp only
        have h1 : x + (t + 1) = (x + t) + 1 := by ring
        rw [h1, hper (x + t), dirichletKernel_periodic N t]
      have hshift := hper_prod.intervalIntegral_add_eq (-x) (-1 / 2)
      have h1 : -x + 1 = 1 - x := by ring
      have h2 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      rw [h1, h2] at hshift
      exact hshift
    · intro n _
      refine hint.mul_continuousOn ?_
      fun_prop
  have hint_shift : IntervalIntegrable (fun t => f (x + t)) volume (-1 / 2) (1 / 2) := by
    have h1 : IntervalIntegrable f volume (x + (-1 / 2)) ((x + (-1 / 2)) + 1) :=
      periodic_intervalIntegrable_shift hper hint (x + (-1 / 2))
    have h2 : IntervalIntegrable (fun t => f (x + t)) volume ((x + (-1 / 2)) - x) (((x + (-1 / 2)) + 1) - x) :=
      h1.comp_add_left x
    have ha : (x + (-1 / 2)) - x = (-1 / 2 : ℝ) := by ring
    have hb : ((x + (-1 / 2)) + 1) - x = (1 / 2 : ℝ) := by ring
    rwa [ha, hb] at h2
  have hint1 : IntervalIntegrable (fun t => f (x + t) * (dirichletKernel N t : ℂ)) volume (-1 / 2) (1 / 2) :=
    hint_shift.mul_continuousOn (Complex.continuous_ofReal.comp (continuous_dirichletKernel N)).continuousOn
  have hint2 : IntervalIntegrable (fun t => f x * (dirichletKernel N t : ℂ)) volume (-1 / 2) (1 / 2) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_dirichletKernel N))).intervalIntegrable _ _
  rw [hS]
  have hfx : f x = ∫ t in (-1 / 2 : ℝ)..(1 / 2), f x * (dirichletKernel N t : ℂ) := by
    rw [intervalIntegral.integral_const_mul, integral_dirichletKernel, mul_one]
  conv_lhs => rw [hfx]
  rw [← intervalIntegral.integral_sub hint1 hint2]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

private lemma tendsto_intervalIntegral_exp_cocompact {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℂ) :
    Tendsto (fun ω : ℝ => ∫ t in a..b, Complex.exp (-2 * rpi * I * (ω : ℂ) * (t : ℂ)) * g t)
      (cocompact ℝ) (𝓝 0) := by
  let G : ℝ → ℂ := (Ioc a b).indicator g
  have hRL := Real.tendsto_integral_exp_smul_cocompact G
  refine hRL.congr fun ω => ?_
  rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
  congr 1 with t
  by_cases ht : t ∈ Ioc a b
  · simp only [G, Set.indicator_of_mem ht, Circle.smul_def, fourierChar_apply, smul_eq_mul]
    congr 2
    push_cast
    ring
  · simp [G, Set.indicator_of_notMem ht]

private lemma part2_riemann_lebesgue (f : ℝ → ℂ) (_hint : IntervalIntegrable f volume 0 1) :
    Tendsto (fourierCoeff1 f) (cocompact ℤ) (𝓝 0) := by
  have hRL := tendsto_intervalIntegral_exp_cocompact zero_le_one f
  have hbot : Tendsto (Int.cast : ℤ → ℝ) atBot atBot := by
    rw [Filter.tendsto_atBot_atBot]
    intro b
    refine ⟨⌊b⌋, fun n hn => ?_⟩
    exact (show (n : ℝ) ≤ (⌊b⌋ : ℝ) by exact_mod_cast hn).trans (Int.floor_le b)
  have hcomp : Tendsto (Int.cast : ℤ → ℝ) (cocompact ℤ) (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop, cocompact_eq_atBot_atTop]
    exact (hbot.mono_right le_sup_left).sup
      (tendsto_intCast_atTop_atTop.mono_right le_sup_right)
  exact (hRL.comp hcomp).congr fun _ => rfl

private lemma tendsto_intervalIntegral_sin_mul {g : ℝ → ℂ}
    (hg : IntervalIntegrable g volume (-1 / 2) (1 / 2)) :
    Tendsto (fun N : ℕ => ∫ t in (-1 / 2 : ℝ)..(1 / 2),
      g t * (sin ((2 * (N : ℝ) + 1) * rpi * t) : ℂ)) atTop (𝓝 0) := by
  have hRL := tendsto_intervalIntegral_exp_cocompact (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) g
  have hlin : Tendsto (fun N : ℕ => ((2 * (N : ℝ) + 1) / 2 : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun N : ℕ => 2 * (N : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two
    have h2 : Tendsto (fun N : ℕ => 2 * (N : ℝ) + 1) atTop atTop :=
      h1.atTop_add tendsto_const_nhds
    exact h2.atTop_div_const zero_lt_two
  have hpos : Tendsto (fun N : ℕ => ((2 * (N : ℝ) + 1) / 2 : ℝ)) atTop (cocompact ℝ) :=
    hlin.mono_right atTop_le_cocompact
  have hneg : Tendsto (fun N : ℕ => -((2 * (N : ℝ) + 1) / 2 : ℝ)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp hlin).mono_right atBot_le_cocompact
  have hI1 := hRL.comp hneg
  have hI2 := hRL.comp hpos
  have hcomb : Tendsto (fun N : ℕ =>
      (1 / (2 * I)) *
        ((∫ t in (-1 / 2 : ℝ)..(1 / 2),
            Complex.exp (-2 * rpi * I * (-((2 * (N : ℝ) + 1) / 2 : ℝ) : ℂ) * (t : ℂ)) * g t) -
         (∫ t in (-1 / 2 : ℝ)..(1 / 2),
            Complex.exp (-2 * rpi * I * (((2 * (N : ℝ) + 1) / 2 : ℝ) : ℂ) * (t : ℂ)) * g t)))
      atTop (𝓝 0) := by
    have := (hI1.sub hI2).const_mul (1 / (2 * I))
    simpa using this
  refine hcomb.congr fun N => ?_
  have hint1 : IntervalIntegrable
      (fun t : ℝ => Complex.exp (-2 * rpi * I * (-((2 * (N : ℝ) + 1) / 2 : ℝ) : ℂ) * (t : ℂ)) * g t)
      volume (-1 / 2) (1 / 2) :=
    hg.continuousOn_mul (by fun_prop)
  have hint2 : IntervalIntegrable
      (fun t : ℝ => Complex.exp (-2 * rpi * I * (((2 * (N : ℝ) + 1) / 2 : ℝ) : ℂ) * (t : ℂ)) * g t)
      volume (-1 / 2) (1 / 2) :=
    hg.continuousOn_mul (by fun_prop)
  rw [← intervalIntegral.integral_sub hint1 hint2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hi : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hsin : (sin ((2 * (N : ℝ) + 1) * rpi * t) : ℂ) =
      (1 / (2 * I)) *
        (Complex.exp (-2 * rpi * I * (-((2 * (N : ℝ) + 1) / 2 : ℝ) : ℂ) * (t : ℂ)) -
         Complex.exp (-2 * rpi * I * (((2 * (N : ℝ) + 1) / 2 : ℝ) : ℂ) * (t : ℂ))) := by
    rw [Complex.ofReal_sin, eq_comm]
    have h2 := two_mul_I_mul_sin (((2 * (N : ℝ) + 1) * rpi * t : ℝ) : ℂ)
    have he1 : (((2 * (N : ℝ) + 1) * rpi * t : ℝ) : ℂ) * I =
        -2 * rpi * I * (-((2 * (N : ℝ) + 1) / 2 : ℝ) : ℂ) * (t : ℂ) := by
      push_cast; ring
    have he2 : -(((2 * (N : ℝ) + 1) * rpi * t : ℝ) : ℂ) * I =
        -2 * rpi * I * (((2 * (N : ℝ) + 1) / 2 : ℝ) : ℂ) * (t : ℂ) := by
      push_cast; ring
    rw [he1, he2] at h2
    rw [← h2]
    field_simp [hi]
  rw [hsin]
  ring

private lemma two_mul_le_sin_pi (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    2 * t ≤ sin (rpi * t) := by
  have h1 := mul_le_sin (mul_nonneg pi_pos.le ht0)
    (by nlinarith [pi_pos])
  have hpi : rpi ≠ 0 := pi_pos.ne'
  have h2 : 2 / rpi * (rpi * t) = 2 * t := by field_simp [hpi]
  linarith

private lemma two_mul_abs_le_abs_sin_pi {t : ℝ} (ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    2 * |t| ≤ |sin (rpi * t)| := by
  have habs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have h := two_mul_le_sin_pi |t| (abs_nonneg t) habs
  have hsin : |sin (rpi * t)| = sin (rpi * |t|) := by
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg pi_pos.le ht0) (by nlinarith [pi_pos, ht.2]))]
    · rw [abs_of_neg ht0, mul_neg, sin_neg]
      have hpos : 0 ≤ sin (rpi * (-t)) :=
        sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg pi_pos.le (neg_nonneg.mpr ht0.le))
          (by nlinarith [pi_pos, ht.1])
      have hneg : sin (rpi * t) ≤ 0 := by
        have := sin_neg (rpi * t)
        rw [← mul_neg] at this
        linarith
      exact abs_of_nonpos hneg
  rw [hsin]
  exact h

private lemma part3_dini_pointwise (f : ℝ → ℂ) (hper : Periodic f 1)
    (hint : IntervalIntegrable f volume 0 1) (x : ℝ)
    (hdini : IntervalIntegrable (fun t : ℝ => (f (x + t) - f x) / (t : ℂ)) volume (-1 / 2) (1 / 2)) :
    Tendsto (fun N : ℕ => fourierPartialSum f N x) atTop (𝓝 (f x)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  let w : ℝ → ℂ := fun t => if t = 0 then (1 / rpi : ℂ) else ((t / sin (rpi * t) : ℝ) : ℂ)
  have hw_meas : AEStronglyMeasurable w (volume.restrict (uIoc (-1 / 2 : ℝ) (1 / 2))) := by
    have hmeas : Measurable (fun t : ℝ => ((t / sin (rpi * t) : ℝ) : ℂ)) := by fun_prop
    exact (Measurable.ite (measurableSet_singleton 0) measurable_const hmeas).aestronglyMeasurable
  have hw_bdd : ∀ᵐ t ∂(volume.restrict (uIoc (-1 / 2 : ℝ) (1 / 2))), ‖w t‖ ≤ (1 / 2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have ht_icc : t ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
      rw [uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at ht
      exact ⟨ht.1.le, ht.2⟩
    unfold w
    split_ifs with ht0
    · rw [one_div, norm_inv, Complex.norm_real, norm_eq_abs, abs_of_pos pi_pos, ← one_div]
      have hpi2 : (2 : ℝ) ≤ rpi := by linarith [pi_gt_three]
      exact (one_div_le_one_div pi_pos two_pos).mpr hpi2
    · rw [Complex.norm_real, norm_eq_abs, abs_div]
      have h2 := two_mul_abs_le_abs_sin_pi ht_icc
      have hsin_pos : 0 < |sin (rpi * t)| :=
        (mul_pos two_pos (abs_pos.mpr ht0)).trans_le h2
      rw [div_le_iff₀ hsin_pos]
      linarith
  let g : ℝ → ℂ := fun t => ((f (x + t) - f x) / (t : ℂ)) * w t
  have hg_int : IntervalIntegrable g volume (-1 / 2) (1 / 2) := by
    rw [intervalIntegrable_iff] at hdini ⊢
    have h1 := hdini.bdd_mul hw_meas hw_bdd
    exact h1.congr (Eventually.of_forall fun t => by simp [g, mul_comm])
  have hRL := tendsto_intervalIntegral_sin_mul hg_int
  refine hRL.congr fun N => ?_
  rw [part1_dirichlet_repr f hper hint N x]
  refine intervalIntegral.integral_congr_ae ?_
  have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne0] with t ht0 ht_mem
  rw [uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at ht_mem
  have ht_icc : t ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨ht_mem.1.le, ht_mem.2⟩
  have hsin_ne : sin (rpi * t) ≠ 0 := by
    have h2 := two_mul_abs_le_abs_sin_pi ht_icc
    exact abs_pos.mp ((mul_pos two_pos (abs_pos.mpr ht0)).trans_le h2)
  simp only [g, w, if_neg ht0, dirichletKernel, if_neg hsin_ne]
  have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
  have hs_c : (sin (rpi * t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
  push_cast
  field_simp [ht_c, hs_c]

/-! ### Section 3: Dini-Lipschitz and Hölder uniform convergence -/

private lemma modulusOfContinuity_bddAbove {f : ℝ → ℂ} (hper : Periodic f 1)
    (hcont : Continuous f) (δ : ℝ) :
    BddAbove {r : ℝ | ∃ x h : ℝ, |h| ≤ δ ∧ r = ‖f (x + h) - f x‖} := by
  obtain ⟨M, _, hM⟩ := periodic_bounded_of_continuous hper hcont
  refine ⟨2 * M, ?_⟩
  rintro r ⟨x, h, _, rfl⟩
  calc ‖f (x + h) - f x‖ ≤ ‖f (x + h)‖ + ‖f x‖ := norm_sub_le _ _
    _ ≤ M + M := add_le_add (hM _) (hM _)
    _ = 2 * M := by ring

private lemma modulusOfContinuity_nonneg {f : ℝ → ℂ} (hper : Periodic f 1)
    (hcont : Continuous f) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ modulusOfContinuity f δ := by
  refine le_csSup (modulusOfContinuity_bddAbove hper hcont δ) ?_
  exact ⟨0, 0, by simpa using hδ, by simp⟩

private lemma norm_sub_le_modulusOfContinuity {f : ℝ → ℂ} (hper : Periodic f 1)
    (hcont : Continuous f) {δ : ℝ} (x h : ℝ) (hh : |h| ≤ δ) :
    ‖f (x + h) - f x‖ ≤ modulusOfContinuity f δ :=
  le_csSup (modulusOfContinuity_bddAbove hper hcont δ) ⟨x, h, hh, rfl⟩

private lemma modulusOfContinuity_mono {f : ℝ → ℂ} (hper : Periodic f 1)
    (hcont : Continuous f) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hle : δ₁ ≤ δ₂) :
    modulusOfContinuity f δ₁ ≤ modulusOfContinuity f δ₂ := by
  refine csSup_le ⟨0, 0, 0, by simpa using hδ₁, by simp⟩ ?_
  rintro r ⟨x, h, hh, rfl⟩
  exact norm_sub_le_modulusOfContinuity hper hcont x h (hh.trans hle)

private lemma modulusOfContinuity_two_mul {f : ℝ → ℂ} (hper : Periodic f 1)
    (hcont : Continuous f) {δ : ℝ} (hδ : 0 ≤ δ) :
    modulusOfContinuity f (2 * δ) ≤ 2 * modulusOfContinuity f δ := by
  refine csSup_le ⟨0, 0, 0, by simpa using mul_nonneg zero_le_two hδ, by simp⟩ ?_
  rintro r ⟨x, h, hh, rfl⟩
  have hh2 : |h / 2| ≤ δ := by
    rw [abs_div, abs_two, div_le_iff₀ two_pos]
    linarith
  have hsplit : f (x + h) - f x = (f ((x + h / 2) + h / 2) - f (x + h / 2)) + (f (x + h / 2) - f x) := by
    have : x + h / 2 + h / 2 = x + h := by ring
    rw [this]; ring
  rw [hsplit]
  calc ‖(f ((x + h / 2) + h / 2) - f (x + h / 2)) + (f (x + h / 2) - f x)‖
      ≤ ‖f ((x + h / 2) + h / 2) - f (x + h / 2)‖ + ‖f (x + h / 2) - f x‖ := norm_add_le _ _
    _ ≤ modulusOfContinuity f δ + modulusOfContinuity f δ :=
        add_le_add (norm_sub_le_modulusOfContinuity hper hcont _ _ hh2)
          (norm_sub_le_modulusOfContinuity hper hcont _ _ hh2)
    _ = 2 * modulusOfContinuity f δ := by ring

private lemma exists_delta_modulusOfContinuity_lt {f : ℝ → ℂ} (hper : Periodic f 1)
    (hcont : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ modulusOfContinuity f (2 * δ) ≤ ε := by
  have huc := Metric.uniformContinuous_iff.mp (periodic_uniformContinuous_of_continuous hper hcont)
  obtain ⟨η, hη, hη_prop⟩ := huc ε hε
  let δ : ℝ := min (1 / 4) (η / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  refine ⟨δ, hδ_pos, hδ_le, ?_⟩
  refine csSup_le ⟨0, 0, 0, by simpa using mul_nonneg zero_le_two hδ_pos.le, by simp⟩ ?_
  rintro r ⟨x, h, hh, rfl⟩
  have hdist : dist (x + h) x < η := by
    rw [dist_eq, add_sub_cancel_left]
    have hδ_eta : δ ≤ η / 4 := min_le_right _ _
    linarith
  have hlt := hη_prop hdist
  rw [dist_eq_norm] at hlt
  exact hlt.le

private lemma integral_inv_sin_sub_shift_le {h a b : ℝ} (hh : 0 < h) (ha : h ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1 / 2 - h) :
    ∫ t in a..b, (1 / sin (rpi * t) - 1 / sin (rpi * (t + h))) ≤ h / (2 * a) := by
  have ha_pos : 0 < a := hh.trans_le ha
  have hc1 : ContinuousOn (fun t : ℝ => 1 / sin (rpi * t)) (uIcc a (b + h)) := by
    refine continuousOn_const.div (continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn ?_
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    have h2 := two_mul_le_sin_pi t (by linarith [ht.1]) (by linarith [ht.2])
    exact (by linarith [ht.1] : 0 < sin (rpi * t)).ne'
  have hi_ab : IntervalIntegrable (fun t : ℝ => 1 / sin (rpi * t)) volume a b :=
    (hc1.mono (by rw [uIcc_of_le hab, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
  have hi_aah : IntervalIntegrable (fun t : ℝ => 1 / sin (rpi * t)) volume a (a + h) :=
    (hc1.mono (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
  have hi_bbh : IntervalIntegrable (fun t : ℝ => 1 / sin (rpi * t)) volume b (b + h) :=
    (hc1.mono (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left hab)).intervalIntegrable
  have hi_ahbh : IntervalIntegrable (fun t : ℝ => 1 / sin (rpi * t)) volume (a + h) (b + h) :=
    (hc1.mono (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left (by linarith))).intervalIntegrable
  have hi_shift : IntervalIntegrable (fun t : ℝ => 1 / sin (rpi * (t + h))) volume a b := by
    simpa using hi_ahbh.comp_add_right h
  rw [intervalIntegral.integral_sub hi_ab hi_shift,
    intervalIntegral.integral_comp_add_right (fun u => 1 / sin (rpi * u)) h]
  have h1 := intervalIntegral.integral_add_adjacent_intervals hi_ab hi_bbh
  have h2 := intervalIntegral.integral_add_adjacent_intervals hi_aah hi_ahbh
  have htel : (∫ t in a..b, 1 / sin (rpi * t)) - (∫ t in (a + h)..(b + h), 1 / sin (rpi * t)) =
      (∫ t in a..(a + h), 1 / sin (rpi * t)) - (∫ t in b..(b + h), 1 / sin (rpi * t)) := by
    linarith
  rw [htel]
  have hnonneg : 0 ≤ ∫ t in b..(b + h), 1 / sin (rpi * t) := by
    refine intervalIntegral.integral_nonneg (by linarith) fun t ht => ?_
    have h2 := two_mul_le_sin_pi t (by linarith [ht.1]) (by linarith [ht.2])
    exact div_nonneg zero_le_one (by linarith [ht.1])
  have htop : ∫ t in a..(a + h), 1 / sin (rpi * t) ≤ h / (2 * a) := by
    calc ∫ t in a..(a + h), 1 / sin (rpi * t)
        ≤ ∫ _t in a..(a + h), (1 / (2 * a) : ℝ) := by
          refine intervalIntegral.integral_mono_on (by linarith) hi_aah intervalIntegrable_const fun t ht => ?_
          have h2 := two_mul_le_sin_pi t (by linarith [ht.1]) (by linarith [ht.2])
          exact one_div_le_one_div_of_le (by linarith) (by linarith [ht.1])
      _ = h / (2 * a) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  linarith

private lemma intervalIntegrable_inv_sin_diff {h a b : ℝ} (hh : 0 < h) (ha : h ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1 / 2 - h) :
    IntervalIntegrable (fun t : ℝ => 1 / sin (rpi * t) - 1 / sin (rpi * (t + h)))
      volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  refine (continuousOn_const.div (continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn ?_).sub
    (continuousOn_const.div (continuous_sin.comp (continuous_const.mul (continuous_id.add continuous_const))).continuousOn ?_)
  · intro t ht; rw [uIcc_of_le hab] at ht
    have h2 := two_mul_le_sin_pi t (by linarith [ht.1]) (by linarith [ht.2])
    exact (by linarith [ht.1] : 0 < sin (rpi * t)).ne'
  · intro t ht; rw [uIcc_of_le hab] at ht
    have h2 := two_mul_le_sin_pi (t + h) (by linarith [ht.1]) (by linarith [ht.2])
    exact (by linarith [ht.1] : 0 < sin (rpi * (t + h))).ne'

private lemma inv_sin_sub_shift_nonneg {h t : ℝ} (hh : 0 < h) (ht1 : 0 < t) (ht2 : t ≤ 1 / 2 - h) :
    0 ≤ 1 / sin (rpi * t) - 1 / sin (rpi * (t + h)) := by
  have h1 := two_mul_le_sin_pi t ht1.le (by linarith)
  have hm : sin (rpi * t) ≤ sin (rpi * (t + h)) :=
    sin_le_sin_of_le_of_le_pi_div_two
      (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) hm)

private lemma dini_lipschitz_pieceC {f : ℝ → ℂ} (hper : Periodic f 1)
    (hcont : Continuous f) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y : ℝ, ‖f y‖ ≤ M)
    {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ_lo : 1 / (2 * (N : ℝ) + 1) ≤ δ) (hδ_hi : δ ≤ 1 / 4) (x : ℝ) :
    ‖∫ t in (1 / (2 * (N : ℝ) + 1))..(1 / 2 - 1 / (2 * (N : ℝ) + 1)),
        ((f (x + t) - f x) / (sin (rpi * t) : ℂ) -
         (f (x + (t + 1 / (2 * (N : ℝ) + 1))) - f x) /
           (sin (rpi * (t + 1 / (2 * (N : ℝ) + 1))) : ℂ)) *
        (sin ((2 * (N : ℝ) + 1) * rpi * t) : ℂ)‖ ≤
      (1 / 2) * modulusOfContinuity f (1 / (2 * (N : ℝ) + 1)) * log (2 * (N : ℝ) + 1) +
      (1 / 2) * modulusOfContinuity f (2 * δ) +
      M * (1 / (2 * (N : ℝ) + 1)) / δ := by
  let h : ℝ := 1 / (2 * (N : ℝ) + 1)
  have hMN_pos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have hh_pos : 0 < h := one_div_pos.mpr hMN_pos
  have hh_le_fifth : h ≤ 1 / 5 := by
    show 1 / (2 * (N : ℝ) + 1) ≤ 1 / 5
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hδ_pos : 0 < δ := hh_pos.trans_le hδ_lo
  have hhalf_sub : δ ≤ 1 / 2 - h := by linarith
  have hle_end : h ≤ 1 / 2 - h := by linarith
  let g : ℝ → ℂ := fun t => f (x + t) - f x
  have hg_cont : Continuous g := (hcont.comp (continuous_const.add continuous_id)).sub continuous_const
  have hg_bound : ∀ t : ℝ, ‖g t‖ ≤ 2 * M := fun t => by
    calc ‖f (x + t) - f x‖ ≤ ‖f (x + t)‖ + ‖f x‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hM _) (hM _)
      _ = 2 * M := by ring
  have hi_invt : IntervalIntegrable (fun t : ℝ => modulusOfContinuity f h * (1 / (2 * t))) volume h (1 / 2 - h) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (continuousOn_const.div (continuousOn_const.mul continuousOn_id) ?_)
    intro t ht; rw [uIcc_of_le hle_end] at ht; linarith [ht.1]
  have hi_g_sin : ∀ a b : ℝ, h ≤ a → a ≤ b → b ≤ 1 / 2 - h →
      IntervalIntegrable (fun t : ℝ => ‖g (t + h)‖ * (1 / sin (rpi * t) - 1 / sin (rpi * (t + h))))
        volume a b := by
    intro a b ha hab hb
    exact (intervalIntegrable_inv_sin_diff hh_pos ha hab hb).continuousOn_mul
      (hg_cont.comp (continuous_id.add continuous_const)).norm.continuousOn
  have hi_lhs : IntervalIntegrable (fun t : ℝ =>
      ((g t) / (sin (rpi * t) : ℂ) - (g (t + h)) / (sin (rpi * (t + h)) : ℂ)) *
        (sin ((2 * (N : ℝ) + 1) * rpi * t) : ℂ)) volume h (1 / 2 - h) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ((hg_cont.continuousOn.div
      (Complex.continuous_ofReal.comp (continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn ?_).sub
      ((hg_cont.comp (continuous_id.add continuous_const)).continuousOn.div
      (Complex.continuous_ofReal.comp (continuous_sin.comp (continuous_const.mul (continuous_id.add continuous_const)))).continuousOn ?_)).mul
      (Complex.continuous_ofReal.comp (continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn
    · intro t ht; rw [uIcc_of_le hle_end] at ht
      have h2 := two_mul_le_sin_pi t (by linarith [ht.1]) (by linarith [ht.2])
      exact Complex.ofReal_ne_zero.mpr (by linarith [ht.1] : 0 < sin (rpi * t)).ne'
    · intro t ht; rw [uIcc_of_le hle_end] at ht
      have h2 := two_mul_le_sin_pi (t + h) (by linarith [ht.1]) (by linarith [ht.2])
      exact Complex.ofReal_ne_zero.mpr (by linarith [ht.1] : 0 < sin (rpi * (t + h))).ne'
  have hnorm_le : ‖∫ t in h..(1 / 2 - h),
      ((g t) / (sin (rpi * t) : ℂ) - (g (t + h)) / (sin (rpi * (t + h)) : ℂ)) *
        (sin ((2 * (N : ℝ) + 1) * rpi * t) : ℂ)‖ ≤
      (∫ t in h..(1 / 2 - h), modulusOfContinuity f h * (1 / (2 * t))) +
      ∫ t in h..(1 / 2 - h), ‖g (t + h)‖ * (1 / sin (rpi * t) - 1 / sin (rpi * (t + h))) := by
    rw [← intervalIntegral.integral_add hi_invt (hi_g_sin h (1 / 2 - h) le_rfl hle_end le_rfl)]
    refine (intervalIntegral.norm_integral_le_integral_norm hle_end).trans ?_
    refine intervalIntegral.integral_mono_on hle_end hi_lhs.norm
      (hi_invt.add (hi_g_sin h (1 / 2 - h) le_rfl hle_end le_rfl)) fun t ht => ?_
    have ht_pos : 0 < t := hh_pos.trans_le ht.1
    have hsin1_ge : 2 * t ≤ sin (rpi * t) := two_mul_le_sin_pi t ht_pos.le (by linarith [ht.2])
    have hsin1_pos : 0 < sin (rpi * t) := by linarith
    have hsin2_ge : 2 * (t + h) ≤ sin (rpi * (t + h)) :=
      two_mul_le_sin_pi (t + h) (by linarith) (by linarith [ht.2])
    have hsin2_pos : 0 < sin (rpi * (t + h)) := by linarith
    have hinv_nn := inv_sin_sub_shift_nonneg hh_pos ht_pos ht.2
    have halg : g t / (sin (rpi * t) : ℂ) - g (t + h) / (sin (rpi * (t + h)) : ℂ) =
        (g t - g (t + h)) / (sin (rpi * t) : ℂ) +
        g (t + h) * ((1 / sin (rpi * t) - 1 / sin (rpi * (t + h)) : ℝ) : ℂ) := by
      push_cast
      have hs1 : (sin (rpi * t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin1_pos.ne'
      have hs2 : (sin (rpi * (t + h)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin2_pos.ne'
      field_simp [hs1, hs2]; ring
    have hdiff_g : ‖g t - g (t + h)‖ ≤ modulusOfContinuity f h := by
      have : g t - g (t + h) = -(f ((x + t) + h) - f (x + t)) := by simp only [g, add_assoc]; ring
      rw [this, norm_neg]
      exact norm_sub_le_modulusOfContinuity hper hcont (x + t) h (by rw [abs_of_pos hh_pos])
    have hs_norm : ‖(sin ((2 * (N : ℝ) + 1) * rpi * t) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, norm_eq_abs]; exact abs_sin_le_one _
    calc ‖(g t / (sin (rpi * t) : ℂ) - g (t + h) / (sin (rpi * (t + h)) : ℂ)) *
            (sin ((2 * (N : ℝ) + 1) * rpi * t) : ℂ)‖
        = ‖g t / (sin (rpi * t) : ℂ) - g (t + h) / (sin (rpi * (t + h)) : ℂ)‖ *
            ‖(sin ((2 * (N : ℝ) + 1) * rpi * t) : ℂ)‖ := norm_mul _ _
      _ ≤ ‖g t / (sin (rpi * t) : ℂ) - g (t + h) / (sin (rpi * (t + h)) : ℂ)‖ * 1 :=
          mul_le_mul_of_nonneg_left hs_norm (norm_nonneg _)
      _ = ‖g t / (sin (rpi * t) : ℂ) - g (t + h) / (sin (rpi * (t + h)) : ℂ)‖ := mul_one _
      _ ≤ ‖(g t - g (t + h)) / (sin (rpi * t) : ℂ)‖ +
          ‖g (t + h) * ((1 / sin (rpi * t) - 1 / sin (rpi * (t + h)) : ℝ) : ℂ)‖ := by
          rw [halg]; exact norm_add_le _ _
      _ = ‖g t - g (t + h)‖ / sin (rpi * t) +
          ‖g (t + h)‖ * (1 / sin (rpi * t) - 1 / sin (rpi * (t + h))) := by
          rw [norm_div, Complex.norm_real, norm_eq_abs, abs_of_pos hsin1_pos,
            norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg hinv_nn]
      _ ≤ modulusOfContinuity f h * (1 / (2 * t)) +
          ‖g (t + h)‖ * (1 / sin (rpi * t) - 1 / sin (rpi * (t + h))) := by
          refine add_le_add ?_ le_rfl
          rw [mul_one_div]
          exact div_le_div₀ (modulusOfContinuity_nonneg hper hcont hh_pos.le)
            hdiff_g (by linarith) hsin1_ge
  have hC1 : ∫ t in h..(1 / 2 - h), modulusOfContinuity f h * (1 / (2 * t)) ≤
      (1 / 2) * modulusOfContinuity f h * log (2 * (N : ℝ) + 1) := by
    have hrew : (fun t : ℝ => modulusOfContinuity f h * (1 / (2 * t))) =
        fun t => ((1 / 2) * modulusOfContinuity f h) * t⁻¹ := by ext t; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_inv_of_pos hh_pos (by linarith)]
    have hlog_le : log ((1 / 2 - h) / h) ≤ log (2 * (N : ℝ) + 1) := by
      refine log_le_log (div_pos (by linarith) hh_pos) ?_
      have h1 : (1 / 2 - h) / h ≤ 1 / h := div_le_div_of_nonneg_right (by linarith) hh_pos.le
      have h2 : 1 / h = 2 * (N : ℝ) + 1 := one_div_one_div _
      linarith
    exact mul_le_mul_of_nonneg_left hlog_le
      (mul_nonneg (by norm_num) (modulusOfContinuity_nonneg hper hcont hh_pos.le))
  have hC2_split := (intervalIntegral.integral_add_adjacent_intervals
    (hi_g_sin h δ le_rfl hδ_lo hhalf_sub) (hi_g_sin δ (1 / 2 - h) hδ_lo hhalf_sub le_rfl)).symm
  have hC2a : ∫ t in h..δ, ‖g (t + h)‖ * (1 / sin (rpi * t) - 1 / sin (rpi * (t + h))) ≤
      (1 / 2) * modulusOfContinuity f (2 * δ) := by
    calc ∫ t in h..δ, ‖g (t + h)‖ * (1 / sin (rpi * t) - 1 / sin (rpi * (t + h)))
        ≤ ∫ t in h..δ, modulusOfContinuity f (2 * δ) *
            (1 / sin (rpi * t) - 1 / sin (rpi * (t + h))) := by
          refine intervalIntegral.integral_mono_on hδ_lo
            (hi_g_sin h δ le_rfl hδ_lo hhalf_sub)
            ((intervalIntegrable_inv_sin_diff hh_pos le_rfl hδ_lo hhalf_sub).const_mul _) fun t ht => ?_
          refine mul_le_mul_of_nonneg_right ?_ (inv_sin_sub_shift_nonneg hh_pos (by linarith [ht.1]) (by linarith [ht.2]))
          exact norm_sub_le_modulusOfContinuity hper hcont x (t + h)
            (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2])
      _ = modulusOfContinuity f (2 * δ) *
            ∫ t in h..δ, (1 / sin (rpi * t) - 1 / sin (rpi * (t + h))) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ modulusOfContinuity f (2 * δ) * (h / (2 * h)) :=
          mul_le_mul_of_nonneg_left
            (integral_inv_sin_sub_shift_le hh_pos le_rfl hδ_lo hhalf_sub)
            (modulusOfContinuity_nonneg hper hcont (by linarith))
      _ = (1 / 2) * modulusOfContinuity f (2 * δ) := by
          have : h / (2 * h) = 1 / 2 := by field_simp [hh_pos.ne']
          rw [this]; ring
  have hC2b : ∫ t in δ..(1 / 2 - h), ‖g (t + h)‖ * (1 / sin (rpi * t) - 1 / sin (rpi * (t + h))) ≤
      M * h / δ := by
    calc ∫ t in δ..(1 / 2 - h), ‖g (t + h)‖ * (1 / sin (rpi * t) - 1 / sin (rpi * (t + h)))
        ≤ ∫ t in δ..(1 / 2 - h), (2 * M) *
            (1 / sin (rpi * t) - 1 / sin (rpi * (t + h))) := by
          refine intervalIntegral.integral_mono_on hhalf_sub
            (hi_g_sin δ (1 / 2 - h) hδ_lo hhalf_sub le_rfl)
            ((intervalIntegrable_inv_sin_diff hh_pos hδ_lo hhalf_sub le_rfl).const_mul _) fun t ht =>
          mul_le_mul_of_nonneg_right (hg_bound _) (inv_sin_sub_shift_nonneg hh_pos (by linarith [ht.1]) ht.2)
      _ = (2 * M) *
            ∫ t in δ..(1 / 2 - h), (1 / sin (rpi * t) - 1 / sin (rpi * (t + h))) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (2 * M) * (h / (2 * δ)) :=
          mul_le_mul_of_nonneg_left
            (integral_inv_sin_sub_shift_le hh_pos hδ_lo hhalf_sub le_rfl) (by positivity)
      _ = M * h / δ := by field_simp [hδ_pos.ne']
  linarith [hnorm_le, hC1, hC2_split, hC2a, hC2b]

private lemma dini_lipschitz_right_tail_bound {f : ℝ → ℂ} (hper : Periodic f 1)
    (hcont : Continuous f) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y : ℝ, ‖f y‖ ≤ M)
    {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ_lo : 1 / (2 * (N : ℝ) + 1) ≤ δ) (hδ_hi : δ ≤ 1 / 4) (x : ℝ) :
    ‖∫ t in (1 / (2 * (N : ℝ) + 1))..(1 / 2 : ℝ),
        (f (x + t) - f x) * (dirichletKernel N t : ℂ)‖ ≤
      2 * M * (1 / (2 * (N : ℝ) + 1)) +
      modulusOfContinuity f (1 / (2 * (N : ℝ) + 1)) / 2 +
      (1 / 4) * modulusOfContinuity f (1 / (2 * (N : ℝ) + 1)) * log (2 * (N : ℝ) + 1) +
      (1 / 4) * modulusOfContinuity f (2 * δ) +
      M * (1 / (2 * (N : ℝ) + 1)) / (2 * δ) := by
  let h : ℝ := 1 / (2 * (N : ℝ) + 1)
  have hMN_pos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have hh_pos : 0 < h := one_div_pos.mpr hMN_pos
  have hh_le_fifth : h ≤ 1 / 5 := by
    show 1 / (2 * (N : ℝ) + 1) ≤ 1 / 5
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let g : ℝ → ℂ := fun t => f (x + t) - f x
  have hg_cont : Continuous g := (hcont.comp (continuous_const.add continuous_id)).sub continuous_const
  have hg_bound : ∀ t : ℝ, ‖g t‖ ≤ 2 * M := fun t => by
    calc ‖f (x + t) - f x‖ ≤ ‖f (x + t)‖ + ‖f x‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hM _) (hM _)
      _ = 2 * M := by ring
  let q : ℝ → ℂ := fun t => g t / (sin (rpi * t) : ℂ)
  have hq_cont : ContinuousOn q (Icc h (1 / 2)) := by
    refine hg_cont.continuousOn.div
      (Complex.continuous_ofReal.comp (continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn ?_
    intro t ht
    have h2 := two_mul_le_sin_pi t (by linarith [ht.1]) ht.2
    exact Complex.ofReal_ne_zero.mpr (by linarith [ht.1] : 0 < sin (rpi * t)).ne'
  let s : ℝ → ℂ := fun t => (sin ((2 * (N : ℝ) + 1) * rpi * t) : ℂ)
  have hs_cont : Continuous s := by fun_prop
  have hs_shift : ∀ t : ℝ, s (t + h) = -s t := fun t => by
    simp only [s]
    have harg : (2 * (N : ℝ) + 1) * rpi * (t + h) = (2 * (N : ℝ) + 1) * rpi * t + rpi := by
      have : (2 * (N : ℝ) + 1) * h = 1 := mul_one_div_cancel hMN_pos.ne'
      calc (2 * (N : ℝ) + 1) * rpi * (t + h)
          = (2 * (N : ℝ) + 1) * rpi * t + ((2 * (N : ℝ) + 1) * h) * rpi := by ring
        _ = (2 * (N : ℝ) + 1) * rpi * t + rpi := by rw [this, one_mul]
    rw [harg, sin_add_pi, Complex.ofReal_neg]
  have hs_norm : ∀ t : ℝ, ‖s t‖ ≤ 1 := fun t => by
    rw [Complex.norm_real, norm_eq_abs]; exact abs_sin_le_one _
  let J : ℂ := ∫ t in h..(1 / 2 : ℝ), q t * s t
  have hJ_eq : ∫ t in h..(1 / 2 : ℝ), (f (x + t) - f x) * (dirichletKernel N t : ℂ) = J := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    have h2 := two_mul_le_sin_pi t (by linarith [ht.1]) ht.2
    have hsin_ne : sin (rpi * t) ≠ 0 := (by linarith [ht.1] : 0 < sin (rpi * t)).ne'
    simp only [dirichletKernel, if_neg hsin_ne, q, s, g]; push_cast; ring
  rw [hJ_eq]
  have hJ_shift : J = -∫ t in (0 : ℝ)..(1 / 2 - h), q (t + h) * s t := by
    have hcomp := intervalIntegral.integral_comp_add_right (fun u => q u * s u) h (a := (0 : ℝ)) (b := 1 / 2 - h)
    have ha : (0 : ℝ) + h = h := zero_add h
    have hb : 1 / 2 - h + h = (1 / 2 : ℝ) := sub_add_cancel _ _
    rw [ha, hb] at hcomp
    dsimp only [J]
    rw [← hcomp]
    simp_rw [hs_shift, mul_neg, intervalIntegral.integral_neg]
  have hi_qs : ∀ a b : ℝ, h ≤ a → a ≤ b → b ≤ 1 / 2 →
      IntervalIntegrable (fun t => q t * s t) volume a b := by
    intro a b ha hab hb
    refine (hq_cont.mono ?_).mul hs_cont.continuousOn |>.intervalIntegrable
    rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb
  have hi_qsh : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 / 2 - h →
      IntervalIntegrable (fun t => q (t + h) * s t) volume a b := by
    intro a b ha hab hb
    have hqsh_cont : ContinuousOn (fun t => q (t + h)) (uIcc a b) := by
      refine hq_cont.comp (continuous_id.add continuous_const).continuousOn ?_
      intro t ht; rw [uIcc_of_le hab] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (hqsh_cont.mul hs_cont.continuousOn).intervalIntegrable
  have hJ1 : J = (∫ t in h..(1 / 2 - h), q t * s t) + ∫ t in (1 / 2 - h)..(1 / 2 : ℝ), q t * s t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hi_qs h (1 / 2 - h) le_rfl (by linarith) (by linarith))
      (hi_qs (1 / 2 - h) (1 / 2) (by linarith) (by linarith) le_rfl)).symm
  have hJ2 : -J = (∫ t in (0 : ℝ)..h, q (t + h) * s t) + ∫ t in h..(1 / 2 - h), q (t + h) * s t := by
    rw [hJ_shift, neg_neg]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hi_qsh 0 h le_rfl hh_pos.le (by linarith))
      (hi_qsh h (1 / 2 - h) hh_pos.le (by linarith) le_rfl)).symm
  have h2J : 2 * J = (∫ t in (1 / 2 - h)..(1 / 2 : ℝ), q t * s t) -
      (∫ t in (0 : ℝ)..h, q (t + h) * s t) +
      ∫ t in h..(1 / 2 - h), (q t - q (t + h)) * s t := by
    have hdiff : ∫ t in h..(1 / 2 - h), (q t - q (t + h)) * s t =
        (∫ t in h..(1 / 2 - h), q t * s t) - ∫ t in h..(1 / 2 - h), q (t + h) * s t := by
      rw [← intervalIntegral.integral_sub
        (hi_qs h (1 / 2 - h) le_rfl (by linarith) (by linarith))
        (hi_qsh h (1 / 2 - h) hh_pos.le (by linarith) le_rfl)]
      refine intervalIntegral.integral_congr fun t _ => ?_; ring
    rw [hdiff]
    have hJ2' : J = -((∫ t in (0 : ℝ)..h, q (t + h) * s t) + ∫ t in h..(1 / 2 - h), q (t + h) * s t) := by
      rw [← hJ2, neg_neg]
    linear_combination hJ1 + hJ2'
  have hA : ‖∫ t in (1 / 2 - h)..(1 / 2 : ℝ), q t * s t‖ ≤ 4 * M * h := by
    calc ‖∫ t in (1 / 2 - h)..(1 / 2 : ℝ), q t * s t‖
        ≤ (4 * M) * |(1 / 2 : ℝ) - (1 / 2 - h)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
          rw [uIoc_of_le (by linarith)] at ht
          have h2 := two_mul_le_sin_pi t (by linarith [ht.1]) ht.2
          have hsin_ge : (1 / 2 : ℝ) ≤ sin (rpi * t) := by linarith [ht.1]
          rw [norm_mul]
          calc ‖q t‖ * ‖s t‖ ≤ ‖q t‖ * 1 := mul_le_mul_of_nonneg_left (hs_norm t) (norm_nonneg _)
            _ = ‖g t‖ / sin (rpi * t) := by
                rw [mul_one, norm_div, Complex.norm_real, norm_eq_abs, abs_of_pos (by linarith)]
            _ ≤ (2 * M) / (1 / 2) := div_le_div₀ (by positivity) (hg_bound t) (by norm_num) hsin_ge
            _ = 4 * M := by ring
      _ = 4 * M * h := by
          have : (1 / 2 : ℝ) - (1 / 2 - h) = h := by ring
          rw [this, abs_of_pos hh_pos]
  have hB : ‖∫ t in (0 : ℝ)..h, q (t + h) * s t‖ ≤ modulusOfContinuity f h := by
    calc ‖∫ t in (0 : ℝ)..h, q (t + h) * s t‖
        ≤ (modulusOfContinuity f h / h) * |h - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
          rw [uIoc_of_le hh_pos.le] at ht
          have h2 := two_mul_le_sin_pi (t + h) (by linarith [ht.1]) (by linarith [ht.2])
          have hsin_ge : 2 * h ≤ sin (rpi * (t + h)) := by linarith [ht.1]
          have hg_le : ‖g (t + h)‖ ≤ 2 * modulusOfContinuity f h := by
            have habs : |t + h| ≤ 2 * h := by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2]
            exact (norm_sub_le_modulusOfContinuity hper hcont x (t + h) habs).trans
              (modulusOfContinuity_two_mul hper hcont hh_pos.le)
          rw [norm_mul]
          calc ‖q (t + h)‖ * ‖s t‖ ≤ ‖q (t + h)‖ * 1 := mul_le_mul_of_nonneg_left (hs_norm t) (norm_nonneg _)
            _ = ‖g (t + h)‖ / sin (rpi * (t + h)) := by
                rw [mul_one, norm_div, Complex.norm_real, norm_eq_abs, abs_of_pos (by linarith)]
            _ ≤ (2 * modulusOfContinuity f h) / (2 * h) :=
                div_le_div₀ (by linarith [modulusOfContinuity_nonneg hper hcont hh_pos.le])
                  hg_le (by linarith) hsin_ge
            _ = modulusOfContinuity f h / h := by rw [mul_div_mul_left _ _ two_ne_zero]
      _ = modulusOfContinuity f h := by
          rw [sub_zero, abs_of_pos hh_pos, div_mul_cancel₀ _ hh_pos.ne']
  have hC : ‖∫ t in h..(1 / 2 - h), (q t - q (t + h)) * s t‖ ≤
      (1 / 2) * modulusOfContinuity f h * log (2 * (N : ℝ) + 1) +
      (1 / 2) * modulusOfContinuity f (2 * δ) +
      M * h / δ :=
    dini_lipschitz_pieceC hper hcont hM0 hM hN hδ_lo hδ_hi x
  have h2norm : 2 * ‖J‖ ≤
      4 * M * h + modulusOfContinuity f h +
      (1 / 2) * modulusOfContinuity f h * log (2 * (N : ℝ) + 1) +
      (1 / 2) * modulusOfContinuity f (2 * δ) +
      M * h / δ := by
    have h1 : 2 * ‖J‖ = ‖(2 : ℂ) * J‖ := by rw [norm_mul]; simp
    rw [h1, h2J]
    calc ‖(∫ t in (1 / 2 - h)..(1 / 2 : ℝ), q t * s t) -
            (∫ t in (0 : ℝ)..h, q (t + h) * s t) +
            ∫ t in h..(1 / 2 - h), (q t - q (t + h)) * s t‖
        ≤ ‖(∫ t in (1 / 2 - h)..(1 / 2 : ℝ), q t * s t) -
            (∫ t in (0 : ℝ)..h, q (t + h) * s t)‖ +
          ‖∫ t in h..(1 / 2 - h), (q t - q (t + h)) * s t‖ := norm_add_le _ _
      _ ≤ (‖∫ t in (1 / 2 - h)..(1 / 2 : ℝ), q t * s t‖ +
            ‖∫ t in (0 : ℝ)..h, q (t + h) * s t‖) +
          ‖∫ t in h..(1 / 2 - h), (q t - q (t + h)) * s t‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ _ := by linarith [hA, hB, hC]
  have hdiv : M * h / δ = 2 * (M * h / (2 * δ)) := by
    have hδ_pos : 0 < δ := hh_pos.trans_le hδ_lo
    field_simp [hδ_pos.ne']
  change ‖J‖ ≤ 2 * M * h + modulusOfContinuity f h / 2 +
    (1 / 4) * modulusOfContinuity f h * log (2 * (N : ℝ) + 1) +
    (1 / 4) * modulusOfContinuity f (2 * δ) + M * h / (2 * δ)
  linarith [h2norm, hdiv]

private lemma part4_dini_lipschitz (f : ℝ → ℂ) (hper : Periodic f 1)
    (hcont : Continuous f)
    (hdl : Tendsto (fun N : ℕ => modulusOfContinuity f (1 / (N + 1 : ℝ)) * log (N + 1 : ℝ))
      atTop (𝓝 0)) :
    TendstoUniformly (fourierPartialSum f) f atTop := by
  obtain ⟨M, hM0, hM⟩ := periodic_bounded_of_continuous hper hcont
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_le, hωδ⟩ :=
    exists_delta_modulusOfContinuity_lt hper hcont (show 0 < ε / 2 by linarith)
  -- Sequence bounds tending to 0 as N → ∞
  have h1_tend : Tendsto (fun N : ℕ => 1 / (2 * (N : ℝ) + 1)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun N : ℕ => 2 * (N : ℝ) + 1) atTop atTop :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hlin
  have hω_log_tend : Tendsto (fun N : ℕ =>
      modulusOfContinuity f (1 / (2 * (N : ℝ) + 1)) * log (2 * (N : ℝ) + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N : ℕ =>
        2 * (modulusOfContinuity f (1 / (N + 1 : ℝ)) * log (N + 1 : ℝ))) ?_ ?_
    · rw [Filter.eventually_atTop]
      refine ⟨1, fun N hN => ?_⟩
      have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hpos1 : (0 : ℝ) < 1 / (2 * (N : ℝ) + 1) := by positivity
      have hω_nn : 0 ≤ modulusOfContinuity f (1 / (2 * (N : ℝ) + 1)) :=
        modulusOfContinuity_nonneg hper hcont hpos1.le
      have hlog_nn : 0 ≤ log (2 * (N : ℝ) + 1) :=
        log_nonneg (by linarith)
      rw [norm_eq_abs, abs_of_nonneg (mul_nonneg hω_nn hlog_nn)]
      have hω_le : modulusOfContinuity f (1 / (2 * (N : ℝ) + 1)) ≤
          modulusOfContinuity f (1 / (N + 1 : ℝ)) :=
        modulusOfContinuity_mono hper hcont hpos1.le
          (one_div_le_one_div_of_le (by positivity) (by linarith))
      have hlog_le : log (2 * (N : ℝ) + 1) ≤ 2 * log (N + 1 : ℝ) := by
        have hsq : 2 * (N : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
        calc log (2 * (N : ℝ) + 1)
            ≤ log (((N : ℝ) + 1) ^ 2) := log_le_log (by positivity) hsq
          _ = 2 * log (N + 1 : ℝ) := by rw [log_pow]; norm_num
      have hlog_nn2 : 0 ≤ log (N + 1 : ℝ) := log_nonneg (by linarith)
      calc modulusOfContinuity f (1 / (2 * (N : ℝ) + 1)) * log (2 * (N : ℝ) + 1)
          ≤ modulusOfContinuity f (1 / (N + 1 : ℝ)) * (2 * log (N + 1 : ℝ)) :=
            mul_le_mul hω_le hlog_le hlog_nn
              (modulusOfContinuity_nonneg hper hcont (by positivity))
        _ = 2 * (modulusOfContinuity f (1 / (N + 1 : ℝ)) * log (N + 1 : ℝ)) := by ring
    · simpa using hdl.const_mul 2
  have hω_tend : Tendsto (fun N : ℕ => modulusOfContinuity f (1 / (2 * (N : ℝ) + 1))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N : ℕ =>
        modulusOfContinuity f (1 / (2 * (N : ℝ) + 1)) * log (2 * (N : ℝ) + 1)) ?_ hω_log_tend
    rw [Filter.eventually_atTop]
    refine ⟨2, fun N hN => ?_⟩
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hpos1 : (0 : ℝ) < 1 / (2 * (N : ℝ) + 1) := by positivity
    have hω_nn : 0 ≤ modulusOfContinuity f (1 / (2 * (N : ℝ) + 1)) :=
      modulusOfContinuity_nonneg hper hcont hpos1.le
    rw [norm_eq_abs, abs_of_nonneg hω_nn]
    have hlog1 : (1 : ℝ) ≤ log (2 * (N : ℝ) + 1) := by
      have hexp : exp 1 ≤ 2 * (N : ℝ) + 1 := by linarith [exp_one_lt_d9]
      calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
        _ ≤ log (2 * (N : ℝ) + 1) := log_le_log (exp_pos 1) hexp
    nlinarith
  -- Combined tail tends to 0
  have hrem : Tendsto (fun N : ℕ =>
      4 * M * (1 / (2 * (N : ℝ) + 1)) +
      3 * modulusOfContinuity f (1 / (2 * (N : ℝ) + 1)) +
      (1 / 2) * (modulusOfContinuity f (1 / (2 * (N : ℝ) + 1)) * log (2 * (N : ℝ) + 1)) +
      M * (1 / (2 * (N : ℝ) + 1)) / δ) atTop (𝓝 0) := by
    have t1 := h1_tend.const_mul (4 * M)
    have t2 := hω_tend.const_mul 3
    have t3 := hω_log_tend.const_mul (1 / 2 : ℝ)
    have t4 := (h1_tend.const_mul M).div_const δ
    simpa using ((t1.add t2).add t3).add t4
  have hev_rem := (Metric.tendsto_atTop.mp hrem) (ε / 2) (by linarith)
  have hev_h := (Metric.tendsto_atTop.mp h1_tend) δ hδ_pos
  obtain ⟨N₁, hN₁⟩ := hev_rem
  obtain ⟨N₂, hN₂⟩ := hev_h
  rw [Filter.eventually_atTop]
  refine ⟨max 2 (max N₁ N₂), fun N hN x => ?_⟩
  have hN_ge2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN_ge1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_ge2' : N₂ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  let h : ℝ := 1 / (2 * (N : ℝ) + 1)
  have hh_pos : 0 < h := by positivity
  have hh_le_δ : h ≤ δ := by
    have := hN₂ N hN_ge2'
    rw [dist_eq, sub_zero, abs_of_pos hh_pos] at this
    exact this.le
  have hrem_lt : 4 * M * h + 3 * modulusOfContinuity f h +
      (1 / 2) * (modulusOfContinuity f h * log (2 * (N : ℝ) + 1)) + M * h / δ < ε / 2 := by
    have := hN₁ N hN_ge1
    rw [dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  rw [dist_eq_norm, norm_sub_rev]
  rw [part1_dirichlet_repr f hper (hcont.intervalIntegrable 0 1) N x]
  -- Split ∫_{-1/2}^{1/2} = ∫_{-1/2}^{-h} + ∫_{-h}^h + ∫_h^{1/2}
  have hint_all : ∀ a b : ℝ,
      IntervalIntegrable (fun t : ℝ => (f (x + t) - f x) * (dirichletKernel N t : ℂ)) volume a b :=
    fun a b => ((hcont.comp (continuous_const.add continuous_id)).sub continuous_const |>.mul
      (Complex.continuous_ofReal.comp (continuous_dirichletKernel N))).intervalIntegrable a b
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hint_all (-1 / 2) (-h)) (hint_all (-h) (1 / 2))).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hint_all (-h) h) (hint_all h (1 / 2))).symm
  rw [hsplit1, hsplit2]
  -- Central piece: ‖∫_{-h}^h‖ ≤ 2 * ω(h)
  have hcenter : ‖∫ t in (-h)..h, (f (x + t) - f x) * (dirichletKernel N t : ℂ)‖ ≤
      2 * modulusOfContinuity f h := by
    calc ‖∫ t in (-h)..h, (f (x + t) - f x) * (dirichletKernel N t : ℂ)‖
        ≤ (modulusOfContinuity f h * (2 * (N : ℝ) + 1)) * |h - (-h)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
          rw [uIoc_of_le (by linarith)] at ht
          rw [norm_mul, Complex.norm_real, norm_eq_abs]
          exact mul_le_mul
            (norm_sub_le_modulusOfContinuity hper hcont x t (abs_le.mpr ⟨ht.1.le, ht.2⟩))
            (abs_dirichletKernel_le N t) (abs_nonneg _)
            (modulusOfContinuity_nonneg hper hcont hh_pos.le)
      _ = 2 * modulusOfContinuity f h := by
          have h1 : |h - (-h)| = 2 * h := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]
          rw [h1]
          have h2 : (2 * (N : ℝ) + 1) * h = 1 := mul_one_div_cancel (by positivity)
          linear_combination 2 * modulusOfContinuity f h * h2
  -- Right tail: directly from dini_lipschitz_right_tail_bound
  have hright : ‖∫ t in h..(1 / 2 : ℝ), (f (x + t) - f x) * (dirichletKernel N t : ℂ)‖ ≤
      2 * M * h + modulusOfContinuity f h / 2 +
      (1 / 4) * modulusOfContinuity f h * log (2 * (N : ℝ) + 1) +
      (1 / 4) * modulusOfContinuity f (2 * δ) + M * h / (2 * δ) :=
    dini_lipschitz_right_tail_bound hper hcont hM0 hM hN_ge2 hh_le_δ hδ_le x
  -- Left tail: substitute t ↦ -t to apply right tail to f_rev(y) = f(-y)
  have hleft : ‖∫ t in (-1 / 2 : ℝ)..(-h), (f (x + t) - f x) * (dirichletKernel N t : ℂ)‖ ≤
      2 * M * h + modulusOfContinuity f h / 2 +
      (1 / 4) * modulusOfContinuity f h * log (2 * (N : ℝ) + 1) +
      (1 / 4) * modulusOfContinuity f (2 * δ) + M * h / (2 * δ) := by
    let fr : ℝ → ℂ := fun y => f (-y)
    have hfr_per : Periodic fr 1 := fun y => by
      simp only [fr, neg_add]
      have := hper (-y - 1)
      have h1 : -y - 1 + 1 = -y := by ring
      rw [h1] at this
      exact this.symm
    have hfr_cont : Continuous fr := hcont.comp continuous_neg
    have hfr_M : ∀ y : ℝ, ‖fr y‖ ≤ M := fun y => hM (-y)
    have hfr_mod : ∀ r : ℝ, modulusOfContinuity fr r = modulusOfContinuity f r := fun r => by
      unfold modulusOfContinuity
      congr 1
      ext v
      constructor
      · rintro ⟨y, s, hs, rfl⟩
        refine ⟨-y, -s, by simpa using hs, ?_⟩
        simp only [fr]
        have harg : -(y + s) = -y + -s := by ring
        rw [harg]
      · rintro ⟨y, s, hs, rfl⟩
        refine ⟨-y, -s, by simpa using hs, ?_⟩
        simp only [fr, neg_neg]
        have harg : y + s = -(-y + -s) := by ring
        rw [harg]
    have hcomp_neg : ∫ t in (-1 / 2 : ℝ)..(-h), (f (x + t) - f x) * (dirichletKernel N t : ℂ) =
        ∫ t in h..(1 / 2 : ℝ), (fr (-x + t) - fr (-x)) * (dirichletKernel N t : ℂ) := by
      have h1 := intervalIntegral.integral_comp_neg
        (fun t : ℝ => (f (x + t) - f x) * (dirichletKernel N t : ℂ)) (a := h) (b := 1 / 2)
      have ha : -(1 / 2 : ℝ) = (-1 / 2 : ℝ) := by norm_num
      rw [ha] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [fr, dirichletKernel_neg, neg_neg]
      congr 2
      have harg : x + -t = -(-x + t) := by ring
      rw [harg]
    rw [hcomp_neg]
    have hb := dini_lipschitz_right_tail_bound hfr_per hfr_cont hM0 hfr_M hN_ge2 hh_le_δ hδ_le (-x)
    simp only [hfr_mod] at hb
    exact hb
  have hassoc : (1 / 4 : ℝ) * modulusOfContinuity f h * log (2 * (N : ℝ) + 1) +
      (1 / 4 : ℝ) * modulusOfContinuity f h * log (2 * (N : ℝ) + 1) =
      (1 / 2 : ℝ) * (modulusOfContinuity f h * log (2 * (N : ℝ) + 1)) := by ring
  have hdiv2 : M * h / (2 * δ) + M * h / (2 * δ) = M * h / δ := by
    field_simp [hδ_pos.ne']
    ring
  calc ‖(∫ t in (-1 / 2 : ℝ)..(-h), (f (x + t) - f x) * (dirichletKernel N t : ℂ)) +
          ((∫ t in (-h)..h, (f (x + t) - f x) * (dirichletKernel N t : ℂ)) +
           ∫ t in h..(1 / 2 : ℝ), (f (x + t) - f x) * (dirichletKernel N t : ℂ))‖
      ≤ ‖∫ t in (-1 / 2 : ℝ)..(-h), (f (x + t) - f x) * (dirichletKernel N t : ℂ)‖ +
        (‖∫ t in (-h)..h, (f (x + t) - f x) * (dirichletKernel N t : ℂ)‖ +
         ‖∫ t in h..(1 / 2 : ℝ), (f (x + t) - f x) * (dirichletKernel N t : ℂ)‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ (4 * M * h + 3 * modulusOfContinuity f h +
          (1 / 2) * (modulusOfContinuity f h * log (2 * (N : ℝ) + 1)) + M * h / δ) +
        (1 / 2) * modulusOfContinuity f (2 * δ) := by
        linarith [hleft, hcenter, hright, hassoc, hdiv2]
    _ < ε / 2 + ε / 2 := by linarith [hrem_lt, hωδ]
    _ = ε := by ring

private lemma continuous_of_holder {f : ℝ → ℂ} {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (hhol : ∀ x y : ℝ, ‖f x - f y‖ ≤ C * |x - y| ^ α) : Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  by_cases hC0 : C = 0
  · refine ⟨1, zero_lt_one, fun y _ => ?_⟩
    rw [dist_eq_norm]
    calc ‖f y - f x‖ ≤ C * |y - x| ^ α := hhol y x
      _ = 0 := by rw [hC0, zero_mul]
      _ < ε := hε
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    let δ : ℝ := (ε / (2 * C)) ^ (1 / α)
    have hδ_pos : 0 < δ := rpow_pos_of_pos (div_pos hε (by linarith)) _
    refine ⟨δ, hδ_pos, fun y hy => ?_⟩
    rw [dist_eq] at hy
    rw [dist_eq_norm]
    calc ‖f y - f x‖ ≤ C * |y - x| ^ α := hhol y x
      _ ≤ C * δ ^ α := mul_le_mul_of_nonneg_left
          (rpow_le_rpow (abs_nonneg _) hy.le hα.le) hC
      _ = C * (ε / (2 * C)) := by
          congr 1
          rw [← rpow_mul (div_nonneg hε.le (by linarith)), one_div_mul_cancel hα.ne',
            rpow_one]
      _ = ε / 2 := by field_simp [hCpos.ne']
      _ < ε := by linarith

private lemma part5_holder_uniform (f : ℝ → ℂ) (hper : Periodic f 1)
    (α C : ℝ) (hα : 0 < α) (hC : 0 ≤ C)
    (hhol : ∀ x y : ℝ, ‖f x - f y‖ ≤ C * |x - y| ^ α) :
    TendstoUniformly (fourierPartialSum f) f atTop := by
  have hcont : Continuous f := continuous_of_holder hα hC hhol
  refine part4_dini_lipschitz f hper hcont ?_
  have hlo := (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
  have hnat : Tendsto (fun N : ℕ => (N + 1 : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hlim : Tendsto (fun N : ℕ => C * (log (N + 1 : ℝ) / ((N + 1 : ℝ) ^ α))) atTop (𝓝 0) := by
    simpa using (hlo.comp hnat).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  rw [Filter.eventually_atTop]
  refine ⟨1, fun N hN => ?_⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N + 1 := by linarith
  have hω_nn : 0 ≤ modulusOfContinuity f (1 / (N + 1 : ℝ)) :=
    modulusOfContinuity_nonneg hper hcont (by positivity)
  have hlog_nn : 0 ≤ log (N + 1 : ℝ) := log_nonneg (by linarith)
  rw [norm_eq_abs, abs_of_nonneg (mul_nonneg hω_nn hlog_nn)]
  have hω_le : modulusOfContinuity f (1 / (N + 1 : ℝ)) ≤ C * (1 / (N + 1 : ℝ)) ^ α := by
    refine csSup_le ⟨0, 0, 0, by simp [hpos.le], by simp⟩ ?_
    rintro r ⟨x, h, hh, rfl⟩
    calc ‖f (x + h) - f x‖ ≤ C * |(x + h) - x| ^ α := hhol (x + h) x
      _ = C * |h| ^ α := by rw [add_sub_cancel_left]
      _ ≤ C * (1 / (N + 1 : ℝ)) ^ α :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg h) hh hα.le) hC
  have hrpow : (1 / (N + 1 : ℝ)) ^ α = 1 / ((N + 1 : ℝ) ^ α) := by
    rw [div_rpow zero_le_one hpos.le, one_rpow]
  calc modulusOfContinuity f (1 / (N + 1 : ℝ)) * log (N + 1 : ℝ)
      ≤ (C * (1 / (N + 1 : ℝ)) ^ α) * log (N + 1 : ℝ) :=
        mul_le_mul_of_nonneg_right hω_le hlog_nn
    _ = C * (log (N + 1 : ℝ) / ((N + 1 : ℝ) ^ α)) := by rw [hrpow]; ring

/-! ### Section 4: Sobolev / C¹ (f' ∈ L²) absolute and uniform convergence -/

private lemma hasSum_inv_sq_int_ne_zero :
    HasSum (fun n : ℤ => if n = 0 then (0 : ℝ) else 1 / (4 * rpi ^ 2 * (n : ℝ) ^ 2)) (1 / 12) := by
  have hz : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (rpi ^ 2 / 6) := hasSum_zeta_two
  have hpos : HasSum (fun n : ℕ => (if n = 0 then (0 : ℝ) else 1 / (4 * rpi ^ 2 * (n : ℝ) ^ 2)))
      (1 / 24) := by
    have hmul := hz.mul_left (1 / (4 * rpi ^ 2))
    have hval : 1 / (4 * rpi ^ 2) * (rpi ^ 2 / 6) = (1 / 24 : ℝ) := by
      have hpi : rpi ^ 2 ≠ 0 := pow_ne_zero 2 pi_pos.ne'
      field_simp [hpi]
      ring
    rw [hval] at hmul
    refine hmul.congr_fun fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [if_neg hn]
      ring
  have hneg : HasSum (fun n : ℕ => 1 / (4 * rpi ^ 2 * ((-(n + 1 : ℕ) : ℤ) : ℝ) ^ 2)) (1 / 24) := by
    have hshift := (hasSum_nat_add_iff' 1 (f := fun n : ℕ =>
      if n = 0 then (0 : ℝ) else 1 / (4 * rpi ^ 2 * (n : ℝ) ^ 2))).mpr hpos
    simp only [Finset.sum_range_one, ite_true, sub_zero] at hshift
    refine hshift.congr_fun fun n => ?_
    have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
    simp only [if_neg hne]
    push_cast
    ring
  let f : ℤ → ℝ := fun n => if n = 0 then 0 else 1 / (4 * rpi ^ 2 * (n : ℝ) ^ 2)
  let f₁ : ℤ → ℝ := fun n => if 0 ≤ n then f n else 0
  let f₂ : ℤ → ℝ := fun n => if n < 0 then f n else 0
  have hf₁ : HasSum f₁ (1 / 24) := by
    rw [← Injective.hasSum_iff (g := (Nat.cast : ℕ → ℤ)) Nat.cast_injective ?_]
    · refine hpos.congr_fun fun n => ?_
      dsimp only [comp_apply, f₁, f]
      rw [if_pos (Nat.cast_nonneg n)]
      by_cases hn : n = 0
      · simp [hn]
      · simp [hn]
    · intro x hx
      simp only [f₁]
      split_ifs with h0
      · exfalso
        exact hx ⟨x.toNat, Int.toNat_of_nonneg h0⟩
      · rfl
  have hf₂ : HasSum f₂ (1 / 24) := by
    have hinj : Injective (fun n : ℕ => -((n + 1 : ℕ) : ℤ)) := by
      intro a b h
      dsimp only at h
      omega
    rw [← Injective.hasSum_iff (g := fun n : ℕ => -((n + 1 : ℕ) : ℤ)) hinj ?_]
    · refine hneg.congr_fun fun n => ?_
      dsimp only [comp_apply, f₂, f]
      have hlt : -((n + 1 : ℕ) : ℤ) < 0 := by omega
      have hne : -((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [if_pos hlt, if_neg hne]
    · intro x hx
      simp only [f₂]
      split_ifs with h0
      · exfalso
        refine hx ⟨(-x - 1).toNat, ?_⟩
        dsimp only
        omega
      · rfl
  have hsum := hf₁.add hf₂
  have h12 : (1 / 24 : ℝ) + 1 / 24 = 1 / 12 := by norm_num
  rw [h12] at hsum
  refine hsum.congr_fun fun n => ?_
  simp only [f₁, f₂, f]
  rcases le_or_gt 0 n with h | h
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mpr h]

private lemma part6_sobolev (f f' : ℝ → ℂ) (hper : Periodic f 1)
    (hcont_Icc : ContinuousOn f (Icc 0 1))
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf'L2 : MemLp f' 2 (volume.restrict (Ioc 0 1))) :
    (∀ n : ℤ, n ≠ 0 → fourierCoeff1 f n = fourierCoeff1 f' n / (2 * rpi * I * n)) ∧
    Summable (fun n : ℤ => ‖fourierCoeff1 f n‖) ∧
    (∑' n : ℤ, ‖fourierCoeff1 f n‖) ≤
      ‖fourierCoeff1 f 0‖ + (1 / (2 * sqrt 3)) * sqrt (∫ t in (0 : ℝ)..1, ‖f' t‖ ^ 2) ∧
    TendstoUniformly (fourierPartialSum f) f atTop := by
  have hcont : Continuous f := periodic_continuous_of_continuousOn_Icc hper hcont_Icc
  have hf'_int : IntervalIntegrable f' volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hf'L2.integrable one_le_two
  -- Step 1: Integration by parts formula
  have hcoeff : ∀ n : ℤ, n ≠ 0 →
      fourierCoeff1 f n = fourierCoeff1 f' n / (2 * rpi * I * n) := by
    intro n hn
    rw [fourierCoeff1_eq_fourierCoeffOn, fourierCoeff1_eq_fourierCoeffOn]
    have hibp := fourierCoeffOn_of_hasDerivAt_Ioo zero_lt_one hn
      (by simpa [uIcc_of_le zero_le_one] using hcont_Icc)
      (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hderiv)
      hf'_int
    have hf10 : f 1 - f 0 = 0 := by
      have := hper 0
      rw [zero_add] at this
      rw [this, sub_self]
    rw [hf10, mul_zero, zero_sub] at hibp
    simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_zero, one_mul] at hibp
    rw [hibp]
    have hd : (2 : ℂ) * rpi * I * (n : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr pi_pos.ne'
      · exact Int.cast_ne_zero.mpr hn
    field_simp [hd]
  -- Step 2: Parseval for f'
  have hparseval : HasSum (fun n : ℤ => ‖fourierCoeff1 f' n‖ ^ 2) (∫ t in (0 : ℝ)..1, ‖f' t‖ ^ 2) := by
    have hp := hasSum_sq_fourierCoeffOn zero_lt_one hf'L2
    simp only [sub_zero, inv_one, one_smul] at hp
    exact hp.congr_fun fun n => by rw [fourierCoeff1_eq_fourierCoeffOn]
  -- Step 3: Cauchy-Schwarz on finite sets away from 0
  let a : ℤ → ℝ := fun n => if n = 0 then 0 else 1 / (2 * rpi * |(n : ℝ)|)
  let b : ℤ → ℝ := fun n => ‖fourierCoeff1 f' n‖
  have hbound_finset : ∀ s : Finset ℤ, (0 : ℤ) ∉ s →
      ∑ n ∈ s, ‖fourierCoeff1 f n‖ ≤
        (1 / (2 * sqrt 3)) * sqrt (∫ t in (0 : ℝ)..1, ‖f' t‖ ^ 2) := by
    intro s hs0
    have heq : ∑ n ∈ s, ‖fourierCoeff1 f n‖ = ∑ n ∈ s, a n * b n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := fun h => hs0 (h ▸ hn)
      rw [hcoeff n hn0, norm_div]
      simp only [a, b, if_neg hn0]
      have hnorm : ‖(2 : ℂ) * rpi * I * (n : ℂ)‖ = 2 * rpi * |(n : ℝ)| := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, norm_eq_abs,
          abs_of_pos pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]
      rw [hnorm, one_div_mul_eq_div]
    rw [heq]
    have hcs := sum_mul_le_sqrt_mul_sqrt s a b
    have ha_sum : ∑ n ∈ s, a n ^ 2 ≤ 1 / 12 := by
      have h1 := sum_le_hasSum s (fun n _ => by split_ifs <;> positivity) hasSum_inv_sq_int_ne_zero
      refine le_trans ?_ h1
      refine Finset.sum_le_sum fun n _ => ?_
      simp only [a]
      split_ifs
      · simp
      · rw [div_pow, one_pow, mul_pow, mul_pow, sq_abs]
        ring_nf; rfl
    have hb_sum : ∑ n ∈ s, b n ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖f' t‖ ^ 2 :=
      sum_le_hasSum s (fun _ _ => sq_nonneg _) hparseval
    have hsqrt12 : sqrt (1 / 12 : ℝ) = 1 / (2 * sqrt 3) := by
      rw [sqrt_div zero_le_one, sqrt_one]
      congr 1
      have : (12 : ℝ) = 2 ^ 2 * 3 := by norm_num
      rw [this, sqrt_mul (by positivity), sqrt_sq zero_le_two]
    calc ∑ n ∈ s, a n * b n
        ≤ sqrt (∑ n ∈ s, a n ^ 2) * sqrt (∑ n ∈ s, b n ^ 2) := hcs
      _ ≤ sqrt (1 / 12) * sqrt (∫ t in (0 : ℝ)..1, ‖f' t‖ ^ 2) :=
          mul_le_mul (sqrt_le_sqrt ha_sum) (sqrt_le_sqrt hb_sum)
            (sqrt_nonneg _) (sqrt_nonneg _)
      _ = (1 / (2 * sqrt 3)) * sqrt (∫ t in (0 : ℝ)..1, ‖f' t‖ ^ 2) := by rw [hsqrt12]
  -- Deduce Summable and tsum bound
  have hbound_all : ∀ s : Finset ℤ,
      ∑ n ∈ s, ‖fourierCoeff1 f n‖ ≤
        ‖fourierCoeff1 f 0‖ + (1 / (2 * sqrt 3)) * sqrt (∫ t in (0 : ℝ)..1, ‖f' t‖ ^ 2) := by
    intro s
    by_cases h0 : (0 : ℤ) ∈ s
    · rw [← Finset.add_sum_erase s _ h0]
      exact add_le_add le_rfl (hbound_finset (s.erase 0) (Finset.notMem_erase 0 s))
    · have h1 := hbound_finset s h0
      linarith [norm_nonneg (fourierCoeff1 f 0)]
  have hsumm : Summable (fun n : ℤ => ‖fourierCoeff1 f n‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hbound_all
  have htsum : (∑' n : ℤ, ‖fourierCoeff1 f n‖) ≤
      ‖fourierCoeff1 f 0‖ + (1 / (2 * sqrt 3)) * sqrt (∫ t in (0 : ℝ)..1, ‖f' t‖ ^ 2) :=
    tsum_le_of_sum_le (fun _ => norm_nonneg _) hbound_all
  exact ⟨hcoeff, hsumm, htsum, tendstoUniformly_of_summable_fourierCoeff1 hper hcont hsumm⟩

/-! ### Section 5: Universal dyadic Bessel + Cauchy-Schwarz, Bernstein, and Zygmund -/

private noncomputable def dyadicBlock (k : ℕ) : Finset ℤ :=
  Finset.Ico ((2 : ℤ) ^ k) ((2 : ℤ) ^ (k + 1)) ∪
    Finset.Ioc (-((2 : ℤ) ^ (k + 1))) (-((2 : ℤ) ^ k))

private lemma dyadicBlock_card (k : ℕ) : (dyadicBlock k).card = 2 ^ (k + 1) := by
  unfold dyadicBlock
  rw [Finset.card_union_of_disjoint]
  · rw [Int.card_Ico, Int.card_Ioc]
    have h1 : (2 : ℤ) ^ (k + 1) - (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) := by
      push_cast; ring
    have h2 : -((2 : ℤ) ^ k) - -((2 : ℤ) ^ (k + 1)) = ((2 ^ k : ℕ) : ℤ) := by
      push_cast; ring
    rw [h1, h2, Int.toNat_natCast]
    ring
  · rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_Ico] at hn1
    rw [Finset.mem_Ioc] at hn2
    have hpos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
    omega

private lemma mem_dyadicBlock_iff (k : ℕ) (n : ℤ) :
    n ∈ dyadicBlock k ↔ 2 ^ k ≤ n.natAbs ∧ n.natAbs < 2 ^ (k + 1) := by
  unfold dyadicBlock
  rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hnn : 0 ≤ n := le_trans (by positivity) h1
      have hcast : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hnn
      exact ⟨by exact_mod_cast (hcast.symm ▸ h1), by exact_mod_cast (hcast.symm ▸ h2)⟩
    · have hneg : n ≤ 0 := by
        have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ k := by positivity
        linarith
      have hcast : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos hneg
      exact ⟨by exact_mod_cast (show ((2 ^ k : ℕ) : ℤ) ≤ (n.natAbs : ℤ) by rw [hcast]; push_cast; linarith),
             by exact_mod_cast (show (n.natAbs : ℤ) < ((2 ^ (k + 1) : ℕ) : ℤ) by rw [hcast]; push_cast; linarith)⟩
  · rintro ⟨h1, h2⟩
    rcases le_or_gt 0 n with hnn | hneg
    · left
      have hcast : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hnn
      exact ⟨by have : ((2 ^ k : ℕ) : ℤ) ≤ (n.natAbs : ℤ) := by exact_mod_cast h1
                rw [hcast] at this; push_cast at this; exact this,
             by have : (n.natAbs : ℤ) < ((2 ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast h2
                rw [hcast] at this; push_cast at this; exact this⟩
    · right
      have hcast : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos hneg.le
      exact ⟨by have : (n.natAbs : ℤ) < ((2 ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast h2
                rw [hcast] at this; push_cast at this; linarith,
             by have : ((2 ^ k : ℕ) : ℤ) ≤ (n.natAbs : ℤ) := by exact_mod_cast h1
                rw [hcast] at this; push_cast at this; linarith⟩

private lemma norm_exp_sub_one_sq (θ : ℝ) :
    ‖Complex.exp (2 * rpi * I * (θ : ℂ)) - 1‖ ^ 2 = 4 * sin (rpi * θ) ^ 2 := by
  have h : Complex.exp (2 * rpi * I * (θ : ℂ)) - 1 =
      Complex.exp (rpi * I * (θ : ℂ)) *
        (Complex.exp (rpi * I * (θ : ℂ)) - Complex.exp (-(rpi * I * (θ : ℂ)))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : rpi * I * (θ : ℂ) + rpi * I * (θ : ℂ) =
        2 * rpi * I * (θ : ℂ) := by ring
    have h2 : rpi * I * (θ : ℂ) + -(rpi * I * (θ : ℂ)) = 0 := by ring
    rw [h1, h2, Complex.exp_zero]
  rw [h, norm_mul]
  have h1 : ‖Complex.exp (rpi * I * (θ : ℂ))‖ = 1 := by
    have : rpi * I * (θ : ℂ) = ((rpi * θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have h2 : Complex.exp (rpi * I * (θ : ℂ)) -
      Complex.exp (-(rpi * I * (θ : ℂ))) =
      2 * I * Complex.sin ((rpi * θ : ℝ) : ℂ) := by
    rw [two_mul_I_mul_sin]
    congr 2 <;> push_cast <;> ring
  rw [h1, one_mul, h2, ← Complex.ofReal_sin, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma dyadic_sum_norm_fourierCoeff1_le {f : ℝ → ℂ} (hper : Periodic f 1)
    (hL2 : MemLp f 2 (volume.restrict (Ioc 0 1))) (k : ℕ) :
    ∑ n ∈ dyadicBlock k, ‖fourierCoeff1 f n‖ ≤
      (2 : ℝ) ^ ((k : ℝ) / 2) *
        sqrt (∫ t in (0 : ℝ)..1, ‖f (t + (2 : ℝ) ^ (-(k + 2 : ℤ))) - f t‖ ^ 2) := by
  let h : ℝ := (2 : ℝ) ^ (-(k + 2 : ℤ))
  have hh_eq : h = 1 / (4 * (2 : ℝ) ^ k) := by
    simp only [h]
    rw [zpow_neg, show (k + 2 : ℤ) = ((k + 2 : ℕ) : ℤ) by omega, zpow_natCast, pow_add, one_div]
    norm_num
    ring
  have hh_pos : 0 < h := by positivity
  have hint_f : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hL2.integrable one_le_two
  -- L2 integrability of shifted function f(t + h)
  have hL2_shift : MemLp (fun t : ℝ => f (t + h)) 2 (volume.restrict (Ioc 0 1)) := by
    have hL2_all : ∀ a : ℝ, MemLp f 2 (volume.restrict (Ioc a (a + 1))) := by
      intro a
      have hsq : IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact hL2.integrable_norm_pow two_ne_zero
      have hper_sq : Periodic (fun t => ‖f t‖ ^ 2) 1 := fun t => by
        dsimp only; rw [hper t]
      have hsq_a : IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume a (a + 1) :=
        periodic_intervalIntegrable_shift hper_sq hsq a
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hsq_a
      have hmeas : AEStronglyMeasurable f (volume.restrict (Ioc a (a + 1))) := by
        have hint_a : IntervalIntegrable f volume a (a + 1) :=
          periodic_intervalIntegrable_shift hper hint_f a
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hint_a
        exact hint_a.aestronglyMeasurable
      exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hsq_a
    have hsq_sh : IntegrableOn (fun t => ‖f (t + h)‖ ^ 2) (Ioc 0 1) volume := by
      have h2 := (hL2_all h).integrable_norm_pow two_ne_zero
      have h3 : IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume h (h + 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr h2
      have h4 : IntervalIntegrable (fun t => ‖f (t + h)‖ ^ 2) volume 0 1 := by
        simpa [add_comm] using h3.comp_add_right h
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h4
    have hmeas_sh : AEStronglyMeasurable (fun t => f (t + h)) (volume.restrict (Ioc 0 1)) := by
      have h3 : IntervalIntegrable f volume h (h + 1) :=
        periodic_intervalIntegrable_shift hper hint_f h
      have h4 : IntervalIntegrable (fun t => f (t + h)) volume 0 1 := by
        simpa [add_comm] using h3.comp_add_right h
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h4).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq_norm hmeas_sh).mpr hsq_sh
  have hL2_diff : MemLp (fun t : ℝ => f (t + h) - f t) 2 (volume.restrict (Ioc 0 1)) :=
    hL2_shift.sub hL2
  have hparseval : HasSum (fun n : ℤ => ‖fourierCoeff1 (fun t => f (t + h) - f t) n‖ ^ 2)
      (∫ t in (0 : ℝ)..1, ‖f (t + h) - f t‖ ^ 2) := by
    have hp := hasSum_sq_fourierCoeffOn zero_lt_one hL2_diff
    simp only [sub_zero, inv_one, one_smul] at hp
    exact hp.congr_fun fun n => by rw [fourierCoeff1_eq_fourierCoeffOn]
  -- Lower bound ‖e^{2π i n h} - 1‖² ≥ 2 on dyadicBlock k
  have hblock_sq : 2 * ∑ n ∈ dyadicBlock k, ‖fourierCoeff1 f n‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ‖f (t + h) - f t‖ ^ 2 := by
    calc 2 * ∑ n ∈ dyadicBlock k, ‖fourierCoeff1 f n‖ ^ 2
        = ∑ n ∈ dyadicBlock k, 2 * ‖fourierCoeff1 f n‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ n ∈ dyadicBlock k, ‖fourierCoeff1 (fun t => f (t + h) - f t) n‖ ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [fourierCoeff1_translate hper hint_f h n, norm_mul, mul_pow]
          have heq : (2 : ℂ) * rpi * I * (n : ℂ) * (h : ℂ) =
              2 * rpi * I * (((n : ℝ) * h : ℝ) : ℂ) := by push_cast; ring
          rw [heq, norm_exp_sub_one_sq]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have ⟨hlo, hhi⟩ := (mem_dyadicBlock_iff k n).mp hn
          have hcast_abs : |(n : ℝ)| = (n.natAbs : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
          have hlo' : (2 : ℝ) ^ k ≤ |(n : ℝ)| := by
            rw [hcast_abs]; exact_mod_cast hlo
          have hhi' : |(n : ℝ)| ≤ (2 : ℝ) ^ (k + 1) := by
            rw [hcast_abs]; exact_mod_cast hhi.le
          have harg_lo : rpi / 4 ≤ rpi * (|(n : ℝ)| * h) := by
            rw [hh_eq]
            have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            have : (1 / 4 : ℝ) ≤ |(n : ℝ)| * (1 / (4 * (2 : ℝ) ^ k)) := by
              rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
            nlinarith [pi_pos]
          have harg_hi : rpi * (|(n : ℝ)| * h) ≤ rpi / 2 := by
            rw [hh_eq]
            have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            have h2k1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
            have : |(n : ℝ)| * (1 / (4 * (2 : ℝ) ^ k)) ≤ 1 / 2 := by
              rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
            nlinarith [pi_pos]
          have hsin_sq : sin (rpi * ((n : ℝ) * h)) ^ 2 =
              sin (rpi * (|(n : ℝ)| * h)) ^ 2 := by
            rcases le_or_gt 0 (n : ℝ) with hn0 | hn0
            · rw [abs_of_nonneg hn0]
            · rw [abs_of_neg hn0, neg_mul, mul_neg, sin_neg, neg_sq]
          rw [hsin_sq]
          have hsin_ge : sqrt 2 / 2 ≤ sin (rpi * (|(n : ℝ)| * h)) := by
            rw [← sin_pi_div_four]
            exact sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [pi_pos]) harg_hi harg_lo
          have hsq : (sqrt 2 / 2) ^ 2 ≤ sin (rpi * (|(n : ℝ)| * h)) ^ 2 :=
            sq_le_sq' (by linarith [sqrt_nonneg 2]) hsin_ge
          have hval : (sqrt 2 / 2) ^ 2 = 1 / 2 := by
            rw [div_pow, sq_sqrt zero_le_two]; norm_num
          linarith
      _ ≤ ∫ t in (0 : ℝ)..1, ‖f (t + h) - f t‖ ^ 2 :=
          sum_le_hasSum (dyadicBlock k) (fun _ _ => sq_nonneg _) hparseval
  -- Apply Cauchy-Schwarz on dyadicBlock k
  have hcs := sum_mul_le_sqrt_mul_sqrt (dyadicBlock k) (fun _ => (1 : ℝ))
    (fun n => ‖fourierCoeff1 f n‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, dyadicBlock_card] at hcs
  have hsqrt_card : sqrt ((2 ^ (k + 1) : ℕ) : ℝ) * sqrt (1 / 2) = (2 : ℝ) ^ ((k : ℝ) / 2) := by
    rw [← sqrt_mul (by positivity)]
    have hmul : ((2 ^ (k + 1) : ℕ) : ℝ) * (1 / 2) = (2 : ℝ) ^ k := by
      push_cast; rw [pow_succ]; ring
    rw [hmul, sqrt_eq_rpow, ← rpow_natCast (2 : ℝ) k, ← rpow_mul zero_le_two]
    congr 1; ring
  calc ∑ n ∈ dyadicBlock k, ‖fourierCoeff1 f n‖
      ≤ sqrt ((2 ^ (k + 1) : ℕ) : ℝ) * sqrt (∑ n ∈ dyadicBlock k, ‖fourierCoeff1 f n‖ ^ 2) := hcs
    _ ≤ sqrt ((2 ^ (k + 1) : ℕ) : ℝ) *
          sqrt ((1 / 2) * ∫ t in (0 : ℝ)..1, ‖f (t + h) - f t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) (sqrt_nonneg _)
    _ = (sqrt ((2 ^ (k + 1) : ℕ) : ℝ) * sqrt (1 / 2)) *
          sqrt (∫ t in (0 : ℝ)..1, ‖f (t + h) - f t‖ ^ 2) := by
        rw [sqrt_mul (by norm_num), mul_assoc]
    _ = (2 : ℝ) ^ ((k : ℝ) / 2) * sqrt (∫ t in (0 : ℝ)..1, ‖f (t + h) - f t‖ ^ 2) := by
        rw [hsqrt_card]

private lemma summable_and_tsum_le_of_dyadic {f : ℝ → ℂ} {B r : ℝ}
    (hB : 0 ≤ B) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hdyadic : ∀ k : ℕ, ∑ n ∈ dyadicBlock k, ‖fourierCoeff1 f n‖ ≤ B * r ^ k) :
    Summable (fun n : ℤ => ‖fourierCoeff1 f n‖) ∧
    (∑' n : ℤ, ‖fourierCoeff1 f n‖) ≤ ‖fourierCoeff1 f 0‖ + B / (1 - r) := by
  have hbound : ∀ s : Finset ℤ,
      ∑ n ∈ s, ‖fourierCoeff1 f n‖ ≤ ‖fourierCoeff1 f 0‖ + B / (1 - r) := by
    intro s
    let K : ℕ := s.sup (fun n => Nat.log 2 n.natAbs) + 1
    let U : Finset ℤ := {0} ∪ (fr K).biUnion dyadicBlock
    have hsub : s ⊆ U := by
      intro n hn
      simp only [U, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_range]
      by_cases hn0 : n = 0
      · left; exact hn0
      · right
        have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn0
        refine ⟨Nat.log 2 n.natAbs, ?_, ?_⟩
        · have hle : Nat.log 2 n.natAbs ≤ s.sup (fun m => Nat.log 2 m.natAbs) :=
            Finset.le_sup (f := fun m => Nat.log 2 m.natAbs) hn
          omega
        · rw [mem_dyadicBlock_iff]
          exact ⟨Nat.pow_log_le_self 2 (Nat.ne_of_gt hpos), Nat.lt_pow_succ_log_self one_lt_two n.natAbs⟩
    have hdisj : PairwiseDisjoint (fr K : Set ℕ) dyadicBlock := by
      intro i _ j _ hij
      rw [onFun, Finset.disjoint_left]
      intro n hni hnj
      rw [mem_dyadicBlock_iff] at hni hnj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hpow : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right two_pos hlt
        omega
      · have hpow : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right two_pos hgt
        omega
    have h0_notin : (0 : ℤ) ∉ (fr K).biUnion dyadicBlock := by
      simp only [Finset.mem_biUnion, Finset.mem_range, mem_dyadicBlock_iff, Int.natAbs_zero, not_exists, not_and]
      intro k _ h1 _
      have : 0 < 2 ^ k := by positivity
      omega
    calc ∑ n ∈ s, ‖fourierCoeff1 f n‖
        ≤ ∑ n ∈ U, ‖fourierCoeff1 f n‖ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
      _ = ‖fourierCoeff1 f 0‖ + ∑ n ∈ (fr K).biUnion dyadicBlock, ‖fourierCoeff1 f n‖ := by
          simp only [U]
          rw [Finset.sum_union (Finset.disjoint_singleton_left.mpr h0_notin), Finset.sum_singleton]
      _ = ‖fourierCoeff1 f 0‖ + ∑ k ∈ fr K, ∑ n ∈ dyadicBlock k, ‖fourierCoeff1 f n‖ := by
          rw [Finset.sum_biUnion hdisj]
      _ ≤ ‖fourierCoeff1 f 0‖ + ∑ k ∈ fr K, B * r ^ k :=
          add_le_add le_rfl (Finset.sum_le_sum fun k _ => hdyadic k)
      _ ≤ ‖fourierCoeff1 f 0‖ + B / (1 - r) := by
          refine add_le_add le_rfl ?_
          rw [← Finset.mul_sum]
          have hgeom := sum_le_hasSum (fr K) (fun k _ => pow_nonneg hr0 k)
            (hasSum_geometric_of_lt_one hr0 hr1)
          calc B * ∑ k ∈ fr K, r ^ k
              ≤ B * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hgeom hB
            _ = B / (1 - r) := by rw [div_eq_mul_inv]
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) hbound,
    tsum_le_of_sum_le (fun _ => norm_nonneg _) hbound⟩

private lemma part7_bernstein (f : ℝ → ℂ) (hper : Periodic f 1)
    (α C : ℝ) (hα : (1 / 2 : ℝ) < α) (hC : 0 ≤ C)
    (hhol : ∀ x y : ℝ, ‖f x - f y‖ ≤ C * |x - y| ^ α) :
    Summable (fun n : ℤ => ‖fourierCoeff1 f n‖) ∧
    (∑' n : ℤ, ‖fourierCoeff1 f n‖) ≤
      ‖fourierCoeff1 f 0‖ + C * (2 : ℝ) ^ (-2 * α) / (1 - (2 : ℝ) ^ (1 / 2 - α)) ∧
    TendstoUniformly (fourierPartialSum f) f atTop := by
  have hα_pos : 0 < α := by linarith
  have hcont : Continuous f := continuous_of_holder hα_pos hC hhol
  have hL2 : MemLp f 2 (volume.restrict (Ioc 0 1)) := by
    have hcont' : ContinuousOn f (Icc 0 1) := hcont.continuousOn
    exact (memLp_two_iff_integrable_sq_norm
      (hcont.aestronglyMeasurable)).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        ((hcont.norm.pow 2).intervalIntegrable 0 1))
  have hdyadic : ∀ k : ℕ, ∑ n ∈ dyadicBlock k, ‖fourierCoeff1 f n‖ ≤
      (C * (2 : ℝ) ^ (-2 * α)) * ((2 : ℝ) ^ (1 / 2 - α)) ^ k := by
    intro k
    let h : ℝ := (2 : ℝ) ^ (-(k + 2 : ℤ))
    have hh_pos : 0 < h := by positivity
    have hint_le : ∫ t in (0 : ℝ)..1, ‖f (t + h) - f t‖ ^ 2 ≤ (C * h ^ α) ^ 2 := by
      have hcont_diff : Continuous (fun t : ℝ => ‖f (t + h) - f t‖ ^ 2) :=
        (((hcont.comp (continuous_id.add continuous_const)).sub hcont).norm).pow 2
      calc ∫ t in (0 : ℝ)..1, ‖f (t + h) - f t‖ ^ 2
          ≤ ∫ _t in (0 : ℝ)..1, (C * h ^ α) ^ 2 := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (hcont_diff.intervalIntegrable 0 1) intervalIntegrable_const fun t _ => ?_
            have h1 : ‖f (t + h) - f t‖ ≤ C * h ^ α := by
              simpa [add_sub_cancel_left, abs_of_pos hh_pos] using hhol (t + h) t
            exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (C * h ^ α) ^ 2 := by simp
    have hsqrt_le : sqrt (∫ t in (0 : ℝ)..1, ‖f (t + h) - f t‖ ^ 2) ≤ C * h ^ α := by
      calc sqrt (∫ t in (0 : ℝ)..1, ‖f (t + h) - f t‖ ^ 2)
          ≤ sqrt ((C * h ^ α) ^ 2) := sqrt_le_sqrt hint_le
        _ = C * h ^ α := sqrt_sq (mul_nonneg hC (rpow_nonneg hh_pos.le α))
    calc ∑ n ∈ dyadicBlock k, ‖fourierCoeff1 f n‖
        ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * sqrt (∫ t in (0 : ℝ)..1, ‖f (t + h) - f t‖ ^ 2) :=
          dyadic_sum_norm_fourierCoeff1_le hper hL2 k
      _ ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * (C * h ^ α) :=
          mul_le_mul_of_nonneg_left hsqrt_le (rpow_nonneg zero_le_two _)
      _ = (C * (2 : ℝ) ^ (-2 * α)) * ((2 : ℝ) ^ (1 / 2 - α)) ^ k := by
          have hh_rpow : h ^ α = (2 : ℝ) ^ (-((k : ℝ) + 2) * α) := by
            simp only [h]
            rw [← rpow_intCast (2 : ℝ) (-(k + 2 : ℤ)), ← rpow_mul zero_le_two]
            congr 1; push_cast; ring
          rw [hh_rpow, ← rpow_natCast ((2 : ℝ) ^ (1 / 2 - α)) k,
            ← rpow_mul zero_le_two]
          calc (2 : ℝ) ^ ((k : ℝ) / 2) * (C * (2 : ℝ) ^ (-((k : ℝ) + 2) * α))
              = C * ((2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ (-((k : ℝ) + 2) * α)) := by ring
            _ = C * (2 : ℝ) ^ ((k : ℝ) / 2 + -((k : ℝ) + 2) * α) := by
                rw [← rpow_add two_pos]
            _ = C * ((2 : ℝ) ^ (-2 * α) * (2 : ℝ) ^ ((1 / 2 - α) * (k : ℝ))) := by
                rw [← rpow_add two_pos]; congr 2; ring
            _ = (C * (2 : ℝ) ^ (-2 * α)) * (2 : ℝ) ^ ((1 / 2 - α) * (k : ℝ)) := by ring
  have hr_lt : (2 : ℝ) ^ (1 / 2 - α) < 1 :=
    rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  obtain ⟨hsumm, htsum⟩ := summable_and_tsum_le_of_dyadic
    (mul_nonneg hC (rpow_nonneg zero_le_two _))
    (rpow_nonneg zero_le_two _) hr_lt hdyadic
  exact ⟨hsumm, htsum, tendstoUniformly_of_summable_fourierCoeff1 hper hcont hsumm⟩

private lemma bv_intervalIntegrable {f : ℝ → ℂ} (hbv : BoundedVariationOn f (Icc 0 1)) :
    IntervalIntegrable f volume 0 1 := by
  have hre_bv : BoundedVariationOn (fun t => (f t).re) (Icc 0 1) := by
    have hlip : LipschitzWith 1 Complex.reCLM := by
      refine LipschitzWith.of_dist_le_mul fun z w => ?_
      simp only [NNReal.coe_one, one_mul, dist_eq, Complex.dist_eq, ← map_sub]
      exact Complex.abs_re_le_norm (z - w)
    exact hlip.comp_boundedVariationOn hbv
  have him_bv : BoundedVariationOn (fun t => (f t).im) (Icc 0 1) := by
    have hlip : LipschitzWith 1 Complex.imCLM := by
      refine LipschitzWith.of_dist_le_mul fun z w => ?_
      simp only [NNReal.coe_one, one_mul, dist_eq, Complex.dist_eq, ← map_sub]
      exact Complex.abs_im_le_norm (z - w)
    exact hlip.comp_boundedVariationOn hbv
  obtain ⟨p₁, q₁, hp₁, hq₁, hre_eq⟩ := hre_bv.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  obtain ⟨p₂, q₂, hp₂, hq₂, him_eq⟩ := him_bv.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  have hp₁_int : IntervalIntegrable p₁ volume 0 1 := (hp₁.mono (by simp)).intervalIntegrable
  have hq₁_int : IntervalIntegrable q₁ volume 0 1 := (hq₁.mono (by simp)).intervalIntegrable
  have hp₂_int : IntervalIntegrable p₂ volume 0 1 := (hp₂.mono (by simp)).intervalIntegrable
  have hq₂_int : IntervalIntegrable q₂ volume 0 1 := (hq₂.mono (by simp)).intervalIntegrable
  have hre_int : IntervalIntegrable (fun t => (f t).re) volume 0 1 := by
    refine (hp₁_int.sub hq₁_int).congr fun t _ => ?_
    exact (congr_fun hre_eq t).symm
  have him_int : IntervalIntegrable (fun t => (f t).im) volume 0 1 := by
    refine (hp₂_int.sub hq₂_int).congr fun t _ => ?_
    exact (congr_fun him_eq t).symm
  have hre_c : IntervalIntegrable (fun t => ((f t).re : ℂ)) volume 0 1 := by
    rw [intervalIntegrable_iff] at hre_int ⊢
    exact Complex.ofRealCLM.integrable_comp hre_int
  have him_c : IntervalIntegrable (fun t => ((f t).im : ℂ)) volume 0 1 := by
    rw [intervalIntegrable_iff] at him_int ⊢
    exact Complex.ofRealCLM.integrable_comp him_int
  have hcomb : IntervalIntegrable (fun t => ((f t).re : ℂ) + ((f t).im : ℂ) * I) volume 0 1 :=
    hre_c.add (him_c.mul_const I)
  refine hcomb.congr fun t _ => ?_
  exact Complex.re_add_im (f t)

private lemma bv_L1_shift_le {f : ℝ → ℂ} (hper : Periodic f 1)
    (hbv : BoundedVariationOn f (Icc 0 1)) (m : ℕ) (hm : 1 ≤ m) :
    ∫ t in (0 : ℝ)..1, ‖f (t + 1 / (m : ℝ)) - f t‖ ≤
      (eVariationOn f (Icc 0 1)).toReal / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hint_f : IntervalIntegrable f volume 0 1 := bv_intervalIntegrable hbv
  let g : ℝ → ℝ := fun t => ‖f (t + 1 / (m : ℝ)) - f t‖
  have hint_g : IntervalIntegrable g volume 0 1 := by
    have h1 : IntervalIntegrable f volume (1 / (m : ℝ)) (1 / (m : ℝ) + 1) :=
      periodic_intervalIntegrable_shift hper hint_f (1 / (m : ℝ))
    have h2 : IntervalIntegrable (fun t => f (t + 1 / (m : ℝ))) volume 0 1 := by
      simpa [add_comm] using h1.comp_add_right (1 / (m : ℝ))
    exact (h2.sub hint_f).norm
  -- Split ∫_0^1 g = ∑_{j=0}^{m-1} ∫_{j/m}^{(j+1)/m} g = ∫_0^{1/m} (∑_{j=0}^{m-1} g(u + j/m)) du
  have hsub_int : ∀ j : ℕ, j < m → IntervalIntegrable g volume ((j : ℝ) / m) (((j + 1 : ℕ) : ℝ) / m) := by
    intro j hj
    refine hint_g.mono_set ?_
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 1), uIcc_of_le (by
      apply div_le_div_of_nonneg_right _ hm_pos.le; exact_mod_cast Nat.le_succ j)]
    refine Icc_subset_Icc (by positivity) ?_
    rw [div_le_one hm_pos]
    exact_mod_cast hj
  have hsplit : ∫ t in (0 : ℝ)..1, g t =
      ∑ j ∈ fr m, ∫ t in ((j : ℝ) / m)..(((j + 1 : ℕ) : ℝ) / m), g t := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j : ℝ) / m)
      (n := m) (f := g) (μ := volume) fun j hj => hsub_int j hj
    simp only [Nat.cast_zero, zero_div, div_self hm_pos.ne'] at hsum
    exact hsum.symm
  have hshift_each : ∀ j ∈ fr m,
      ∫ t in ((j : ℝ) / m)..(((j + 1 : ℕ) : ℝ) / m), g t =
        ∫ u in (0 : ℝ)..(1 / (m : ℝ)), g (u + (j : ℝ) / m) := by
    intro j _
    have hcomp := intervalIntegral.integral_comp_add_right g ((j : ℝ) / m) (a := 0) (b := 1 / (m : ℝ))
    have ha : (0 : ℝ) + (j : ℝ) / m = (j : ℝ) / m := zero_add _
    have hb : 1 / (m : ℝ) + (j : ℝ) / m = ((j + 1 : ℕ) : ℝ) / m := by
      push_cast; ring
    rw [ha, hb] at hcomp
    exact hcomp.symm
  rw [hsplit, Finset.sum_congr rfl hshift_each, ← intervalIntegral.integral_finsetSum]
  · calc ∫ u in (0 : ℝ)..(1 / (m : ℝ)), ∑ j ∈ fr m, g (u + (j : ℝ) / m)
        ≤ ∫ _u in (0 : ℝ)..(1 / (m : ℝ)), (eVariationOn f (Icc 0 1)).toReal := by
          refine intervalIntegral.integral_mono_on (by positivity) ?_ intervalIntegrable_const fun u hu => ?_
          · have hsum_int : IntervalIntegrable (∑ j ∈ fr m, fun u => g (u + (j : ℝ) / m))
                volume 0 (1 / (m : ℝ)) := by
              refine IntervalIntegrable.sum (fr m) fun j hj => ?_
              have hj' : j < m := Finset.mem_range.mp hj
              have h1 := (hsub_int j hj').comp_add_right ((j : ℝ) / m)
              have ha : (j : ℝ) / m - (j : ℝ) / m = 0 := sub_self _
              have hb : ((j + 1 : ℕ) : ℝ) / m - (j : ℝ) / m = 1 / (m : ℝ) := by push_cast; ring
              rwa [ha, hb] at h1
            exact hsum_int.congr fun u _ => by simp [Finset.sum_apply]
          · -- For u ∈ [0, 1/m], build monotone partition 0 ≤ u ≤ u+1/m ≤ ... ≤ u+(m-1)/m ≤ 1
            let x : ℕ → ℝ := fun i =>
              if i = 0 then 0
              else if i ≤ m then u + ((i - 1 : ℕ) : ℝ) / m
              else 1
            have hx_mono : Monotone x := by
              intro i j hij
              simp only [x]
              split_ifs with h1 h2 h3 h4 h5
              · exact le_rfl
              · linarith [hu.1, show (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) / m by positivity]
              · exact zero_le_one
              · omega
              · have : ((i - 1 : ℕ) : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_right hij 1
                linarith [div_le_div_of_nonneg_right this hm_pos.le]
              · have hi1 : i - 1 ≤ m - 1 := by omega
                have hle : ((i - 1 : ℕ) : ℝ) / m ≤ ((m - 1 : ℕ) : ℝ) / m :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hi1) hm_pos.le
                have hsum1 : 1 / (m : ℝ) + ((m - 1 : ℕ) : ℝ) / m = 1 := by
                  have hmc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
                    rw [Nat.cast_sub hm, Nat.cast_one]
                  rw [hmc]; field_simp [hm_pos.ne']; ring
                linarith [hu.2]
              · omega
              · omega
              · exact le_rfl
            have hx_mem : ∀ i : ℕ, x i ∈ Icc (0 : ℝ) 1 := by
              intro i
              simp only [x]
              split_ifs with h1 h2
              · exact ⟨le_rfl, zero_le_one⟩
              · constructor
                · linarith [hu.1, show (0 : ℝ) ≤ ((i - 1 : ℕ) : ℝ) / m by positivity]
                · have hi1 : i - 1 ≤ m - 1 := by omega
                  have hle : ((i - 1 : ℕ) : ℝ) / m ≤ ((m - 1 : ℕ) : ℝ) / m :=
                    div_le_div_of_nonneg_right (by exact_mod_cast hi1) hm_pos.le
                  have hsum1 : 1 / (m : ℝ) + ((m - 1 : ℕ) : ℝ) / m = 1 := by
                    have hmc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
                      rw [Nat.cast_sub hm, Nat.cast_one]
                    rw [hmc]; field_simp [hm_pos.ne']; ring
                  linarith [hu.2]
              · exact ⟨zero_le_one, le_rfl⟩
            have hvar := eVariationOn.sum_le (f := f) (s := Icc (0 : ℝ) 1) (n := m + 1) hx_mono hx_mem
            have hvar_real : ∑ i ∈ fr (m + 1), ‖f (x (i + 1)) - f (x i)‖ ≤
                (eVariationOn f (Icc 0 1)).toReal := by
              have hfin : ∑ i ∈ fr (m + 1), edist (f (x (i + 1))) (f (x i)) ≠ ⊤ :=
                ne_top_of_le_ne_top hbv hvar
              have hle := ENNReal.toReal_mono hbv hvar
              rw [ENNReal.toReal_sum (fun i _ => edist_ne_top _ _)] at hle
              refine le_trans ?_ hle
              refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
              rw [edist_dist, dist_eq_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
            -- Compare ∑_{j=0}^{m-1} g(u + j/m) with ∑_{i=0}^{m} ‖f(x(i+1)) - f(x i)‖
            have hcmp : ∑ j ∈ fr m, g (u + (j : ℝ) / m) ≤
                ∑ i ∈ fr (m + 1), ‖f (x (i + 1)) - f (x i)‖ := by
              -- Split m = (m - 1) + 1
              obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
              rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ']
              -- x 0 = 0, x 1 = u, x (j + 1) = u + j/m for j ≤ m', x (m' + 2) = 1
              have hmid : ∑ j ∈ fr m', g (u + (j : ℝ) / (m' + 1 : ℕ)) =
                  ∑ j ∈ fr m', ‖f (x (j + 1 + 1)) - f (x (j + 1))‖ := by
                refine Finset.sum_congr rfl fun j hj => ?_
                have hj' : j < m' := Finset.mem_range.mp hj
                have hx1 : x (j + 1) = u + (j : ℝ) / (m' + 1 : ℕ) := by
                  simp only [x]; rw [if_neg (by omega), if_pos (by omega)]; simp
                have hx2 : x (j + 1 + 1) = u + (j : ℝ) / (m' + 1 : ℕ) + 1 / (m' + 1 : ℕ) := by
                  simp only [x]; rw [if_neg (by omega), if_pos (by omega)]
                  have : j + 1 + 1 - 1 = j + 1 := by omega
                  rw [this]; push_cast; ring
                rw [hx1, hx2]
              have hlast : g (u + (m' : ℝ) / (m' + 1 : ℕ)) ≤
                  ‖f (x (m' + 1 + 1)) - f (x (m' + 1))‖ + ‖f (x 1) - f (x 0)‖ := by
                have hx0 : x 0 = 0 := by simp [x]
                have hx1 : x 1 = u := by simp [x]
                have hxm : x (m' + 1) = u + (m' : ℝ) / (m' + 1 : ℕ) := by
                  simp only [x]; rw [if_neg (by omega), if_pos (by omega)]; simp
                have hxm2 : x (m' + 1 + 1) = 1 := by
                  simp only [x]; rw [if_neg (by omega), if_neg (by omega)]
                rw [hx0, hx1, hxm, hxm2]
                have hper_u : f (u + (m' : ℝ) / (m' + 1 : ℕ) + 1 / (m' + 1 : ℕ)) = f u := by
                  have h1 : u + (m' : ℝ) / (m' + 1 : ℕ) + 1 / (m' + 1 : ℕ) = u + 1 := by
                    have hpos' : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                    push_cast; field_simp [hpos']; ring
                  rw [h1, hper u]
                have hf10 : f 1 = f 0 := by simpa using hper 0
                simp only [g]
                rw [hper_u]
                calc ‖f u - f (u + (m' : ℝ) / (m' + 1 : ℕ))‖
                    = ‖(f u - f 0) + (f 1 - f (u + (m' : ℝ) / (m' + 1 : ℕ)))‖ := by
                      rw [hf10]; congr 1; ring
                  _ ≤ ‖f u - f 0‖ + ‖f 1 - f (u + (m' : ℝ) / (m' + 1 : ℕ))‖ := norm_add_le _ _
                  _ = ‖f 1 - f (u + (m' : ℝ) / (m' + 1 : ℕ))‖ + ‖f u - f 0‖ := add_comm _ _
              linarith [hmid, hlast]
            exact hcmp.trans hvar_real
      _ = (eVariationOn f (Icc 0 1)).toReal / (m : ℝ) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          ring
  · intro j hj
    have hj' : j < m := Finset.mem_range.mp hj
    have h1 := (hsub_int j hj').comp_add_right ((j : ℝ) / m)
    have ha : (j : ℝ) / m - (j : ℝ) / m = 0 := sub_self _
    have hb : ((j + 1 : ℕ) : ℝ) / m - (j : ℝ) / m = 1 / (m : ℝ) := by push_cast; ring
    rwa [ha, hb] at h1

private lemma part8_zygmund (f : ℝ → ℂ) (hper : Periodic f 1)
    (hbv : BoundedVariationOn f (Icc 0 1))
    (α C : ℝ) (hα : 0 < α) (hC : 0 ≤ C)
    (hhol : ∀ x y : ℝ, ‖f x - f y‖ ≤ C * |x - y| ^ α) :
    Summable (fun n : ℤ => ‖fourierCoeff1 f n‖) ∧
    (∑' n : ℤ, ‖fourierCoeff1 f n‖) ≤
      ‖fourierCoeff1 f 0‖ +
        sqrt (C * (eVariationOn f (Icc 0 1)).toReal) *
          (2 : ℝ) ^ (-(1 + α)) / (1 - (2 : ℝ) ^ (-α / 2)) ∧
    TendstoUniformly (fourierPartialSum f) f atTop := by
  have hcont : Continuous f := continuous_of_holder hα hC hhol
  have hL2 : MemLp f 2 (volume.restrict (Ioc 0 1)) :=
    (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        ((hcont.norm.pow 2).intervalIntegrable 0 1))
  let V : ℝ := (eVariationOn f (Icc 0 1)).toReal
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hdyadic : ∀ k : ℕ, ∑ n ∈ dyadicBlock k, ‖fourierCoeff1 f n‖ ≤
      (sqrt (C * V) * (2 : ℝ) ^ (-(1 + α))) * ((2 : ℝ) ^ (-α / 2)) ^ k := by
    intro k
    let m : ℕ := 2 ^ (k + 2)
    have hm1 : 1 ≤ m := Nat.one_le_pow _ _ two_pos
    let h : ℝ := (2 : ℝ) ^ (-(k + 2 : ℤ))
    have hh_eq : h = 1 / (m : ℝ) := by
      simp only [h, m]
      rw [zpow_neg, show (k + 2 : ℤ) = ((k + 2 : ℕ) : ℤ) by omega, zpow_natCast, one_div]
      norm_cast
    have hh_pos : 0 < h := by positivity
    have hL1 := bv_L1_shift_le hper hbv m hm1
    rw [← hh_eq] at hL1
    have hL2_le : ∫ t in (0 : ℝ)..1, ‖f (t + h) - f t‖ ^ 2 ≤ C * V * h ^ (1 + α) := by
      have hc_sq : Continuous (fun t : ℝ => ‖f (t + h) - f t‖ ^ 2) :=
        (((hcont.comp (continuous_id.add continuous_const)).sub hcont).norm).pow 2
      have hc_n : Continuous (fun t : ℝ => ‖f (t + h) - f t‖) :=
        ((hcont.comp (continuous_id.add continuous_const)).sub hcont).norm
      calc ∫ t in (0 : ℝ)..1, ‖f (t + h) - f t‖ ^ 2
          ≤ ∫ t in (0 : ℝ)..1, (C * h ^ α) * ‖f (t + h) - f t‖ := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (hc_sq.intervalIntegrable 0 1) ((hc_n.intervalIntegrable 0 1).const_mul _) fun t _ => ?_
            have h1 : ‖f (t + h) - f t‖ ≤ C * h ^ α := by
              simpa [add_sub_cancel_left, abs_of_pos hh_pos] using hhol (t + h) t
            rw [sq]
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = (C * h ^ α) * ∫ t in (0 : ℝ)..1, ‖f (t + h) - f t‖ :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (C * h ^ α) * (V / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hL1 (mul_nonneg hC (rpow_nonneg hh_pos.le α))
        _ = C * V * h ^ (1 + α) := by
            have hdiv : V / (m : ℝ) = V * h := by rw [hh_eq, mul_one_div]
            rw [hdiv, rpow_add hh_pos, rpow_one]
            ring
    have hsqrt_le : sqrt (∫ t in (0 : ℝ)..1, ‖f (t + h) - f t‖ ^ 2) ≤
        sqrt (C * V) * h ^ ((1 + α) / 2) := by
      calc sqrt (∫ t in (0 : ℝ)..1, ‖f (t + h) - f t‖ ^ 2)
          ≤ sqrt (C * V * h ^ (1 + α)) := sqrt_le_sqrt hL2_le
        _ = sqrt (C * V) * sqrt (h ^ (1 + α)) := sqrt_mul (mul_nonneg hC hV0) _
        _ = sqrt (C * V) * h ^ ((1 + α) / 2) := by
            congr 1
            rw [sqrt_eq_rpow, ← rpow_mul hh_pos.le]; congr 1; ring
    calc ∑ n ∈ dyadicBlock k, ‖fourierCoeff1 f n‖
        ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * sqrt (∫ t in (0 : ℝ)..1, ‖f (t + h) - f t‖ ^ 2) :=
          dyadic_sum_norm_fourierCoeff1_le hper hL2 k
      _ ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * (sqrt (C * V) * h ^ ((1 + α) / 2)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (rpow_nonneg zero_le_two _)
      _ = (sqrt (C * V) * (2 : ℝ) ^ (-(1 + α))) * ((2 : ℝ) ^ (-α / 2)) ^ k := by
          have hh_rpow : h ^ ((1 + α) / 2) = (2 : ℝ) ^ (-((k : ℝ) + 2) * ((1 + α) / 2)) := by
            simp only [h]
            rw [← rpow_intCast (2 : ℝ) (-(k + 2 : ℤ)), ← rpow_mul zero_le_two]
            congr 1; push_cast; ring
          rw [hh_rpow, ← rpow_natCast ((2 : ℝ) ^ (-α / 2)) k,
            ← rpow_mul zero_le_two]
          calc (2 : ℝ) ^ ((k : ℝ) / 2) * (sqrt (C * V) * (2 : ℝ) ^ (-((k : ℝ) + 2) * ((1 + α) / 2)))
              = sqrt (C * V) * ((2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ (-((k : ℝ) + 2) * ((1 + α) / 2))) := by ring
            _ = sqrt (C * V) * (2 : ℝ) ^ ((k : ℝ) / 2 + -((k : ℝ) + 2) * ((1 + α) / 2)) := by
                rw [← rpow_add two_pos]
            _ = sqrt (C * V) * ((2 : ℝ) ^ (-(1 + α)) * (2 : ℝ) ^ ((-α / 2) * (k : ℝ))) := by
                rw [← rpow_add two_pos]; congr 2; ring
            _ = (sqrt (C * V) * (2 : ℝ) ^ (-(1 + α))) * (2 : ℝ) ^ ((-α / 2) * (k : ℝ)) := by ring
  have hr_lt : (2 : ℝ) ^ (-α / 2) < 1 :=
    rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  obtain ⟨hsumm, htsum⟩ := summable_and_tsum_le_of_dyadic
    (mul_nonneg (sqrt_nonneg _) (rpow_nonneg zero_le_two _))
    (rpow_nonneg zero_le_two _) hr_lt hdyadic
  exact ⟨hsumm, htsum, tendstoUniformly_of_summable_fourierCoeff1 hper hcont hsumm⟩

/-! ### Section 6: L² Parseval convergence and sharp BV Fourier decay -/

private lemma fourierCoeff1_partialSum (f : ℝ → ℂ) (N : ℕ) (m : ℤ) :
    fourierCoeff1 (fourierPartialSum f N) m =
      if m ∈ fI (-(N : ℤ)) (N : ℤ) then fourierCoeff1 f m else 0 := by
  unfold fourierCoeff1 fourierPartialSum
  have hrew : (fun t : ℝ => Complex.exp (-2 * rpi * I * (m : ℂ) * (t : ℂ)) *
      ∑ n ∈ fI (-(N : ℤ)) (N : ℤ),
        fourierCoeff1 f n * Complex.exp (2 * rpi * I * (n : ℂ) * (t : ℂ))) =
      fun t : ℝ => ∑ n ∈ fI (-(N : ℤ)) (N : ℤ),
        fourierCoeff1 f n * Complex.exp (2 * rpi * I * ((n - m : ℤ) : ℂ) * (t : ℂ)) := by
    ext t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [hrew, intervalIntegral.integral_finsetSum]
  · have hterm : ∀ n : ℤ,
        ∫ t in (0 : ℝ)..1, fourierCoeff1 f n * Complex.exp (2 * rpi * I * ((n - m : ℤ) : ℂ) * (t : ℂ)) =
          if n = m then fourierCoeff1 f n else 0 := by
      intro n
      rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_zero_one]
      by_cases hnm : n = m
      · simp [hnm]
      · have hne : n - m ≠ 0 := sub_ne_zero.mpr hnm
        simp [hnm, hne]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    rfl
  · intro n _
    exact (by fun_prop : Continuous fun t : ℝ =>
      fourierCoeff1 f n * Complex.exp (2 * rpi * I * ((n - m : ℤ) : ℂ) * (t : ℂ))).intervalIntegrable 0 1

private lemma part9_L2_parseval_and_conv (f : ℝ → ℂ) (_hper : Periodic f 1)
    (hL2 : MemLp f 2 (volume.restrict (Ioc 0 1))) :
    HasSum (fun n : ℤ => ‖fourierCoeff1 f n‖ ^ 2) (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) ∧
    Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..1, ‖fourierPartialSum f N t - f t‖ ^ 2) atTop (𝓝 0) := by
  have hparseval : HasSum (fun n : ℤ => ‖fourierCoeff1 f n‖ ^ 2) (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) := by
    have hp := hasSum_sq_fourierCoeffOn zero_lt_one hL2
    simp only [sub_zero, inv_one, one_smul] at hp
    exact hp.congr_fun fun n => by rw [fourierCoeff1_eq_fourierCoeffOn]
  refine ⟨hparseval, ?_⟩
  have hint_f : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hL2.integrable one_le_two)
  have hL2_eq : ∀ N : ℕ,
      ∫ t in (0 : ℝ)..1, ‖fourierPartialSum f N t - f t‖ ^ 2 =
        (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) - ∑ n ∈ fI (-(N : ℤ)) (N : ℤ), ‖fourierCoeff1 f n‖ ^ 2 := by
    intro N
    have hcont_S : Continuous (fourierPartialSum f N) := by
      unfold fourierPartialSum; fun_prop
    have hL2_S : MemLp (fourierPartialSum f N) 2 (volume.restrict (Ioc 0 1)) :=
      (memLp_two_iff_integrable_sq_norm hcont_S.aestronglyMeasurable).mpr
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          ((hcont_S.norm.pow 2).intervalIntegrable 0 1))
    have hL2_diff : MemLp (fun t => fourierPartialSum f N t - f t) 2 (volume.restrict (Ioc 0 1)) :=
      hL2_S.sub hL2
    have hp_diff : HasSum (fun n : ℤ => ‖fourierCoeff1 (fun t => fourierPartialSum f N t - f t) n‖ ^ 2)
        (∫ t in (0 : ℝ)..1, ‖fourierPartialSum f N t - f t‖ ^ 2) := by
      have hp := hasSum_sq_fourierCoeffOn zero_lt_one hL2_diff
      simp only [sub_zero, inv_one, one_smul] at hp
      exact hp.congr_fun fun n => by rw [fourierCoeff1_eq_fourierCoeffOn]
    have hfc_diff : ∀ n : ℤ,
        ‖fourierCoeff1 (fun t => fourierPartialSum f N t - f t) n‖ ^ 2 =
          if n ∈ fI (-(N : ℤ)) (N : ℤ) then 0 else ‖fourierCoeff1 f n‖ ^ 2 := by
      intro n
      have hsub_fc : fourierCoeff1 (fun t => fourierPartialSum f N t - f t) n =
          fourierCoeff1 (fourierPartialSum f N) n - fourierCoeff1 f n := by
        unfold fourierCoeff1
        have h1 : IntervalIntegrable
            (fun t : ℝ => Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * fourierPartialSum f N t)
            volume 0 1 :=
          (hcont_S.intervalIntegrable 0 1).continuousOn_mul (by fun_prop)
        have h2 : IntervalIntegrable
            (fun t : ℝ => Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f t)
            volume 0 1 :=
          hint_f.continuousOn_mul (by fun_prop)
        rw [← intervalIntegral.integral_sub h1 h2]
        refine intervalIntegral.integral_congr fun t _ => ?_; ring
      rw [hsub_fc, fourierCoeff1_partialSum]
      split_ifs <;> simp
    have hfin : HasSum
        (fun n : ℤ => if n ∈ fI (-(N : ℤ)) (N : ℤ) then ‖fourierCoeff1 f n‖ ^ 2 else 0)
        (∑ n ∈ fI (-(N : ℤ)) (N : ℤ), ‖fourierCoeff1 f n‖ ^ 2) := by
      have hev : ∀ s : Finset ℤ, fI (-(N : ℤ)) (N : ℤ) ⊆ s →
          (∑ n ∈ s, if n ∈ fI (-(N : ℤ)) (N : ℤ) then ‖fourierCoeff1 f n‖ ^ 2 else 0) =
            ∑ n ∈ fI (-(N : ℤ)) (N : ℤ), ‖fourierCoeff1 f n‖ ^ 2 := by
        intro s hs
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hs]
      exact tendsto_atTop_of_eventually_const (i₀ := fI (-(N : ℤ)) (N : ℤ)) hev
    have hsum_add : HasSum
        (fun n : ℤ => (if n ∈ fI (-(N : ℤ)) (N : ℤ) then ‖fourierCoeff1 f n‖ ^ 2 else 0) +
          (if n ∈ fI (-(N : ℤ)) (N : ℤ) then 0 else ‖fourierCoeff1 f n‖ ^ 2))
        ((∑ n ∈ fI (-(N : ℤ)) (N : ℤ), ‖fourierCoeff1 f n‖ ^ 2) +
          ∫ t in (0 : ℝ)..1, ‖fourierPartialSum f N t - f t‖ ^ 2) := by
      refine HasSum.add hfin ?_
      exact hp_diff.congr_fun fun n => (hfc_diff n).symm
    have hsum_eq : (fun n : ℤ => (if n ∈ fI (-(N : ℤ)) (N : ℤ) then ‖fourierCoeff1 f n‖ ^ 2 else 0) +
        (if n ∈ fI (-(N : ℤ)) (N : ℤ) then 0 else ‖fourierCoeff1 f n‖ ^ 2)) =
        fun n => ‖fourierCoeff1 f n‖ ^ 2 := by
      ext n; split_ifs <;> ring
    rw [hsum_eq] at hsum_add
    have heq := hsum_add.unique hparseval
    linarith
  simp_rw [hL2_eq]
  have htend_Icc : Tendsto (fun N : ℕ => ∑ n ∈ fI (-(N : ℤ)) (N : ℤ), ‖fourierCoeff1 f n‖ ^ 2)
      atTop (𝓝 (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2)) := by
    have hhas' : Tendsto (fun s : Finset ℤ => ∑ n ∈ s, ‖fourierCoeff1 f n‖ ^ 2)
        atTop (𝓝 (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2)) := hparseval
    refine hhas'.comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup Int.natAbs, fun N hN n hn => ?_⟩
    rw [Finset.mem_Icc]
    have hle : n.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hn).trans hN
    omega
  have hsub := (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2)).sub htend_Icc
  rwa [sub_self] at hsub

private lemma eVariationOn_range_sum {f : ℝ → ℂ} (hbv : BoundedVariationOn f (Icc 0 1)) (M : ℕ) (hM : 1 ≤ M) :
    ∑ j ∈ fr M, (eVariationOn f (Icc ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M))).toReal =
      (eVariationOn f (Icc 0 1)).toReal := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have henn : ∀ k : ℕ, k ≤ M →
      ∑ j ∈ fr k, eVariationOn f (Icc ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M)) =
        eVariationOn f (Icc (0 : ℝ) ((k : ℝ) / M)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
      have h1 := eVariationOn.Icc_add_Icc (f := f) (s := univ)
        (a := (0 : ℝ)) (b := (k : ℝ) / M) (c := ((k + 1 : ℕ) : ℝ) / M)
        (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hM_pos.le)
        (mem_univ _)
      simpa only [univ_inter] using h1
  have hfull := henn M le_rfl
  rw [div_self hM_pos.ne'] at hfull
  rw [← hfull, ENNReal.toReal_sum]
  intro j hj
  have hj' : j < M := Finset.mem_range.mp hj
  have hsub : Icc ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (by positivity) ((div_le_one hM_pos).mpr (by exact_mod_cast hj'))
  exact ne_top_of_le_ne_top hbv (eVariationOn.mono f hsub)

private lemma part10_bv_decay (f : ℝ → ℂ) (hper : Periodic f 1)
    (hbv : BoundedVariationOn f (Icc 0 1)) (n : ℤ) (hn : n ≠ 0) :
    ‖fourierCoeff1 f n‖ ≤ (eVariationOn f (Icc 0 1)).toReal / (2 * rpi * |(n : ℝ)|) := by
  let V : ℝ := (eVariationOn f (Icc 0 1)).toReal
  have hint_f : IntervalIntegrable f volume 0 1 := bv_intervalIntegrable hbv
  have hint_ef : IntervalIntegrable
      (fun t : ℝ => Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f t) volume 0 1 :=
    hint_f.continuousOn_mul (by fun_prop)
  have hc : (-2 : ℂ) * rpi * I * (n : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
    · exact Complex.ofReal_ne_zero.mpr pi_pos.ne'
    · exact Int.cast_ne_zero.mpr hn
  let F : ℝ → ℂ := fun t => Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) /
    (-2 * rpi * I * (n : ℂ))
  have hF_deriv : ∀ a b : ℝ, ∀ t ∈ uIcc a b,
      HasDerivAt F (Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ))) t := by
    intro _ _ t _
    have h1 : HasDerivAt (fun s : ℝ => (-2 : ℂ) * rpi * I * (n : ℂ) * (s : ℂ))
        (-2 * rpi * I * (n : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
        (-2 * rpi * I * (n : ℂ))
    have h2 := (h1.cexp).div_const (-2 * rpi * I * (n : ℂ))
    have heq : Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) *
        (-2 * rpi * I * (n : ℂ)) / (-2 * rpi * I * (n : ℂ)) =
        Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) :=
      mul_div_cancel_right₀ _ hc
    exact heq ▸ h2
  have hF_int : ∀ a b : ℝ,
      ∫ t in a..b, Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) = F b - F a := by
    intro a b
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (hF_deriv a b)
      ((by fun_prop : Continuous fun t : ℝ =>
        Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ))).intervalIntegrable a b)
  have hF_norm : ∀ t : ℝ, ‖F t‖ = 1 / (2 * rpi * |(n : ℝ)|) := by
    intro t
    simp only [F, norm_div, norm_exp_neg_two_pi_I]
    congr 1
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      norm_eq_abs, abs_of_pos pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]
  have hF_10 : F 1 = F 0 := by
    simp only [F]
    congr 1
    simpa using periodic_exp_neg_two_pi_I n 0
  have hf_10 : f 1 = f 0 := by simpa using hper 0
  -- Prove ‖fourierCoeff1 f n‖ ≤ V / (2π|n|) + V / M for every M ≥ 1
  have hbound_M : ∀ M : ℕ, 1 ≤ M →
      ‖fourierCoeff1 f n‖ ≤ V / (2 * rpi * |(n : ℝ)|) + V / (M : ℝ) := by
    intro M hM
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    let S : ℂ := ∑ j ∈ fr M,
      f ((j : ℝ) / M) * (F (((j + 1 : ℕ) : ℝ) / M) - F ((j : ℝ) / M))
    -- Summation by parts: S = - ∑ (f((j+1)/M) - f(j/M)) * F((j+1)/M)
    have hS_parts : S = -∑ j ∈ fr M,
        (f (((j + 1 : ℕ) : ℝ) / M) - f ((j : ℝ) / M)) * F (((j + 1 : ℕ) : ℝ) / M) := by
      have htel : ∑ j ∈ fr M,
          (f (((j + 1 : ℕ) : ℝ) / M) * F (((j + 1 : ℕ) : ℝ) / M) -
           f ((j : ℝ) / M) * F ((j : ℝ) / M)) = 0 := by
        have hsum := Finset.sum_range_sub (fun j : ℕ => f ((j : ℝ) / M) * F ((j : ℝ) / M)) M
        simp only [Nat.cast_zero, zero_div, div_self hM_pos.ne'] at hsum
        rw [hsum, hf_10, hF_10, sub_self]
      have hcomb : S + ∑ j ∈ fr M,
          (f (((j + 1 : ℕ) : ℝ) / M) - f ((j : ℝ) / M)) * F (((j + 1 : ℕ) : ℝ) / M) = 0 := by
        rw [← Finset.sum_add_distrib]
        convert htel using 1
        refine Finset.sum_congr rfl fun j _ => ?_; ring
      exact eq_neg_of_add_eq_zero_left hcomb
    -- Bound ‖S‖ ≤ V / (2π|n|)
    have hS_bound : ‖S‖ ≤ V / (2 * rpi * |(n : ℝ)|) := by
      rw [hS_parts, norm_neg]
      calc ‖∑ j ∈ fr M,
              (f (((j + 1 : ℕ) : ℝ) / M) - f ((j : ℝ) / M)) * F (((j + 1 : ℕ) : ℝ) / M)‖
          ≤ ∑ j ∈ fr M,
              ‖(f (((j + 1 : ℕ) : ℝ) / M) - f ((j : ℝ) / M)) * F (((j + 1 : ℕ) : ℝ) / M)‖ :=
            norm_sum_le _ _
        _ = (∑ j ∈ fr M, ‖f (((j + 1 : ℕ) : ℝ) / M) - f ((j : ℝ) / M)‖) *
              (1 / (2 * rpi * |(n : ℝ)|)) := by
            simp_rw [norm_mul, hF_norm, ← Finset.sum_mul]
        _ ≤ V * (1 / (2 * rpi * |(n : ℝ)|)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            let u : ℕ → ℝ := fun j => if j ≤ M then (j : ℝ) / M else 1
            have hu_mono : Monotone u := by
              intro i j hij
              simp only [u]
              split_ifs with h1 h2 h3
              · exact div_le_div_of_nonneg_right (by exact_mod_cast hij) hM_pos.le
              · exact (div_le_one hM_pos).mpr (by exact_mod_cast h1)
              · omega
              · exact le_rfl
            have hu_mem : ∀ j : ℕ, u j ∈ Icc (0 : ℝ) 1 := by
              intro j
              simp only [u]
              split_ifs with h1
              · exact ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast h1)⟩
              · exact ⟨zero_le_one, le_rfl⟩
            have hvar := eVariationOn.sum_le (f := f) (s := Icc (0 : ℝ) 1) (n := M) hu_mono hu_mem
            have hle := ENNReal.toReal_mono hbv hvar
            rw [ENNReal.toReal_sum (fun _ _ => edist_ne_top _ _)] at hle
            refine le_trans ?_ hle
            refine le_of_eq (Finset.sum_congr rfl fun j hj => ?_)
            have hj' : j < M := Finset.mem_range.mp hj
            have hu1 : u j = (j : ℝ) / M := by simp [u, hj'.le]
            have hu2 : u (j + 1) = ((j + 1 : ℕ) : ℝ) / M := by simp [u, hj']
            rw [hu1, hu2, edist_dist, dist_eq_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
        _ = V / (2 * rpi * |(n : ℝ)|) := by rw [mul_one_div]
    -- Bound ‖fourierCoeff1 f n - S‖ ≤ V / M
    have hdiff_bound : ‖fourierCoeff1 f n - S‖ ≤ V / (M : ℝ) := by
      have hsplit : fourierCoeff1 f n = ∑ j ∈ fr M,
          ∫ t in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M),
            Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f t := by
        unfold fourierCoeff1
        have hsum := intervalIntegral.sum_integral_adjacent_intervals
          (a := fun j : ℕ => (j : ℝ) / M) (n := M)
          (f := fun t : ℝ => Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f t)
          (μ := volume) fun j hj => by
            refine hint_ef.mono_set ?_
            rw [uIcc_of_le zero_le_one, uIcc_of_le (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hM_pos.le)]
            exact Icc_subset_Icc (by positivity) ((div_le_one hM_pos).mpr (by exact_mod_cast hj))
        simp only [Nat.cast_zero, zero_div, div_self hM_pos.ne'] at hsum
        exact hsum.symm
      have hS_int : S = ∑ j ∈ fr M,
          ∫ t in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M),
            Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f ((j : ℝ) / M) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_mul_const, hF_int, mul_comm]
      rw [hsplit, hS_int, ← Finset.sum_sub_distrib]
      calc ‖∑ j ∈ fr M,
              ((∫ t in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M),
                  Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f t) -
               (∫ t in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M),
                  Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f ((j : ℝ) / M)))‖
          ≤ ∑ j ∈ fr M,
              ‖(∫ t in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M),
                  Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f t) -
               (∫ t in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M),
                  Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f ((j : ℝ) / M))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ fr M,
              (eVariationOn f (Icc ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M))).toReal / (M : ℝ) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj' : j < M := Finset.mem_range.mp hj
            have hle_j : (j : ℝ) / M ≤ ((j + 1 : ℕ) : ℝ) / M :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hM_pos.le
            have hi1 : IntervalIntegrable
                (fun t : ℝ => Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f t)
                volume ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M) := by
              refine hint_ef.mono_set ?_
              rw [uIcc_of_le zero_le_one, uIcc_of_le hle_j]
              exact Icc_subset_Icc (by positivity) ((div_le_one hM_pos).mpr (by exact_mod_cast hj'))
            have hi2 : IntervalIntegrable
                (fun t : ℝ => Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f ((j : ℝ) / M))
                volume ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M) :=
              (by fun_prop : Continuous fun t : ℝ =>
                Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f ((j : ℝ) / M)).intervalIntegrable _ _
            rw [← intervalIntegral.integral_sub hi1 hi2]
            have hsub_ne_top : eVariationOn f (Icc ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M)) ≠ ⊤ :=
              ne_top_of_le_ne_top hbv (eVariationOn.mono f
                (Icc_subset_Icc (by positivity) ((div_le_one hM_pos).mpr (by exact_mod_cast hj'))))
            calc ‖∫ t in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M),
                    (Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f t -
                     Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f ((j : ℝ) / M))‖
                ≤ (eVariationOn f (Icc ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M))).toReal *
                    |((j + 1 : ℕ) : ℝ) / M - (j : ℝ) / M| := by
                  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
                  rw [uIoc_of_le hle_j] at ht
                  have hfac : Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f t -
                      Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * f ((j : ℝ) / M) =
                      Complex.exp (-2 * rpi * I * (n : ℂ) * (t : ℂ)) * (f t - f ((j : ℝ) / M)) := by
                    ring
                  rw [hfac, norm_mul, norm_exp_neg_two_pi_I, one_mul]
                  have hed := eVariationOn.edist_le f
                    (show t ∈ Icc ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M) from ⟨ht.1.le, ht.2⟩)
                    (show (j : ℝ) / M ∈ Icc ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M) from ⟨le_rfl, hle_j⟩)
                  have hle := ENNReal.toReal_mono hsub_ne_top hed
                  rwa [edist_dist, dist_eq_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hle
              _ = (eVariationOn f (Icc ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M))).toReal / (M : ℝ) := by
                  have hlen : ((j + 1 : ℕ) : ℝ) / M - (j : ℝ) / M = 1 / (M : ℝ) := by push_cast; ring
                  rw [hlen, abs_of_pos (by positivity), mul_one_div]
        _ = (∑ j ∈ fr M,
              (eVariationOn f (Icc ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M))).toReal) / (M : ℝ) := by
            rw [Finset.sum_div]
        _ = V / (M : ℝ) := by rw [eVariationOn_range_sum hbv M hM]
    calc ‖fourierCoeff1 f n‖ = ‖(fourierCoeff1 f n - S) + S‖ := by congr 1; ring
      _ ≤ ‖fourierCoeff1 f n - S‖ + ‖S‖ := norm_add_le _ _
      _ ≤ V / (2 * rpi * |(n : ℝ)|) + V / (M : ℝ) := by linarith [hS_bound, hdiff_bound]
  -- Let M → ∞
  have htend : Tendsto (fun M : ℕ => V / (2 * rpi * |(n : ℝ)|) + V / (M : ℝ)) atTop
      (𝓝 (V / (2 * rpi * |(n : ℝ)|) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hbound_M⟩)

end OMA.P_mo_410709

theorem OMA.solution : type_of% @OMA.S_mo_410709.main :=
  ⟨OMA.P_mo_410709.part1_dirichlet_repr,
   OMA.P_mo_410709.part2_riemann_lebesgue,
   OMA.P_mo_410709.part3_dini_pointwise,
   OMA.P_mo_410709.part4_dini_lipschitz,
   OMA.P_mo_410709.part5_holder_uniform,
   OMA.P_mo_410709.part6_sobolev,
   OMA.P_mo_410709.part7_bernstein,
   OMA.P_mo_410709.part8_zygmund,
   OMA.P_mo_410709.part9_L2_parseval_and_conv,
   OMA.P_mo_410709.part10_bv_decay⟩
