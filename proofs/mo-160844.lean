import OMAStatements.S_mo_160844

open OMA.S_mo_160844
open scoped BigOperators

namespace OMA.P_mo_160844

/-! ### Section 1: Analytic and discrete orthogonality of Fourier exponentials -/

private lemma norm_exp_two_pi_I_mul_real (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
  have h : (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma integral_exp_two_pi_I_mul_int (L : ℝ) (hL : 0 < L) (k : ℤ) :
    (∫ x in (0 : ℝ)..L, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) / (L : ℂ))) =
      if k = 0 then (L : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [intervalIntegral.integral_const]
  · rw [if_neg hk]
    set a : ℂ := 2 * Real.pi * Complex.I * (k : ℂ) / (L : ℂ)
    have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have hk_ne : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have ha : a ≠ 0 := by
      refine div_ne_zero ?_ hL_ne
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero)
        hk_ne
    have hrew : ∀ x : ℝ,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) / (L : ℂ)) =
          Complex.exp (a * (x : ℂ)) := by
      intro x
      congr 1
      dsimp only [a]
      ring
    simp_rw [hrew]
    let F : ℝ → ℂ := fun x => a⁻¹ * Complex.exp (a * (x : ℂ))
    have hderiv : ∀ x : ℝ, HasDerivAt F (Complex.exp (a * (x : ℂ))) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => a * (t : ℂ)) a x := by
        simpa using h1.const_mul a
      have h3 : HasDerivAt (fun t : ℝ => Complex.exp (a * (t : ℂ)))
          (Complex.exp (a * (x : ℂ)) * a) x := h2.cexp
      have h4 : HasDerivAt F (a⁻¹ * (Complex.exp (a * (x : ℂ)) * a)) x := h3.const_mul a⁻¹
      convert h4 using 1
      field_simp [ha]
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (a * (x : ℂ))) MeasureTheory.volume 0 L :=
      Continuous.intervalIntegrable (by fun_prop) 0 L
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) hint]
    have haL : a * (L : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [a]
      field_simp [hL_ne]
    simp only [F, haL, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      Complex.exp_int_mul_two_pi_mul_I, sub_self]

private lemma root_of_unity_orthogonality (N : ℕ) (hN : 0 < N) (k : ℤ) :
    (N : ℂ)⁻¹ * ∑ r ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ k then 1 else 0 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))
  have hterm : ∀ r : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (N : ℂ)) = z ^ r := by
    intro r
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  by_cases hdvd : (N : ℤ) ∣ k
  · rw [if_pos hdvd]
    rcases hdvd with ⟨q, rfl⟩
    have hz : z = 1 := by
      dsimp only [z]
      have harg : 2 * Real.pi * Complex.I * ((N * q : ℤ) : ℂ) / (N : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hN_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hz, hN_ne]
  · rw [if_neg hdvd]
    have hz_ne : z ≠ 1 := by
      intro hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨q, hq⟩
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hk_eq : (k : ℂ) = (N : ℂ) * (q : ℂ) := by
        have h1 : (2 * Real.pi * Complex.I) * ((k : ℂ) / (N : ℂ)) =
            (2 * Real.pi * Complex.I) * (q : ℂ) := by
          calc
            (2 * Real.pi * Complex.I) * ((k : ℂ) / (N : ℂ))
                = 2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ) := by ring
            _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
            _ = (2 * Real.pi * Complex.I) * (q : ℂ) := by ring
        have h2 : (k : ℂ) / (N : ℂ) = (q : ℂ) := mul_left_cancel₀ h2piI h1
        exact ((div_eq_iff hN_ne).mp h2).trans (mul_comm _ _)
      have hk_int : k = (N : ℤ) * q := by
        exact_mod_cast hk_eq
      exact hdvd ⟨q, hk_int⟩
    have hzN : z ^ N = 1 := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : (∑ r ∈ Finset.range N, z ^ r) * (z - 1) = 0 := by
      rw [geom_sum_mul, hzN, sub_self]
    have hsum0 : ∑ r ∈ Finset.range N, z ^ r = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)
    rw [hsum0, mul_zero]

private lemma intervalIntegral_tsum_of_norm_le {ι : Type*} [Countable ι]
    {L : ℝ} (hL : 0 ≤ L) {g : ι → ℝ → ℂ} {b : ι → ℝ}
    (hg_cont : ∀ i, Continuous (g i))
    (hg_le : ∀ i x, ‖g i x‖ ≤ b i)
    (hb : Summable b) :
    (∫ x in (0 : ℝ)..L, ∑' i, g i x) = ∑' i, ∫ x in (0 : ℝ)..L, g i x := by
  simp_rw [intervalIntegral.integral_of_le hL]
  set μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 L)
  have hb_nn : ∀ i, 0 ≤ b i := fun i => le_trans (norm_nonneg (g i 0)) (hg_le i 0)
  have htop : (∑' i, ∫⁻ x, ‖g i x‖ₑ ∂μ) ≠ ⊤ := by
    have hle : (∑' i, ∫⁻ x, ‖g i x‖ₑ ∂μ) ≤
        (∑' i, ENNReal.ofReal (b i)) * ENNReal.ofReal L := by
      rw [← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum fun i => ?_
      calc
        ∫⁻ x, ‖g i x‖ₑ ∂μ ≤ ∫⁻ _x, ENNReal.ofReal (b i) ∂μ := by
          refine MeasureTheory.lintegral_mono fun x => ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hg_le i x)
        _ = ENNReal.ofReal (b i) * μ Set.univ := by rw [MeasureTheory.lintegral_const]
        _ = ENNReal.ofReal (b i) * ENNReal.ofReal L := by
          simp [μ, Real.volume_Ioc]
    have hfin : (∑' i, ENNReal.ofReal (b i)) * ENNReal.ofReal L ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hb_nn hb]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin hle
  exact MeasureTheory.integral_tsum (fun i => (hg_cont i).aestronglyMeasurable) htop

/-! ### Section 2: CFT recovery and exact Poisson aliasing identities (1D and 2D) -/

private lemma cft1D_fourierEval1D {L : ℝ} (hL : 0 < L) {c : ℤ → ℂ}
    (hc : Summable (fun m => ‖c m‖)) (ξ : ℤ) :
    cft1D L (fourierEval1D L c) ξ = c ξ := by
  unfold cft1D fourierEval1D
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hmul : ∀ x : ℝ,
      (∑' m : ℤ, c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (L : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ) / (L : ℂ)) =
      ∑' m : ℤ, c m * Complex.exp (2 * Real.pi * Complex.I * ((m - ξ : ℤ) : ℂ) * (x : ℂ) / (L : ℂ)) := by
    intro x
    rw [← tsum_mul_right]
    congr 1
    ext m
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hmul]
  have hswap := intervalIntegral_tsum_of_norm_le hL.le
    (g := fun m x => c m * Complex.exp (2 * Real.pi * Complex.I * ((m - ξ : ℤ) : ℂ) * (x : ℂ) / (L : ℂ)))
    (b := fun m => ‖c m‖)
    (fun m => by fun_prop)
    (fun m x => by
      rw [norm_mul]
      have harg : 2 * Real.pi * Complex.I * ((m - ξ : ℤ) : ℂ) * (x : ℂ) / (L : ℂ) =
          2 * Real.pi * Complex.I * ((((m - ξ : ℤ) : ℝ) * x / L : ℝ) : ℂ) := by
        push_cast
        ring
      rw [harg, norm_exp_two_pi_I_mul_real, mul_one])
    hc
  rw [hswap]
  have hterm : ∀ m : ℤ,
      (∫ x in (0 : ℝ)..L,
        c m * Complex.exp (2 * Real.pi * Complex.I * ((m - ξ : ℤ) : ℂ) * (x : ℂ) / (L : ℂ))) =
      if m = ξ then (L : ℂ) * c ξ else 0 := by
    intro m
    rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_mul_int L hL (m - ξ)]
    by_cases hm : m = ξ
    · subst hm
      simp [mul_comm]
    · have hsub : m - ξ ≠ 0 := sub_ne_zero.mpr hm
      simp [hm, hsub]
  simp_rw [hterm]
  rw [tsum_ite_eq]
  field_simp [hL_ne]

private lemma cft2D_fourierEval2D {L : ℝ} (hL : 0 < L) {c : ℤ × ℤ → ℂ}
    (hc : Summable (fun m => ‖c m‖)) (ξ : ℤ × ℤ) :
    cft2D L (fourierEval2D L c) ξ = c ξ := by
  unfold cft2D fourierEval2D
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..L,
        (∑' m : ℤ × ℤ, c m * Complex.exp
          (2 * Real.pi * Complex.I * ((m.1 : ℂ) * (x : ℂ) / (L : ℂ) + (m.2 : ℂ) * (y : ℂ) / (L : ℂ)))) *
          Complex.exp (-2 * Real.pi * Complex.I * ((ξ.1 : ℂ) * (x : ℂ) / (L : ℂ) + (ξ.2 : ℂ) * (y : ℂ) / (L : ℂ)))) =
      ∑' m₁ : ℤ, (L : ℂ) * c (m₁, ξ.2) *
        Complex.exp (2 * Real.pi * Complex.I * ((m₁ - ξ.1 : ℤ) : ℂ) * (x : ℂ) / (L : ℂ)) := by
    intro x
    have hmul : ∀ y : ℝ,
        (∑' m : ℤ × ℤ, c m * Complex.exp
          (2 * Real.pi * Complex.I * ((m.1 : ℂ) * (x : ℂ) / (L : ℂ) + (m.2 : ℂ) * (y : ℂ) / (L : ℂ)))) *
          Complex.exp (-2 * Real.pi * Complex.I * ((ξ.1 : ℂ) * (x : ℂ) / (L : ℂ) + (ξ.2 : ℂ) * (y : ℂ) / (L : ℂ))) =
        ∑' m : ℤ × ℤ, (c m * Complex.exp (2 * Real.pi * Complex.I * ((m.1 - ξ.1 : ℤ) : ℂ) * (x : ℂ) / (L : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * ((m.2 - ξ.2 : ℤ) : ℂ) * (y : ℂ) / (L : ℂ)) := by
      intro y
      rw [← tsum_mul_right]
      congr 1
      ext m
      rw [mul_assoc (c m), ← Complex.exp_add, mul_assoc (c m), ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [hmul]
    have hswap := intervalIntegral_tsum_of_norm_le hL.le
      (g := fun (m : ℤ × ℤ) y =>
        (c m * Complex.exp (2 * Real.pi * Complex.I * ((m.1 - ξ.1 : ℤ) : ℂ) * (x : ℂ) / (L : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * ((m.2 - ξ.2 : ℤ) : ℂ) * (y : ℂ) / (L : ℂ)))
      (b := fun m => ‖c m‖)
      (fun m => by fun_prop)
      (fun m y => by
        rw [norm_mul, norm_mul]
        have h1 : 2 * Real.pi * Complex.I * ((m.1 - ξ.1 : ℤ) : ℂ) * (x : ℂ) / (L : ℂ) =
            2 * Real.pi * Complex.I * ((((m.1 - ξ.1 : ℤ) : ℝ) * x / L : ℝ) : ℂ) := by
          push_cast; ring
        have h2 : 2 * Real.pi * Complex.I * ((m.2 - ξ.2 : ℤ) : ℂ) * (y : ℂ) / (L : ℂ) =
            2 * Real.pi * Complex.I * ((((m.2 - ξ.2 : ℤ) : ℝ) * y / L : ℝ) : ℂ) := by
          push_cast; ring
        rw [h1, h2, norm_exp_two_pi_I_mul_real, norm_exp_two_pi_I_mul_real, mul_one, mul_one])
      hc
    rw [hswap]
    have hterm : ∀ m : ℤ × ℤ,
        (∫ y in (0 : ℝ)..L,
          (c m * Complex.exp (2 * Real.pi * Complex.I * ((m.1 - ξ.1 : ℤ) : ℂ) * (x : ℂ) / (L : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ((m.2 - ξ.2 : ℤ) : ℂ) * (y : ℂ) / (L : ℂ))) =
        if m.2 = ξ.2 then
          (L : ℂ) * c m * Complex.exp (2 * Real.pi * Complex.I * ((m.1 - ξ.1 : ℤ) : ℂ) * (x : ℂ) / (L : ℂ))
        else 0 := by
      intro m
      rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_mul_int L hL (m.2 - ξ.2)]
      by_cases hm2 : m.2 = ξ.2
      · simp [hm2]
        ring
      · have hsub : m.2 - ξ.2 ≠ 0 := sub_ne_zero.mpr hm2
        simp [hm2, hsub]
    simp_rw [hterm]
    have hinj_slice : Function.Injective (fun m₁ : ℤ => (m₁, ξ.2)) :=
      fun a b hab => (Prod.mk.inj hab).1
    have heq := hinj_slice.tsum_eq
      (f := fun m : ℤ × ℤ =>
        if m.2 = ξ.2 then
          (L : ℂ) * c m * Complex.exp (2 * Real.pi * Complex.I * ((m.1 - ξ.1 : ℤ) : ℂ) * (x : ℂ) / (L : ℂ))
        else 0)
      (fun m hm => by
        by_contra hnot
        apply hm
        have hm2 : m.2 ≠ ξ.2 := fun h2 => hnot ⟨m.1, Prod.ext rfl h2.symm⟩
        simp [hm2])
    rw [← heq]
    simp
  simp_rw [hinner]
  have hc_slice : Summable (fun m₁ : ℤ => L * ‖c (m₁, ξ.2)‖) := by
    refine Summable.mul_left L ?_
    exact hc.comp_injective (fun a b hab => (Prod.mk.inj hab).1)
  have hswap2 := intervalIntegral_tsum_of_norm_le hL.le
    (g := fun (m₁ : ℤ) x =>
      (L : ℂ) * c (m₁, ξ.2) *
        Complex.exp (2 * Real.pi * Complex.I * ((m₁ - ξ.1 : ℤ) : ℂ) * (x : ℂ) / (L : ℂ)))
    (b := fun m₁ => L * ‖c (m₁, ξ.2)‖)
    (fun m₁ => by fun_prop)
    (fun m₁ x => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le]
      have h1 : 2 * Real.pi * Complex.I * ((m₁ - ξ.1 : ℤ) : ℂ) * (x : ℂ) / (L : ℂ) =
          2 * Real.pi * Complex.I * ((((m₁ - ξ.1 : ℤ) : ℝ) * x / L : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, norm_exp_two_pi_I_mul_real, mul_one])
    hc_slice
  rw [hswap2]
  have hterm2 : ∀ m₁ : ℤ,
      (∫ x in (0 : ℝ)..L,
        (L : ℂ) * c (m₁, ξ.2) *
          Complex.exp (2 * Real.pi * Complex.I * ((m₁ - ξ.1 : ℤ) : ℂ) * (x : ℂ) / (L : ℂ))) =
      if m₁ = ξ.1 then (L : ℂ) ^ 2 * c ξ else 0 := by
    intro m₁
    rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_mul_int L hL (m₁ - ξ.1)]
    by_cases hm1 : m₁ = ξ.1
    · subst hm1
      simp
      ring
    · have hsub : m₁ - ξ.1 ≠ 0 := sub_ne_zero.mpr hm1
      simp [hm1, hsub]
  simp_rw [hterm2]
  rw [tsum_ite_eq]
  field_simp [hL_ne]

private lemma dft1D_fourierEval1D {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    {c : ℤ → ℂ} (hc : Summable (fun m => ‖c m‖)) (ξ : ℤ) :
    dft1D L N (fourierEval1D L c) ξ = ∑' j : ℤ, c (ξ + (N : ℤ) * j) := by
  unfold dft1D fourierEval1D
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hterm : ∀ r : ℕ,
      (∑' m : ℤ, c m * Complex.exp
        (2 * Real.pi * Complex.I * (m : ℂ) * (((r : ℝ) * L / (N : ℝ) : ℝ) : ℂ) / (L : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (r : ℂ) / (N : ℂ)) =
      ∑' m : ℤ, c m * Complex.exp
        (2 * Real.pi * Complex.I * ((m - ξ : ℤ) : ℂ) * (r : ℂ) / (N : ℂ)) := by
    intro r
    rw [← tsum_mul_right]
    congr 1
    ext m
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [hL_ne]
    ring
  simp_rw [hterm]
  have hsumm : ∀ r ∈ Finset.range N,
      Summable (fun m : ℤ => c m * Complex.exp
        (2 * Real.pi * Complex.I * ((m - ξ : ℤ) : ℂ) * (r : ℂ) / (N : ℂ))) := by
    intro r _
    refine Summable.of_norm ?_
    refine hc.congr fun m => ?_
    rw [norm_mul]
    have harg : 2 * Real.pi * Complex.I * ((m - ξ : ℤ) : ℂ) * (r : ℂ) / (N : ℂ) =
        2 * Real.pi * Complex.I * ((((m - ξ : ℤ) : ℝ) * (r : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, norm_exp_two_pi_I_mul_real, mul_one]
  rw [← Summable.tsum_finsetSum hsumm, ← tsum_mul_left]
  have hsimp : ∀ m : ℤ,
      (N : ℂ)⁻¹ * ∑ r ∈ Finset.range N,
        c m * Complex.exp (2 * Real.pi * Complex.I * ((m - ξ : ℤ) : ℂ) * (r : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ (m - ξ) then c m else 0 := by
    intro m
    rw [← Finset.mul_sum, mul_left_comm, root_of_unity_orthogonality N hN (m - ξ)]
    split_ifs <;> ring
  simp_rw [hsimp]
  have hinj : Function.Injective (fun j : ℤ => ξ + (N : ℤ) * j) := by
    intro a b hab
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN.ne') (add_left_cancel hab)
  have heq := hinj.tsum_eq (f := fun m : ℤ => if (N : ℤ) ∣ (m - ξ) then c m else 0) (fun m hm => by
    by_contra hnot
    apply hm
    have hndvd : ¬ ((N : ℤ) ∣ (m - ξ)) := by
      rintro ⟨j, hj⟩
      exact hnot ⟨j, by linarith⟩
    simp [hndvd])
  rw [← heq]
  simp

private lemma dft2D_fourierEval2D {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    {c : ℤ × ℤ → ℂ} (hc : Summable (fun m => ‖c m‖)) (ξ : ℤ × ℤ) :
    dft2D L N (fourierEval2D L c) ξ =
      ∑' j : ℤ × ℤ, c (ξ.1 + (N : ℤ) * j.1, ξ.2 + (N : ℤ) * j.2) := by
  unfold dft2D fourierEval2D
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hterm : ∀ r₁ r₂ : ℕ,
      (∑' m : ℤ × ℤ, c m * Complex.exp
        (2 * Real.pi * Complex.I *
          ((m.1 : ℂ) * (((r₁ : ℝ) * L / (N : ℝ) : ℝ) : ℂ) / (L : ℂ) +
           (m.2 : ℂ) * (((r₂ : ℝ) * L / (N : ℝ) : ℝ) : ℂ) / (L : ℂ)))) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ((ξ.1 : ℂ) * (r₁ : ℂ) / (N : ℂ) + (ξ.2 : ℂ) * (r₂ : ℂ) / (N : ℂ))) =
      ∑' m : ℤ × ℤ, c m *
        (Complex.exp (2 * Real.pi * Complex.I * ((m.1 - ξ.1 : ℤ) : ℂ) * (r₁ : ℂ) / (N : ℂ)) *
         Complex.exp (2 * Real.pi * Complex.I * ((m.2 - ξ.2 : ℤ) : ℂ) * (r₂ : ℂ) / (N : ℂ))) := by
    intro r₁ r₂
    rw [← tsum_mul_right]
    congr 1
    ext m
    rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [hL_ne]
    ring
  simp_rw [hterm]
  have hsumm2 : ∀ r₁ r₂ : ℕ,
      Summable (fun m : ℤ × ℤ => c m *
        (Complex.exp (2 * Real.pi * Complex.I * ((m.1 - ξ.1 : ℤ) : ℂ) * (r₁ : ℂ) / (N : ℂ)) *
         Complex.exp (2 * Real.pi * Complex.I * ((m.2 - ξ.2 : ℤ) : ℂ) * (r₂ : ℂ) / (N : ℂ)))) := by
    intro r₁ r₂
    refine Summable.of_norm ?_
    refine hc.congr fun m => ?_
    rw [norm_mul, norm_mul]
    have h1 : 2 * Real.pi * Complex.I * ((m.1 - ξ.1 : ℤ) : ℂ) * (r₁ : ℂ) / (N : ℂ) =
        2 * Real.pi * Complex.I * ((((m.1 - ξ.1 : ℤ) : ℝ) * (r₁ : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    have h2 : 2 * Real.pi * Complex.I * ((m.2 - ξ.2 : ℤ) : ℂ) * (r₂ : ℂ) / (N : ℂ) =
        2 * Real.pi * Complex.I * ((((m.2 - ξ.2 : ℤ) : ℝ) * (r₂ : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, h2, norm_exp_two_pi_I_mul_real, norm_exp_two_pi_I_mul_real, mul_one, mul_one]
  have hswap_inner : ∀ r₁ : ℕ,
      (∑ r₂ ∈ Finset.range N, ∑' m : ℤ × ℤ, c m *
        (Complex.exp (2 * Real.pi * Complex.I * ((m.1 - ξ.1 : ℤ) : ℂ) * (r₁ : ℂ) / (N : ℂ)) *
         Complex.exp (2 * Real.pi * Complex.I * ((m.2 - ξ.2 : ℤ) : ℂ) * (r₂ : ℂ) / (N : ℂ)))) =
      ∑' m : ℤ × ℤ, ∑ r₂ ∈ Finset.range N, c m *
        (Complex.exp (2 * Real.pi * Complex.I * ((m.1 - ξ.1 : ℤ) : ℂ) * (r₁ : ℂ) / (N : ℂ)) *
         Complex.exp (2 * Real.pi * Complex.I * ((m.2 - ξ.2 : ℤ) : ℂ) * (r₂ : ℂ) / (N : ℂ))) :=
    fun r₁ => (Summable.tsum_finsetSum (fun r₂ _ => hsumm2 r₁ r₂)).symm
  simp_rw [hswap_inner]
  have hsumm1 : ∀ r₁ ∈ Finset.range N,
      Summable (fun m : ℤ × ℤ => ∑ r₂ ∈ Finset.range N, c m *
        (Complex.exp (2 * Real.pi * Complex.I * ((m.1 - ξ.1 : ℤ) : ℂ) * (r₁ : ℂ) / (N : ℂ)) *
         Complex.exp (2 * Real.pi * Complex.I * ((m.2 - ξ.2 : ℤ) : ℂ) * (r₂ : ℂ) / (N : ℂ)))) :=
    fun r₁ _ => summable_sum (fun r₂ _ => hsumm2 r₁ r₂)
  rw [← Summable.tsum_finsetSum hsumm1, ← tsum_mul_left]
  have hsimp : ∀ m : ℤ × ℤ,
      ((N : ℂ) ^ 2)⁻¹ * ∑ r₁ ∈ Finset.range N, ∑ r₂ ∈ Finset.range N, c m *
        (Complex.exp (2 * Real.pi * Complex.I * ((m.1 - ξ.1 : ℤ) : ℂ) * (r₁ : ℂ) / (N : ℂ)) *
         Complex.exp (2 * Real.pi * Complex.I * ((m.2 - ξ.2 : ℤ) : ℂ) * (r₂ : ℂ) / (N : ℂ))) =
      if (N : ℤ) ∣ (m.1 - ξ.1) ∧ (N : ℤ) ∣ (m.2 - ξ.2) then c m else 0 := by
    intro m
    have hfac :
        ((N : ℂ) ^ 2)⁻¹ * ∑ r₁ ∈ Finset.range N, ∑ r₂ ∈ Finset.range N, c m *
          (Complex.exp (2 * Real.pi * Complex.I * ((m.1 - ξ.1 : ℤ) : ℂ) * (r₁ : ℂ) / (N : ℂ)) *
           Complex.exp (2 * Real.pi * Complex.I * ((m.2 - ξ.2 : ℤ) : ℂ) * (r₂ : ℂ) / (N : ℂ))) =
        c m *
          (((N : ℂ)⁻¹ * ∑ r₁ ∈ Finset.range N,
              Complex.exp (2 * Real.pi * Complex.I * ((m.1 - ξ.1 : ℤ) : ℂ) * (r₁ : ℂ) / (N : ℂ))) *
           ((N : ℂ)⁻¹ * ∑ r₂ ∈ Finset.range N,
              Complex.exp (2 * Real.pi * Complex.I * ((m.2 - ξ.2 : ℤ) : ℂ) * (r₂ : ℂ) / (N : ℂ)))) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hfac, root_of_unity_orthogonality N hN (m.1 - ξ.1),
      root_of_unity_orthogonality N hN (m.2 - ξ.2)]
    split_ifs <;> simp_all
  simp_rw [hsimp]
  have hinj : Function.Injective (fun j : ℤ × ℤ => (ξ.1 + (N : ℤ) * j.1, ξ.2 + (N : ℤ) * j.2)) := by
    intro a b hab
    rcases Prod.mk.inj hab with ⟨h1, h2⟩
    have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    exact Prod.ext (mul_left_cancel₀ hN0 (add_left_cancel h1))
      (mul_left_cancel₀ hN0 (add_left_cancel h2))
  have heq := hinj.tsum_eq
    (f := fun m : ℤ × ℤ => if (N : ℤ) ∣ (m.1 - ξ.1) ∧ (N : ℤ) ∣ (m.2 - ξ.2) then c m else 0)
    (fun m hm => by
      by_contra hnot
      apply hm
      have hndvd : ¬ ((N : ℤ) ∣ (m.1 - ξ.1) ∧ (N : ℤ) ∣ (m.2 - ξ.2)) := by
        rintro ⟨⟨j1, hj1⟩, ⟨j2, hj2⟩⟩
        exact hnot ⟨(j1, j2), Prod.ext (by linarith) (by linarith)⟩
      simp [hndvd])
  rw [← heq]
  simp

private lemma dft1D_sub_cft1D {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    {c : ℤ → ℂ} (hc : Summable (fun m => ‖c m‖)) (ξ : ℤ) :
    dft1D L N (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ =
      ∑' j : ℤ, if j = 0 then 0 else c (ξ + (N : ℤ) * j) := by
  rw [dft1D_fourierEval1D hL hN hc ξ, cft1D_fourierEval1D hL hc ξ]
  have hinj : Function.Injective (fun j : ℤ => ξ + (N : ℤ) * j) := by
    intro a b hab
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN.ne') (add_left_cancel hab)
  have hs : Summable (fun j : ℤ => c (ξ + (N : ℤ) * j)) :=
    Summable.of_norm (hc.comp_injective hinj)
  have hsplit := hs.tsum_eq_add_tsum_ite (0 : ℤ)
  simp only [mul_zero, add_zero] at hsplit
  rw [hsplit, add_sub_cancel_left]

private lemma dft2D_sub_cft2D {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    {c : ℤ × ℤ → ℂ} (hc : Summable (fun m => ‖c m‖)) (ξ : ℤ × ℤ) :
    dft2D L N (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ =
      ∑' j : ℤ × ℤ, if j = 0 then 0 else c (ξ.1 + (N : ℤ) * j.1, ξ.2 + (N : ℤ) * j.2) := by
  rw [dft2D_fourierEval2D hL hN hc ξ, cft2D_fourierEval2D hL hc ξ]
  have hinj : Function.Injective (fun j : ℤ × ℤ => (ξ.1 + (N : ℤ) * j.1, ξ.2 + (N : ℤ) * j.2)) := by
    intro a b hab
    rcases Prod.mk.inj hab with ⟨h1, h2⟩
    have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    exact Prod.ext (mul_left_cancel₀ hN0 (add_left_cancel h1))
      (mul_left_cancel₀ hN0 (add_left_cancel h2))
  have hs : Summable (fun j : ℤ × ℤ => c (ξ.1 + (N : ℤ) * j.1, ξ.2 + (N : ℤ) * j.2)) :=
    Summable.of_norm (hc.comp_injective hinj)
  have hsplit := hs.tsum_eq_add_tsum_ite (0 : ℤ × ℤ)
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, Prod.mk.eta] at hsplit
  rw [hsplit, add_sub_cancel_left]

/-! ### Section 3: Helper lemmas, Cauchy-Schwarz, shifted-lattice bounds, and zeta sums -/

private lemma mem_freqGrid1D_iff (M : ℕ) (ξ : ℤ) :
    ξ ∈ freqGrid1D M ↔ -(M : ℤ) ≤ ξ ∧ ξ < (M : ℤ) :=
  Finset.mem_Ico

private lemma mem_freqGrid2D_iff (M : ℕ) (ξ : ℤ × ℤ) :
    ξ ∈ freqGrid2D M ↔ (-(M : ℤ) ≤ ξ.1 ∧ ξ.1 < (M : ℤ)) ∧ (-(M : ℤ) ≤ ξ.2 ∧ ξ.2 < (M : ℤ)) := by
  unfold freqGrid2D
  rw [Finset.mem_product, mem_freqGrid1D_iff, mem_freqGrid1D_iff]

private lemma euclidNorm2D_nonneg (m : ℤ × ℤ) : 0 ≤ euclidNorm2D m :=
  Real.sqrt_nonneg _

private lemma abs_int_eq_natAbs_cast (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  have h : ((z.natAbs : ℤ) : ℝ) = (z.natAbs : ℝ) := Int.cast_natCast z.natAbs
  rw [← h, Int.natCast_natAbs, Int.cast_abs]

private lemma tsum_mul_summable {ι : Type*} {a b : ι → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha : Summable (fun i => a i ^ 2)) (hb : Summable (fun i => b i ^ 2)) :
    Summable (fun i => a i * b i) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (ha0 i) (hb0 i)) (fun i => ?_)
    ((ha.add hb).div_const 2)
  nlinarith [sq_nonneg (a i - b i)]

private lemma tsum_cauchy_schwarz_sq {ι : Type*} {a b : ι → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha : Summable (fun i => a i ^ 2)) (hb : Summable (fun i => b i ^ 2)) :
    (∑' i, a i * b i) ^ 2 ≤ (∑' i, a i ^ 2) * (∑' i, b i ^ 2) := by
  have hab : Summable (fun i => a i * b i) := tsum_mul_summable ha0 hb0 ha hb
  have hA0 : 0 ≤ ∑' i, a i ^ 2 := tsum_nonneg (fun i => sq_nonneg (a i))
  have hB0 : 0 ≤ ∑' i, b i ^ 2 := tsum_nonneg (fun i => sq_nonneg (b i))
  have hle_sqrt : ∑' i, a i * b i ≤ Real.sqrt ((∑' i, a i ^ 2) * (∑' i, b i ^ 2)) := by
    refine le_of_tendsto hab.hasSum (Filter.Eventually.of_forall fun s => ?_)
    refine Real.le_sqrt_of_sq_le ?_
    calc
      (∑ i ∈ s, a i * b i) ^ 2
          ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq s a b
      _ ≤ (∑' i, a i ^ 2) * (∑' i, b i ^ 2) :=
          mul_le_mul (ha.sum_le_tsum s (fun i _ => sq_nonneg (a i)))
            (hb.sum_le_tsum s (fun i _ => sq_nonneg (b i)))
            (Finset.sum_nonneg (fun i _ => sq_nonneg (b i))) hA0
  have hsum_nn : 0 ≤ ∑' i, a i * b i := tsum_nonneg (fun i => mul_nonneg (ha0 i) (hb0 i))
  calc
    (∑' i, a i * b i) ^ 2
        ≤ (Real.sqrt ((∑' i, a i ^ 2) * (∑' i, b i ^ 2))) ^ 2 :=
          pow_le_pow_left₀ hsum_nn hle_sqrt 2
    _ = (∑' i, a i ^ 2) * (∑' i, b i ^ 2) := Real.sq_sqrt (mul_nonneg hA0 hB0)

private lemma summable_and_tsum_zero_ite {α : Type*} [Zero α] [DecidableEq α]
    {β : Type*} (e : β ≃ {x : α // x ≠ 0}) {f : α → ℝ}
    (hf : Summable (fun b => f (e b).1)) :
    Summable (fun x : α => if x = 0 then (0 : ℝ) else f x) ∧
    (∑' x : α, if x = 0 then (0 : ℝ) else f x) = ∑' b : β, f (e b).1 := by
  let g : α → ℝ := fun x => if x = 0 then 0 else f x
  let i : β → α := fun b => (e b).1
  have hi : Function.Injective i := Subtype.val_injective.comp e.injective
  have hzero : ∀ x ∉ Set.range i, g x = 0 := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [g, hx0]
    · exfalso
      exact hx ⟨e.symm ⟨x, hx0⟩, by simp [i]⟩
  have hcomp : (fun b => g (i b)) = fun b => f (e b).1 := by
    ext b
    simp [g, i, (e b).2]
  have hhas : HasSum (fun b => g (i b)) (∑' b, f (e b).1) := by
    rw [hcomp]
    exact hf.hasSum
  have hhas_g : HasSum g (∑' b, f (e b).1) := (hi.hasSum_iff hzero).mp hhas
  exact ⟨hhas_g.summable, hhas_g.tsum_eq⟩

private lemma summable_realZeta {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => ((n + 1 : ℝ)) ^ (-s)) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) := Real.summable_nat_rpow_inv.mpr hs
  have h2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ s)⁻¹) :=
    (summable_nat_add_iff 1).mpr h1
  refine h2.congr fun n => ?_
  push_cast
  rw [Real.rpow_neg (by positivity)]

private lemma realZeta_nonneg (s : ℝ) : 0 ≤ realZeta s :=
  tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _

private lemma aliasConst1D_nonneg (k : ℝ) : 0 ≤ aliasConst1D k := by
  unfold aliasConst1D
  exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
    (realZeta_nonneg _)

private lemma aliasConst2D_nonneg (k : ℝ) : 0 ≤ aliasConst2D k := by
  unfold aliasConst2D
  exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
    (realZeta_nonneg _)

private lemma abs_le_euclidNorm2D_fst (m : ℤ × ℤ) : |(m.1 : ℝ)| ≤ euclidNorm2D m := by
  unfold euclidNorm2D
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  nlinarith

private lemma abs_le_euclidNorm2D_snd (m : ℤ × ℤ) : |(m.2 : ℝ)| ≤ euclidNorm2D m := by
  unfold euclidNorm2D
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  nlinarith

private lemma max_abs_le_euclidNorm2D (m : ℤ × ℤ) :
    max |(m.1 : ℝ)| |(m.2 : ℝ)| ≤ euclidNorm2D m :=
  max_le (abs_le_euclidNorm2D_fst m) (abs_le_euclidNorm2D_snd m)

private lemma max_abs_pos_of_ne_zero {m : ℤ × ℤ} (hm : m ≠ 0) :
    0 < max |(m.1 : ℝ)| |(m.2 : ℝ)| := by
  by_contra h
  push Not at h
  have h1 : (m.1 : ℝ) = 0 := abs_nonpos_iff.mp (le_trans (le_max_left _ _) h)
  have h2 : (m.2 : ℝ) = 0 := abs_nonpos_iff.mp (le_trans (le_max_right _ _) h)
  exact hm (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))

private lemma euclidNorm2D_pos_of_ne_zero {m : ℤ × ℤ} (hm : m ≠ 0) : 0 < euclidNorm2D m :=
  lt_of_lt_of_le (max_abs_pos_of_ne_zero hm) (max_abs_le_euclidNorm2D m)

private lemma shifted_lattice_1D_lower_bound {M : ℕ} (hM : 0 < M)
    {ξ : ℤ} (hξ : ξ ∈ freqGrid1D M) {j : ℤ} (hj : j ≠ 0) :
    (M : ℝ) * |(j : ℝ)| ≤ |((ξ + (2 * M : ℤ) * j : ℤ) : ℝ)| := by
  have hξ_mem : -(M : ℤ) ≤ ξ ∧ ξ < (M : ℤ) := (mem_freqGrid1D_iff M ξ).mp hξ
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hξ_ge : -(M : ℝ) ≤ (ξ : ℝ) := by exact_mod_cast hξ_mem.1
  have hξ_le : (ξ : ℝ) ≤ (M : ℝ) - 1 := by
    have : ξ ≤ (M : ℤ) - 1 := by omega
    exact_mod_cast this
  push_cast
  rcases lt_or_gt_of_ne hj with hj_neg | hj_pos
  · have hj1 : (j : ℝ) ≤ -1 := by
      have : j ≤ -1 := by omega
      exact_mod_cast this
    have hshift_neg : (ξ : ℝ) + 2 * (M : ℝ) * (j : ℝ) ≤ 0 := by nlinarith
    rw [abs_of_neg (by exact_mod_cast hj_neg), abs_of_nonpos hshift_neg]
    nlinarith
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by
      have : (1 : ℤ) ≤ j := by omega
      exact_mod_cast this
    have hshift_pos : 0 ≤ (ξ : ℝ) + 2 * (M : ℝ) * (j : ℝ) := by nlinarith
    rw [abs_of_pos (by exact_mod_cast hj_pos), abs_of_nonneg hshift_pos]
    nlinarith

private lemma shifted_lattice_2D_lower_bound {M : ℕ} (hM : 0 < M)
    {ξ : ℤ × ℤ} (hξ : ξ ∈ freqGrid2D M) {j : ℤ × ℤ} (hj : j ≠ 0) :
    (M : ℝ) * max |(j.1 : ℝ)| |(j.2 : ℝ)| ≤
      euclidNorm2D (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2) := by
  rcases Finset.mem_product.mp hξ with ⟨hξ1, hξ2⟩
  rcases le_total |(j.2 : ℝ)| |(j.1 : ℝ)| with hle | hle
  · rw [max_eq_left hle]
    have hj1 : j.1 ≠ 0 := by
      intro h0
      have h2 : |(j.2 : ℝ)| ≤ 0 := by simpa [h0] using hle
      have hj2 : j.2 = 0 := by exact_mod_cast abs_nonpos_iff.mp h2
      exact hj (Prod.ext h0 hj2)
    exact le_trans (shifted_lattice_1D_lower_bound hM hξ1 hj1)
      (abs_le_euclidNorm2D_fst (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2))
  · rw [max_eq_right hle]
    have hj2 : j.2 ≠ 0 := by
      intro h0
      have h1 : |(j.1 : ℝ)| ≤ 0 := by simpa [h0] using hle
      have hj1 : j.1 = 0 := by exact_mod_cast abs_nonpos_iff.mp h1
      exact hj (Prod.ext hj1 h0)
    exact le_trans (shifted_lattice_1D_lower_bound hM hξ2 hj2)
      (abs_le_euclidNorm2D_snd (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2))

private lemma summable_and_tsum_inv_rpow_int_ne_zero {s : ℝ} (hs : 1 < s) :
    Summable (fun j : ℤ => if j = 0 then (0 : ℝ) else |(j : ℝ)| ^ (-s)) ∧
    (∑' j : ℤ, if j = 0 then (0 : ℝ) else |(j : ℝ)| ^ (-s)) = 2 * realZeta s := by
  have hs_nat : HasSum (fun n : ℕ => ((n + 1 : ℝ)) ^ (-s)) (realZeta s) :=
    (summable_realZeta hs).hasSum
  let fpos : ℤ → ℝ := fun j => if 0 < j then |(j : ℝ)| ^ (-s) else 0
  let fneg : ℤ → ℝ := fun j => if j < 0 then |(j : ℝ)| ^ (-s) else 0
  have hpos_has : HasSum fpos (realZeta s) := by
    have hinj : Function.Injective (fun n : ℕ => (n : ℤ) + 1) := by
      intro a b hab
      dsimp only at hab
      omega
    refine (hinj.hasSum_iff (f := fpos) (fun j hj => ?_)).mp ?_
    · have hnot : ¬ (0 < j) := by
        intro hgt
        exact hj ⟨j.natAbs - 1, by dsimp only; omega⟩
      simp [fpos, hnot]
    · refine hs_nat.congr_fun fun n => ?_
      dsimp only [Function.comp_apply, fpos]
      have hgt : (0 : ℤ) < (n : ℤ) + 1 := by omega
      rw [if_pos hgt]
      push_cast
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  have hneg_has : HasSum fneg (realZeta s) := by
    have hinj : Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) := by
      intro a b hab
      dsimp only at hab
      omega
    refine (hinj.hasSum_iff (f := fneg) (fun j hj => ?_)).mp ?_
    · have hnot : ¬ (j < 0) := by
        intro hlt
        exact hj ⟨j.natAbs - 1, by dsimp only; omega⟩
      simp [fneg, hnot]
    · refine hs_nat.congr_fun fun n => ?_
      dsimp only [Function.comp_apply, fneg]
      have hlt : -((n : ℤ) + 1) < 0 := by omega
      rw [if_pos hlt]
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  have hsum : HasSum (fun j : ℤ => if j = 0 then (0 : ℝ) else |(j : ℝ)| ^ (-s))
      (2 * realZeta s) := by
    have hadd := hpos_has.add hneg_has
    have h2 : realZeta s + realZeta s = 2 * realZeta s := by ring
    rw [h2] at hadd
    refine hadd.congr_fun fun j => ?_
    dsimp only [fpos, fneg]
    rcases lt_trichotomy j 0 with hlt | rfl | hgt
    · have hne : j ≠ 0 := hlt.ne
      have hnot : ¬ (0 < j) := by omega
      simp [hlt, hne, hnot]
    · simp
    · have hne : j ≠ 0 := hgt.ne'
      have hnot : ¬ (j < 0) := by omega
      simp [hgt, hne, hnot]
  exact ⟨hsum.summable, hsum.tsum_eq⟩

private noncomputable def shell2D (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ) ×ˢ Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)) \
    (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ))

private lemma mem_shell2D_iff (n : ℕ) (j : ℤ × ℤ) :
    j ∈ shell2D n ↔ max j.1.natAbs j.2.natAbs = n + 1 := by
  unfold shell2D
  simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_Icc]
  omega

private lemma card_shell2D (n : ℕ) : (shell2D n).card = 8 * (n + 1) := by
  unfold shell2D
  have hsub :
      Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ) ⊆
        Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ) ×ˢ Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ) := by
    intro j hj
    simp only [Finset.mem_product, Finset.mem_Icc] at hj ⊢
    omega
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_product, Finset.card_product]
  have hcard : ∀ k : ℕ, (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2 * k + 1 := by
    intro k
    rw [Int.card_Icc]
    omega
  have hcard_succ : (Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).card = 2 * n + 3 := by
    rw [Int.card_Icc]
    omega
  rw [hcard_succ, hcard n]
  refine Nat.sub_eq_of_eq_add ?_
  ring

private noncomputable def sigmaShellEquivInt2DNeZero :
    (Σ n : ℕ, {j : ℤ × ℤ // j ∈ shell2D n}) ≃ {j : ℤ × ℤ // j ≠ 0} where
  toFun x := ⟨x.2.1, by
    have hmax := (mem_shell2D_iff x.1 x.2.1).mp x.2.2
    intro h0
    rw [h0] at hmax
    simp at hmax⟩
  invFun j := ⟨max j.1.1.natAbs j.1.2.natAbs - 1, ⟨j.1, by
    rw [mem_shell2D_iff]
    have hpos : 1 ≤ max j.1.1.natAbs j.1.2.natAbs := by
      by_contra h
      have h1 : j.1.1 = 0 := by omega
      have h2 : j.1.2 = 0 := by omega
      exact j.2 (Prod.ext h1 h2)
    omega⟩⟩
  left_inv x := by
    rcases x with ⟨n, ⟨j, hj⟩⟩
    dsimp only
    have hmax : max j.1.natAbs j.2.natAbs = n + 1 := (mem_shell2D_iff n j).mp hj
    have hidx : max j.1.natAbs j.2.natAbs - 1 = n := by omega
    have hheq : ∀ {a b : ℕ} (hab : a = b) (ha : j ∈ shell2D a) (hb : j ∈ shell2D b),
        (⟨j, ha⟩ : {y : ℤ × ℤ // y ∈ shell2D a}) ≍ (⟨j, hb⟩ : {y : ℤ × ℤ // y ∈ shell2D b}) := by
      rintro a _ rfl _ _
      rfl
    exact Sigma.ext hidx (hheq hidx _ hj)
  right_inv j := by
    ext <;> rfl

private lemma summable_and_tsum_inv_rpow_max_2D_ne_zero {s : ℝ} (hs : 2 < s) :
    Summable (fun j : ℤ × ℤ => if j = 0 then (0 : ℝ) else (max |(j.1 : ℝ)| |(j.2 : ℝ)|) ^ (-s)) ∧
    (∑' j : ℤ × ℤ, if j = 0 then (0 : ℝ) else (max |(j.1 : ℝ)| |(j.2 : ℝ)|) ^ (-s)) =
      8 * realZeta (s - 1) := by
  have hcomp : ∀ n : ℕ, ∀ y : {j : ℤ × ℤ // j ∈ shell2D n},
      (max |((sigmaShellEquivInt2DNeZero ⟨n, y⟩).1.1 : ℝ)|
           |((sigmaShellEquivInt2DNeZero ⟨n, y⟩).1.2 : ℝ)|) ^ (-s) =
        ((n + 1 : ℝ)) ^ (-s) := by
    intro n ⟨j, hj⟩
    simp only [sigmaShellEquivInt2DNeZero, Equiv.coe_fn_mk]
    have hmax : max j.1.natAbs j.2.natAbs = n + 1 := (mem_shell2D_iff n j).mp hj
    congr 1
    rw [abs_int_eq_natAbs_cast, abs_int_eq_natAbs_cast, ← Nat.cast_max, hmax]
    push_cast
    rfl
  have hfiber_sum : ∀ n : ℕ,
      (∑' y : {j : ℤ × ℤ // j ∈ shell2D n},
        (max |((sigmaShellEquivInt2DNeZero ⟨n, y⟩).1.1 : ℝ)|
             |((sigmaShellEquivInt2DNeZero ⟨n, y⟩).1.2 : ℝ)|) ^ (-s)) =
        8 * ((n + 1 : ℝ)) ^ (-(s - 1)) := by
    intro n
    simp_rw [hcomp n]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_shell2D n,
      nsmul_eq_mul]
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hrpow : ((n + 1 : ℝ)) * ((n + 1 : ℝ)) ^ (-s) = ((n + 1 : ℝ)) ^ (-(s - 1)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n + 1 : ℝ)]
      rw [← Real.rpow_add hpos]
      congr 1
      ring
    push_cast
    calc
      8 * ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-s)
          = 8 * (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-s)) := by ring
      _ = 8 * ((n : ℝ) + 1) ^ (-(s - 1)) := by rw [hrpow]
  have hs_outer : Summable (fun n : ℕ => 8 * ((n + 1 : ℝ)) ^ (-(s - 1))) :=
    (summable_realZeta (by linarith : 1 < s - 1)).mul_left 8
  have hs_sigma : Summable (fun x : Σ n : ℕ, {j : ℤ × ℤ // j ∈ shell2D n} =>
      (max |((sigmaShellEquivInt2DNeZero x).1.1 : ℝ)|
           |((sigmaShellEquivInt2DNeZero x).1.2 : ℝ)|) ^ (-s)) := by
    refine (summable_sigma_of_nonneg (fun x => ?_)).mpr ⟨fun n => (hasSum_fintype _).summable, ?_⟩
    · rcases x with ⟨n, y⟩
      rw [hcomp]
      exact Real.rpow_nonneg (by positivity) _
    · simp_rw [hfiber_sum]
      exact hs_outer
  obtain ⟨h1, h2⟩ := summable_and_tsum_zero_ite sigmaShellEquivInt2DNeZero
    (f := fun j : ℤ × ℤ => (max |(j.1 : ℝ)| |(j.2 : ℝ)|) ^ (-s)) hs_sigma
  refine ⟨h1, h2.trans ?_⟩
  rw [hs_sigma.tsum_sigma' (fun n => (hasSum_fintype _).summable)]
  simp_rw [hfiber_sum]
  rw [tsum_mul_left]
  rfl

/-! ### Section 4: Uniform weight bounds, Sobolev -> l¹ embedding, and residue-class disjointness -/

private lemma uniform_weight_bound_1D {M : ℕ} (hM : 0 < M) {k : ℝ} (hk : 1 / 2 < k)
    {ξ : ℤ} (hξ : ξ ∈ freqGrid1D M) :
    Summable (fun j : ℤ => if j = 0 then (0 : ℝ) else |((ξ + (2 * M : ℤ) * j : ℤ) : ℝ)| ^ (-2 * k)) ∧
    (∑' j : ℤ, if j = 0 then (0 : ℝ) else |((ξ + (2 * M : ℤ) * j : ℤ) : ℝ)| ^ (-2 * k)) ≤
      aliasConst1D k * ((2 * M : ℝ)) ^ (-2 * k) := by
  have h2k : 1 < 2 * k := by linarith
  obtain ⟨hs_int0, hval_int0⟩ := summable_and_tsum_inv_rpow_int_ne_zero h2k
  have hneg_exp : -(2 * k) = -2 * k := by ring
  have hs_int : Summable (fun j : ℤ => if j = 0 then (0 : ℝ) else |(j : ℝ)| ^ (-2 * k)) := by
    simpa only [hneg_exp] using hs_int0
  have hval_int : (∑' j : ℤ, if j = 0 then (0 : ℝ) else |(j : ℝ)| ^ (-2 * k)) = 2 * realZeta (2 * k) := by
    simpa only [hneg_exp] using hval_int0
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hle : ∀ j : ℤ,
      (if j = 0 then (0 : ℝ) else |((ξ + (2 * M : ℤ) * j : ℤ) : ℝ)| ^ (-2 * k)) ≤
        (M : ℝ) ^ (-2 * k) * (if j = 0 then (0 : ℝ) else |(j : ℝ)| ^ (-2 * k)) := by
    intro j
    by_cases hj : j = 0
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      have hj_pos : (0 : ℝ) < |(j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hj)
      have hlow : (M : ℝ) * |(j : ℝ)| ≤ |((ξ + (2 * M : ℤ) * j : ℤ) : ℝ)| :=
        shifted_lattice_1D_lower_bound hM hξ hj
      calc
        |((ξ + (2 * M : ℤ) * j : ℤ) : ℝ)| ^ (-2 * k)
            ≤ ((M : ℝ) * |(j : ℝ)|) ^ (-2 * k) :=
              Real.rpow_le_rpow_of_nonpos (mul_pos hM_pos hj_pos) hlow (by linarith)
        _ = (M : ℝ) ^ (-2 * k) * |(j : ℝ)| ^ (-2 * k) :=
              Real.mul_rpow hM_pos.le hj_pos.le
  have hs : Summable (fun j : ℤ =>
      if j = 0 then (0 : ℝ) else |((ξ + (2 * M : ℤ) * j : ℤ) : ℝ)| ^ (-2 * k)) := by
    refine Summable.of_nonneg_of_le (fun j => ?_) hle (hs_int.mul_left _)
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨hs, ?_⟩
  calc
    (∑' j : ℤ, if j = 0 then (0 : ℝ) else |((ξ + (2 * M : ℤ) * j : ℤ) : ℝ)| ^ (-2 * k))
        ≤ ∑' j : ℤ, (M : ℝ) ^ (-2 * k) * (if j = 0 then (0 : ℝ) else |(j : ℝ)| ^ (-2 * k)) :=
          hs.tsum_le_tsum hle (hs_int.mul_left _)
    _ = (M : ℝ) ^ (-2 * k) * (2 * realZeta (2 * k)) := by rw [tsum_mul_left, hval_int]
    _ = aliasConst1D k * ((2 * M : ℝ)) ^ (-2 * k) := by
          unfold aliasConst1D
          rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) hM_pos.le]
          have h2pow : (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (-2 * k) = 1 := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
            simp
          calc
            (M : ℝ) ^ (-2 * k) * (2 * realZeta (2 * k))
                = 2 * ((2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (-2 * k)) * realZeta (2 * k) * (M : ℝ) ^ (-2 * k) := by
                  rw [h2pow]; ring
            _ = 2 * (2 : ℝ) ^ (2 * k) * realZeta (2 * k) * ((2 : ℝ) ^ (-2 * k) * (M : ℝ) ^ (-2 * k)) := by
                  ring

private lemma uniform_weight_bound_2D {M : ℕ} (hM : 0 < M) {k : ℝ} (hk : 1 < k)
    {ξ : ℤ × ℤ} (hξ : ξ ∈ freqGrid2D M) :
    Summable (fun j : ℤ × ℤ =>
      if j = 0 then (0 : ℝ) else (euclidNorm2D (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)) ^ (-2 * k)) ∧
    (∑' j : ℤ × ℤ,
      if j = 0 then (0 : ℝ) else (euclidNorm2D (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)) ^ (-2 * k)) ≤
      aliasConst2D k * ((2 * M : ℝ)) ^ (-2 * k) := by
  have h2k : 2 < 2 * k := by linarith
  obtain ⟨hs_2d0, hval_2d0⟩ := summable_and_tsum_inv_rpow_max_2D_ne_zero h2k
  have hneg_exp : -(2 * k) = -2 * k := by ring
  have hs_2d : Summable (fun j : ℤ × ℤ =>
      if j = 0 then (0 : ℝ) else (max |(j.1 : ℝ)| |(j.2 : ℝ)|) ^ (-2 * k)) := by
    simpa only [hneg_exp] using hs_2d0
  have hval_2d : (∑' j : ℤ × ℤ,
      if j = 0 then (0 : ℝ) else (max |(j.1 : ℝ)| |(j.2 : ℝ)|) ^ (-2 * k)) =
      8 * realZeta (2 * k - 1) := by
    simpa only [hneg_exp] using hval_2d0
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hle : ∀ j : ℤ × ℤ,
      (if j = 0 then (0 : ℝ) else (euclidNorm2D (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)) ^ (-2 * k)) ≤
        (M : ℝ) ^ (-2 * k) * (if j = 0 then (0 : ℝ) else (max |(j.1 : ℝ)| |(j.2 : ℝ)|) ^ (-2 * k)) := by
    intro j
    by_cases hj : j = 0
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      have hj_pos : (0 : ℝ) < max |(j.1 : ℝ)| |(j.2 : ℝ)| := max_abs_pos_of_ne_zero hj
      have hlow := shifted_lattice_2D_lower_bound hM hξ hj
      calc
        (euclidNorm2D (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)) ^ (-2 * k)
            ≤ ((M : ℝ) * max |(j.1 : ℝ)| |(j.2 : ℝ)|) ^ (-2 * k) :=
              Real.rpow_le_rpow_of_nonpos (mul_pos hM_pos hj_pos) hlow (by linarith)
        _ = (M : ℝ) ^ (-2 * k) * (max |(j.1 : ℝ)| |(j.2 : ℝ)|) ^ (-2 * k) :=
              Real.mul_rpow hM_pos.le hj_pos.le
  have hs : Summable (fun j : ℤ × ℤ =>
      if j = 0 then (0 : ℝ) else (euclidNorm2D (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)) ^ (-2 * k)) := by
    refine Summable.of_nonneg_of_le (fun j => ?_) hle (hs_2d.mul_left _)
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (euclidNorm2D_nonneg _) _
  refine ⟨hs, ?_⟩
  calc
    (∑' j : ℤ × ℤ,
        if j = 0 then (0 : ℝ) else (euclidNorm2D (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)) ^ (-2 * k))
        ≤ ∑' j : ℤ × ℤ, (M : ℝ) ^ (-2 * k) *
            (if j = 0 then (0 : ℝ) else (max |(j.1 : ℝ)| |(j.2 : ℝ)|) ^ (-2 * k)) :=
          hs.tsum_le_tsum hle (hs_2d.mul_left _)
    _ = (M : ℝ) ^ (-2 * k) * (8 * realZeta (2 * k - 1)) := by rw [tsum_mul_left, hval_2d]
    _ = aliasConst2D k * ((2 * M : ℝ)) ^ (-2 * k) := by
          unfold aliasConst2D
          rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) hM_pos.le]
          have h2pow : (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (-2 * k) = 1 := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
            simp
          calc
            (M : ℝ) ^ (-2 * k) * (8 * realZeta (2 * k - 1))
                = 8 * ((2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (-2 * k)) * realZeta (2 * k - 1) * (M : ℝ) ^ (-2 * k) := by
                  rw [h2pow]; ring
            _ = 8 * (2 : ℝ) ^ (2 * k) * realZeta (2 * k - 1) * ((2 : ℝ) ^ (-2 * k) * (M : ℝ) ^ (-2 * k)) := by
                  ring

private lemma summable_norm_of_sobolev1D {k : ℝ} (hk : 1 / 2 < k) {c : ℤ → ℂ}
    (hc : Summable (fun m : ℤ => (|(m : ℝ)|) ^ (2 * k) * ‖c m‖ ^ 2)) :
    Summable (fun m : ℤ => ‖c m‖) := by
  let a : ℤ → ℝ := fun m => if m = 0 then 0 else (|(m : ℝ)|) ^ (-k)
  let b : ℤ → ℝ := fun m => if m = 0 then 0 else (|(m : ℝ)|) ^ k * ‖c m‖
  have ha0 : ∀ m, 0 ≤ a m := fun m => by dsimp [a]; split_ifs <;> positivity
  have hb0 : ∀ m, 0 ≤ b m := fun m => by dsimp [b]; split_ifs <;> positivity
  have ha2 : Summable (fun m => a m ^ 2) := by
    have h1 := (summable_and_tsum_inv_rpow_int_ne_zero (by linarith : 1 < 2 * k)).1
    refine h1.congr fun m => ?_
    dsimp [a]
    split_ifs with hm
    · simp
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring
  have hb2 : Summable (fun m => b m ^ 2) := by
    refine Summable.of_nonneg_of_le (fun m => sq_nonneg (b m)) (fun m => ?_) hc
    dsimp [b]
    split_ifs with hm
    · simp; positivity
    · rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      have hexp : k * ((2 : ℕ) : ℝ) = 2 * k := by push_cast; ring
      rw [hexp]
  have hmul : Summable (fun m => a m * b m) := tsum_mul_summable ha0 hb0 ha2 hb2
  have hzero : Summable (fun m : ℤ => if m = 0 then ‖c 0‖ else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun m hm => by simp at hm; simp [hm])
  refine (hmul.add hzero).congr fun m => ?_
  dsimp [a, b]
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte, add_zero]
    have hpos : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
    rw [← mul_assoc, ← Real.rpow_add hpos]
    simp

private lemma summable_norm_of_sobolev2D {k : ℝ} (hk : 1 < k) {c : ℤ × ℤ → ℂ}
    (hc : Summable (fun m : ℤ × ℤ => (euclidNorm2D m) ^ (2 * k) * ‖c m‖ ^ 2)) :
    Summable (fun m : ℤ × ℤ => ‖c m‖) := by
  let a : ℤ × ℤ → ℝ := fun m => if m = 0 then 0 else (euclidNorm2D m) ^ (-k)
  let b : ℤ × ℤ → ℝ := fun m => if m = 0 then 0 else (euclidNorm2D m) ^ k * ‖c m‖
  have ha0 : ∀ m, 0 ≤ a m := fun m => by
    dsimp [a]; split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (euclidNorm2D_nonneg _) _
  have hb0 : ∀ m, 0 ≤ b m := fun m => by
    dsimp [b]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg (euclidNorm2D_nonneg _) _) (norm_nonneg _)
  have ha2 : Summable (fun m => a m ^ 2) := by
    have h1 := (summable_and_tsum_inv_rpow_max_2D_ne_zero (by linarith : 2 < 2 * k)).1
    refine Summable.of_nonneg_of_le (fun m => sq_nonneg (a m)) (fun m => ?_) h1
    dsimp [a]
    split_ifs with hm
    · simp
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (euclidNorm2D_nonneg _)]
      have hexp : (-k) * ((2 : ℕ) : ℝ) = -(2 * k) := by push_cast; ring
      rw [hexp]
      exact Real.rpow_le_rpow_of_nonpos (max_abs_pos_of_ne_zero hm)
        (max_abs_le_euclidNorm2D m) (by linarith)
  have hb2 : Summable (fun m => b m ^ 2) := by
    refine Summable.of_nonneg_of_le (fun m => sq_nonneg (b m)) (fun m => ?_) hc
    dsimp [b]
    split_ifs with hm
    · simp; exact mul_nonneg (Real.rpow_nonneg (euclidNorm2D_nonneg _) _) (sq_nonneg _)
    · rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (euclidNorm2D_nonneg _)]
      have hexp : k * ((2 : ℕ) : ℝ) = 2 * k := by push_cast; ring
      rw [hexp]
  have hmul : Summable (fun m => a m * b m) := tsum_mul_summable ha0 hb0 ha2 hb2
  have hzero : Summable (fun m : ℤ × ℤ => if m = 0 then ‖c 0‖ else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun m hm => by simp at hm; simp [hm])
  refine (hmul.add hzero).congr fun m => ?_
  dsimp [a, b]
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte, add_zero]
    have hpos : (0 : ℝ) < euclidNorm2D m := euclidNorm2D_pos_of_ne_zero hm
    rw [← mul_assoc, ← Real.rpow_add hpos]
    simp

private noncomputable def equivComplFreqGrid1D (M : ℕ) (hM : 0 < M) :
    {ξ : ℤ // ξ ∈ freqGrid1D M} × {j : ℤ // j ≠ 0} ≃ {m : ℤ // m ∉ freqGrid1D M} where
  toFun p := ⟨p.1.1 + (2 * M : ℤ) * p.2.1, by
    have hξ : -(M : ℤ) ≤ p.1.1 ∧ p.1.1 < (M : ℤ) := (mem_freqGrid1D_iff M p.1.1).mp p.1.2
    have hj : p.2.1 ≠ 0 := p.2.2
    have hM' : (1 : ℤ) ≤ (M : ℤ) := by omega
    rw [mem_freqGrid1D_iff]
    rcases lt_or_gt_of_ne hj with hneg | hpos
    · have : p.2.1 ≤ -1 := by omega
      intro hmem; nlinarith
    · have : 1 ≤ p.2.1 := by omega
      intro hmem; nlinarith⟩
  invFun m :=
    ⟨⟨(m.1 + (M : ℤ)) % (2 * (M : ℤ)) - (M : ℤ), by
      have h2M : (0 : ℤ) < 2 * (M : ℤ) := by omega
      have h1 := Int.emod_nonneg (m.1 + (M : ℤ)) h2M.ne'
      have h2 := Int.emod_lt_of_pos (m.1 + (M : ℤ)) h2M
      rw [mem_freqGrid1D_iff]
      omega⟩,
     ⟨(m.1 + (M : ℤ)) / (2 * (M : ℤ)), by
      intro hq
      have hdiv := Int.emod_add_mul_ediv (m.1 + (M : ℤ)) (2 * (M : ℤ))
      rw [hq, mul_zero, add_zero] at hdiv
      have h2M : (0 : ℤ) < 2 * (M : ℤ) := by omega
      have h1 := Int.emod_nonneg (m.1 + (M : ℤ)) h2M.ne'
      have h2 := Int.emod_lt_of_pos (m.1 + (M : ℤ)) h2M
      have hmem : m.1 ∈ freqGrid1D M := by
        rw [mem_freqGrid1D_iff]
        omega
      exact m.2 hmem⟩⟩
  left_inv p := by
    rcases p with ⟨⟨ξ, hξ⟩, ⟨j, hj⟩⟩
    have hξ' : -(M : ℤ) ≤ ξ ∧ ξ < (M : ℤ) := (mem_freqGrid1D_iff M ξ).mp hξ
    have h2M : (0 : ℤ) < 2 * (M : ℤ) := by omega
    have hadd : ξ + (2 * (M : ℤ)) * j + (M : ℤ) = (ξ + (M : ℤ)) + (2 * (M : ℤ)) * j := by ring
    have hmod : (ξ + (2 * (M : ℤ)) * j + (M : ℤ)) % (2 * (M : ℤ)) = ξ + (M : ℤ) := by
      rw [hadd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    have hdiv : (ξ + (2 * (M : ℤ)) * j + (M : ℤ)) / (2 * (M : ℤ)) = j := by
      rw [hadd, Int.add_mul_ediv_left _ _ h2M.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
        zero_add]
    ext
    · simp only [hmod]; omega
    · simp only [hdiv]
  right_inv m := by
    ext
    have hdiv := Int.emod_add_mul_ediv (m.1 + (M : ℤ)) (2 * (M : ℤ))
    linarith

private lemma tsum_ite_eq_tsum_subtype {α : Type*} (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    (∑' x : α, if p x then f x else 0) = ∑' x : {x : α // p x}, f x.1 := by
  have heq : (fun x : α => if p x then f x else 0) = Set.indicator {x : α | p x} f := by
    ext x
    by_cases hx : p x <;> simp [Set.indicator, hx]
  rw [heq, ← tsum_subtype ({x : α | p x}) f]
  rfl

private lemma sum_tsum_residue_1D {M : ℕ} (hM : 0 < M) {g : ℤ → ℝ}
    (hg : Summable g) :
    (∑ ξ ∈ freqGrid1D M, ∑' j : ℤ, if j = 0 then (0 : ℝ) else g (ξ + (2 * M : ℤ) * j)) =
      ∑' m : ℤ, if m ∈ freqGrid1D M then (0 : ℝ) else g m := by
  have hinner : ∀ ξ ∈ freqGrid1D M,
      (∑' j : ℤ, if j = 0 then (0 : ℝ) else g (ξ + (2 * M : ℤ) * j)) =
        ∑' j : {j : ℤ // j ≠ 0}, g (ξ + (2 * M : ℤ) * j.1) := by
    intro ξ _
    rw [← tsum_ite_eq_tsum_subtype (fun j : ℤ => j ≠ 0) (fun j => g (ξ + (2 * M : ℤ) * j))]
    congr 1; ext j; by_cases hj : j = 0 <;> simp [hj]
  rw [Finset.sum_congr rfl hinner]
  have hrhs : (∑' m : ℤ, if m ∈ freqGrid1D M then (0 : ℝ) else g m) =
      ∑' m : {m : ℤ // m ∉ freqGrid1D M}, g m.1 := by
    rw [← tsum_ite_eq_tsum_subtype (fun m : ℤ => m ∉ freqGrid1D M) g]
    congr 1; ext m; by_cases hm : m ∈ freqGrid1D M <;> simp [hm]
  rw [hrhs, ← (equivComplFreqGrid1D M hM).tsum_eq]
  have hs_sub : Summable (fun m : {m : ℤ // m ∉ freqGrid1D M} => g m.1) :=
    hg.comp_injective Subtype.val_injective
  have hs_prod : Summable (fun p : {ξ : ℤ // ξ ∈ freqGrid1D M} × {j : ℤ // j ≠ 0} =>
      g (p.1.1 + (2 * M : ℤ) * p.2.1)) :=
    (equivComplFreqGrid1D M hM).summable_iff.mpr hs_sub
  simp only [equivComplFreqGrid1D, Equiv.coe_fn_mk]
  rw [hs_prod.tsum_prod' (fun b => hs_prod.comp_injective (fun x y hxy => (Prod.mk.inj hxy).2)),
    tsum_fintype, ← Finset.sum_coe_sort (freqGrid1D M)]

private noncomputable def equivComplFreqGrid2D (M : ℕ) (hM : 0 < M) :
    {ξ : ℤ × ℤ // ξ ∈ freqGrid2D M} × {j : ℤ × ℤ // j ≠ 0} ≃
      {m : ℤ × ℤ // m ∉ freqGrid2D M} where
  toFun p := ⟨(p.1.1.1 + (2 * M : ℤ) * p.2.1.1, p.1.1.2 + (2 * M : ℤ) * p.2.1.2), by
    have hξ := (mem_freqGrid2D_iff M p.1.1).mp p.1.2
    have hj : p.2.1 ≠ 0 := p.2.2
    have hM' : (1 : ℤ) ≤ (M : ℤ) := by omega
    rw [mem_freqGrid2D_iff]
    by_cases hj1 : p.2.1.1 = 0
    · have hj2 : p.2.1.2 ≠ 0 := fun h0 => hj (Prod.ext hj1 h0)
      rcases lt_or_gt_of_ne hj2 with hneg | hpos
      · have : p.2.1.2 ≤ -1 := by omega
        intro hmem; nlinarith
      · have : 1 ≤ p.2.1.2 := by omega
        intro hmem; nlinarith
    · rcases lt_or_gt_of_ne hj1 with hneg | hpos
      · have : p.2.1.1 ≤ -1 := by omega
        intro hmem; nlinarith
      · have : 1 ≤ p.2.1.1 := by omega
        intro hmem; nlinarith⟩
  invFun m :=
    ⟨⟨((m.1.1 + (M : ℤ)) % (2 * (M : ℤ)) - (M : ℤ),
       (m.1.2 + (M : ℤ)) % (2 * (M : ℤ)) - (M : ℤ)), by
      have h2M : (0 : ℤ) < 2 * (M : ℤ) := by omega
      have h1a := Int.emod_nonneg (m.1.1 + (M : ℤ)) h2M.ne'
      have h1b := Int.emod_lt_of_pos (m.1.1 + (M : ℤ)) h2M
      have h2a := Int.emod_nonneg (m.1.2 + (M : ℤ)) h2M.ne'
      have h2b := Int.emod_lt_of_pos (m.1.2 + (M : ℤ)) h2M
      rw [mem_freqGrid2D_iff]
      omega⟩,
     ⟨((m.1.1 + (M : ℤ)) / (2 * (M : ℤ)), (m.1.2 + (M : ℤ)) / (2 * (M : ℤ))), by
      intro hq
      have hq1 : (m.1.1 + (M : ℤ)) / (2 * (M : ℤ)) = 0 := congrArg Prod.fst hq
      have hq2 : (m.1.2 + (M : ℤ)) / (2 * (M : ℤ)) = 0 := congrArg Prod.snd hq
      have hdiv1 := Int.emod_add_mul_ediv (m.1.1 + (M : ℤ)) (2 * (M : ℤ))
      have hdiv2 := Int.emod_add_mul_ediv (m.1.2 + (M : ℤ)) (2 * (M : ℤ))
      rw [hq1, mul_zero, add_zero] at hdiv1
      rw [hq2, mul_zero, add_zero] at hdiv2
      have h2M : (0 : ℤ) < 2 * (M : ℤ) := by omega
      have h1a := Int.emod_nonneg (m.1.1 + (M : ℤ)) h2M.ne'
      have h1b := Int.emod_lt_of_pos (m.1.1 + (M : ℤ)) h2M
      have h2a := Int.emod_nonneg (m.1.2 + (M : ℤ)) h2M.ne'
      have h2b := Int.emod_lt_of_pos (m.1.2 + (M : ℤ)) h2M
      have hmem : m.1 ∈ freqGrid2D M := by
        rw [mem_freqGrid2D_iff]
        omega
      exact m.2 hmem⟩⟩
  left_inv p := by
    rcases p with ⟨⟨⟨ξ1, ξ2⟩, hξ⟩, ⟨⟨j1, j2⟩, hj⟩⟩
    have hξ' := (mem_freqGrid2D_iff M (ξ1, ξ2)).mp hξ
    have h2M : (0 : ℤ) < 2 * (M : ℤ) := by omega
    have hmod1 : (ξ1 + (2 * (M : ℤ)) * j1 + (M : ℤ)) % (2 * (M : ℤ)) = ξ1 + (M : ℤ) := by
      have hadd : ξ1 + (2 * (M : ℤ)) * j1 + (M : ℤ) = (ξ1 + (M : ℤ)) + (2 * (M : ℤ)) * j1 := by ring
      rw [hadd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    have hmod2 : (ξ2 + (2 * (M : ℤ)) * j2 + (M : ℤ)) % (2 * (M : ℤ)) = ξ2 + (M : ℤ) := by
      have hadd : ξ2 + (2 * (M : ℤ)) * j2 + (M : ℤ) = (ξ2 + (M : ℤ)) + (2 * (M : ℤ)) * j2 := by ring
      rw [hadd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    have hdiv1 : (ξ1 + (2 * (M : ℤ)) * j1 + (M : ℤ)) / (2 * (M : ℤ)) = j1 := by
      have hadd : ξ1 + (2 * (M : ℤ)) * j1 + (M : ℤ) = (ξ1 + (M : ℤ)) + (2 * (M : ℤ)) * j1 := by ring
      rw [hadd, Int.add_mul_ediv_left _ _ h2M.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    have hdiv2 : (ξ2 + (2 * (M : ℤ)) * j2 + (M : ℤ)) / (2 * (M : ℤ)) = j2 := by
      have hadd : ξ2 + (2 * (M : ℤ)) * j2 + (M : ℤ) = (ξ2 + (M : ℤ)) + (2 * (M : ℤ)) * j2 := by ring
      rw [hadd, Int.add_mul_ediv_left _ _ h2M.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Subtype.ext (Prod.ext ?_ ?_))
    · simp only [hmod1]; omega
    · simp only [hmod2]; omega
    · simp only [hdiv1]
    · simp only [hdiv2]
  right_inv m := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · have hdiv1 := Int.emod_add_mul_ediv (m.1.1 + (M : ℤ)) (2 * (M : ℤ))
      linarith
    · have hdiv2 := Int.emod_add_mul_ediv (m.1.2 + (M : ℤ)) (2 * (M : ℤ))
      linarith

private lemma sum_tsum_residue_2D {M : ℕ} (hM : 0 < M) {g : ℤ × ℤ → ℝ}
    (hg : Summable g) :
    (∑ ξ ∈ freqGrid2D M,
      ∑' j : ℤ × ℤ, if j = 0 then (0 : ℝ) else g (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)) =
      ∑' m : ℤ × ℤ, if m ∈ freqGrid2D M then (0 : ℝ) else g m := by
  have hinner : ∀ ξ ∈ freqGrid2D M,
      (∑' j : ℤ × ℤ, if j = 0 then (0 : ℝ) else g (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)) =
        ∑' j : {j : ℤ × ℤ // j ≠ 0}, g (ξ.1 + (2 * M : ℤ) * j.1.1, ξ.2 + (2 * M : ℤ) * j.1.2) := by
    intro ξ _
    rw [← tsum_ite_eq_tsum_subtype (fun j : ℤ × ℤ => j ≠ 0)
      (fun j => g (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2))]
    congr 1; ext j; by_cases hj : j = 0 <;> simp [hj]
  rw [Finset.sum_congr rfl hinner]
  have hrhs : (∑' m : ℤ × ℤ, if m ∈ freqGrid2D M then (0 : ℝ) else g m) =
      ∑' m : {m : ℤ × ℤ // m ∉ freqGrid2D M}, g m.1 := by
    rw [← tsum_ite_eq_tsum_subtype (fun m : ℤ × ℤ => m ∉ freqGrid2D M) g]
    congr 1; ext m; by_cases hm : m ∈ freqGrid2D M <;> simp [hm]
  rw [hrhs, ← (equivComplFreqGrid2D M hM).tsum_eq]
  have hs_sub : Summable (fun m : {m : ℤ × ℤ // m ∉ freqGrid2D M} => g m.1) :=
    hg.comp_injective Subtype.val_injective
  have hs_prod : Summable (fun p : {ξ : ℤ × ℤ // ξ ∈ freqGrid2D M} × {j : ℤ × ℤ // j ≠ 0} =>
      g (p.1.1.1 + (2 * M : ℤ) * p.2.1.1, p.1.1.2 + (2 * M : ℤ) * p.2.1.2)) :=
    (equivComplFreqGrid2D M hM).summable_iff.mpr hs_sub
  simp only [equivComplFreqGrid2D, Equiv.coe_fn_mk]
  rw [hs_prod.tsum_prod' (fun b => hs_prod.comp_injective (fun x y hxy => (Prod.mk.inj hxy).2)),
    tsum_fintype, ← Finset.sum_coe_sort (freqGrid2D M)]

/-! ### Section 5: Tail convergence and modular 1D & 2D Sobolev error bounds -/

private lemma tsum_compl_eq_sub_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {g : ι → ℝ}
    (hg : Summable g) :
    (∑' m : ι, if m ∈ s then (0 : ℝ) else g m) = (∑' m : ι, g m) - ∑ m ∈ s, g m := by
  have hs_in : Summable (fun m : ι => if m ∈ s then g m else 0) :=
    summable_of_ne_finset_zero (s := s) (fun m hm => by simp [hm])
  have hs_out : Summable (fun m : ι => if m ∈ s then 0 else g m) := by
    have heq : (fun m : ι => if m ∈ s then 0 else g m) =
        fun m => g m - (if m ∈ s then g m else 0) := by
      ext m; by_cases hm : m ∈ s <;> simp [hm]
    rw [heq]
    exact hg.sub hs_in
  have hsum : (∑' m : ι, if m ∈ s then g m else 0) = ∑ m ∈ s, g m := by
    rw [tsum_eq_sum (s := s) (fun m hm => by simp [hm])]
    refine Finset.sum_congr rfl fun m hm => by simp [hm]
  have hadd : (∑' m : ι, if m ∈ s then g m else 0) +
      (∑' m : ι, if m ∈ s then 0 else g m) = ∑' m : ι, g m := by
    rw [← hs_in.tsum_add hs_out]
    congr 1
    ext m
    by_cases hm : m ∈ s <;> simp [hm]
  linarith

private lemma tendsto_freqGrid1D_atTop :
    Filter.Tendsto freqGrid1D Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup (fun m => m.natAbs) + 1, fun M hM m hm => ?_⟩
  have hle : m.natAbs ≤ s.sup (fun x : ℤ => x.natAbs) :=
    Finset.le_sup (f := fun x : ℤ => x.natAbs) hm
  rw [mem_freqGrid1D_iff]
  omega

private lemma tendsto_freqGrid2D_atTop :
    Filter.Tendsto freqGrid2D Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup (fun m => max m.1.natAbs m.2.natAbs) + 1, fun M hM m hm => ?_⟩
  have hle : max m.1.natAbs m.2.natAbs ≤ s.sup (fun x : ℤ × ℤ => max x.1.natAbs x.2.natAbs) :=
    Finset.le_sup (f := fun x : ℤ × ℤ => max x.1.natAbs x.2.natAbs) hm
  rw [mem_freqGrid2D_iff]
  omega

private lemma pointwise_sq_bound_1D {L k : ℝ} {c : ℤ → ℂ} {M : ℕ}
    (hL : 0 < L) (hk : 1 / 2 < k) (hM : 0 < M)
    (hc : Summable (fun m : ℤ => (|(m : ℝ)|) ^ (2 * k) * ‖c m‖ ^ 2))
    (hc_norm : Summable (fun m : ℤ => ‖c m‖))
    {ξ : ℤ} (hξ : ξ ∈ freqGrid1D M) :
    ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2 ≤
      (aliasConst1D k * ((2 * M : ℝ)) ^ (-2 * k)) *
        (∑' j : ℤ, if j = 0 then (0 : ℝ) else
          (|((ξ + (2 * M : ℤ) * j : ℤ) : ℝ)|) ^ (2 * k) * ‖c (ξ + (2 * M : ℤ) * j)‖ ^ 2) := by
  have h2M_pos : 0 < 2 * M := by omega
  rw [dft1D_sub_cft1D hL h2M_pos hc_norm ξ]
  have hinj_nat : Function.Injective (fun j : ℤ => ξ + ((2 * M : ℕ) : ℤ) * j) := by
    intro x y hxy
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr h2M_pos.ne') (add_left_cancel hxy)
  have hinj_int : Function.Injective (fun j : ℤ => ξ + (2 * M : ℤ) * j) := by
    intro x y hxy
    exact mul_left_cancel₀ (by omega : (2 * M : ℤ) ≠ 0) (add_left_cancel hxy)
  have hs_c : Summable (fun j : ℤ => ‖if j = 0 then (0 : ℂ) else c (ξ + ((2 * M : ℕ) : ℤ) * j)‖) := by
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) (hc_norm.comp_injective hinj_nat)
    split_ifs
    · simp
    · exact le_rfl
  have htri : ‖∑' j : ℤ, if j = 0 then (0 : ℂ) else c (ξ + ((2 * M : ℕ) : ℤ) * j)‖ ≤
      ∑' j : ℤ, if j = 0 then (0 : ℝ) else ‖c (ξ + (2 * M : ℤ) * j)‖ := by
    calc
      ‖∑' j : ℤ, if j = 0 then (0 : ℂ) else c (ξ + ((2 * M : ℕ) : ℤ) * j)‖
          ≤ ∑' j : ℤ, ‖if j = 0 then (0 : ℂ) else c (ξ + ((2 * M : ℕ) : ℤ) * j)‖ :=
            norm_tsum_le_tsum_norm hs_c
      _ = ∑' j : ℤ, if j = 0 then (0 : ℝ) else ‖c (ξ + (2 * M : ℤ) * j)‖ := by
            congr 1; ext j; split_ifs <;> simp
  let a : ℤ → ℝ := fun j => if j = 0 then 0 else |((ξ + (2 * M : ℤ) * j : ℤ) : ℝ)| ^ (-k)
  let b : ℤ → ℝ := fun j => if j = 0 then 0 else |((ξ + (2 * M : ℤ) * j : ℤ) : ℝ)| ^ k * ‖c (ξ + (2 * M : ℤ) * j)‖
  have ha0 : ∀ j, 0 ≤ a j := fun j => by dsimp [a]; split_ifs <;> positivity
  have hb0 : ∀ j, 0 ≤ b j := fun j => by dsimp [b]; split_ifs <;> positivity
  obtain ⟨hw_summ, hw_le⟩ := uniform_weight_bound_1D hM hk hξ
  have ha2_eq : (fun j => a j ^ 2) =
      (fun j : ℤ => if j = 0 then (0 : ℝ) else |((ξ + (2 * M : ℤ) * j : ℤ) : ℝ)| ^ (-2 * k)) := by
    ext j; dsimp [a]; split_ifs
    · simp
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring
  have ha2 : Summable (fun j => a j ^ 2) := by rw [ha2_eq]; exact hw_summ
  have hb2_eq : (fun j => b j ^ 2) =
      (fun j : ℤ => if j = 0 then (0 : ℝ) else
        (|((ξ + (2 * M : ℤ) * j : ℤ) : ℝ)|) ^ (2 * k) * ‖c (ξ + (2 * M : ℤ) * j)‖ ^ 2) := by
    ext j; dsimp [b]; split_ifs
    · simp
    · rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      congr 2; push_cast; ring
  have hb2 : Summable (fun j => b j ^ 2) := by
    rw [hb2_eq]
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (hc.comp_injective hinj_int)
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)
    · split_ifs
      · exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)
      · exact le_rfl
  have hfactor : (fun j : ℤ => if j = 0 then (0 : ℝ) else ‖c (ξ + (2 * M : ℤ) * j)‖) =
      (fun j => a j * b j) := by
    ext j; dsimp [a, b]
    by_cases hj : j = 0
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      have hpos : (0 : ℝ) < |((ξ + (2 * M : ℤ) * j : ℤ) : ℝ)| := by
        have hlow := shifted_lattice_1D_lower_bound hM hξ hj
        have : (0 : ℝ) < (M : ℝ) * |(j : ℝ)| :=
          mul_pos (Nat.cast_pos.mpr hM) (abs_pos.mpr (Int.cast_ne_zero.mpr hj))
        linarith
      rw [← mul_assoc, ← Real.rpow_add hpos]
      simp
  have hcs := tsum_cauchy_schwarz_sq ha0 hb0 ha2 hb2
  have hB_nn : 0 ≤ ∑' j, b j ^ 2 := tsum_nonneg (fun j => sq_nonneg _)
  calc
    ‖∑' j : ℤ, if j = 0 then (0 : ℂ) else c (ξ + ((2 * M : ℕ) : ℤ) * j)‖ ^ 2
        ≤ (∑' j : ℤ, if j = 0 then (0 : ℝ) else ‖c (ξ + (2 * M : ℤ) * j)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ = (∑' j, a j * b j) ^ 2 := by rw [hfactor]
    _ ≤ (∑' j, a j ^ 2) * (∑' j, b j ^ 2) := hcs
    _ ≤ (aliasConst1D k * ((2 * M : ℝ)) ^ (-2 * k)) * (∑' j, b j ^ 2) := by
          rw [ha2_eq]
          exact mul_le_mul_of_nonneg_right hw_le hB_nn
    _ = (aliasConst1D k * ((2 * M : ℝ)) ^ (-2 * k)) *
          (∑' j : ℤ, if j = 0 then (0 : ℝ) else
            (|((ξ + (2 * M : ℤ) * j : ℤ) : ℝ)|) ^ (2 * k) * ‖c (ξ + (2 * M : ℤ) * j)‖ ^ 2) := by
          rw [hb2_eq]

private lemma trunc_bound_1D {k : ℝ} {c : ℤ → ℂ} {M : ℕ}
    (hk : 1 / 2 < k) (hM : 0 < M)
    (hc : Summable (fun m : ℤ => (|(m : ℝ)|) ^ (2 * k) * ‖c m‖ ^ 2)) :
    (∑' m : ℤ, if m ∈ freqGrid1D M then (0 : ℝ) else ‖c m‖ ^ 2) ≤
      (2 : ℝ) ^ (2 * k) * ((2 * M : ℝ)) ^ (-2 * k) * sobolevTailSq1D M k c := by
  have hsumm_tail : Summable (fun m : ℤ =>
      if m ∈ freqGrid1D M then (0 : ℝ) else (|(m : ℝ)|) ^ (2 * k) * ‖c m‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
      (fun m => by split_ifs <;> [positivity; exact le_rfl]) hc
  have hfac_eq : (2 : ℝ) ^ (2 * k) * ((2 * M : ℝ)) ^ (-2 * k) = (M : ℝ) ^ (-2 * k) := by
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ (M : ℝ))]
    have h2pow : (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (-2 * k) = 1 := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2)]; simp
    calc
      (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (-2 * k) * (M : ℝ) ^ (-2 * k))
          = ((2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (-2 * k)) * (M : ℝ) ^ (-2 * k) := by ring
      _ = (M : ℝ) ^ (-2 * k) := by rw [h2pow, one_mul]
  rw [hfac_eq, sobolevTailSq1D, ← tsum_mul_left]
  have hle_m : ∀ m : ℤ,
      (if m ∈ freqGrid1D M then (0 : ℝ) else ‖c m‖ ^ 2) ≤
        (M : ℝ) ^ (-2 * k) *
          (if m ∈ freqGrid1D M then (0 : ℝ) else (|(m : ℝ)|) ^ (2 * k) * ‖c m‖ ^ 2) := by
    intro m
    by_cases hm : m ∈ freqGrid1D M
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      rw [mem_freqGrid1D_iff] at hm
      have hM_le : (M : ℝ) ≤ |(m : ℝ)| := by
        have : m < -(M : ℤ) ∨ (M : ℤ) ≤ m := by omega
        rcases this with hlt | hge
        · rw [abs_of_neg (by exact_mod_cast (by omega : m < 0))]
          have : (M : ℤ) ≤ -m := by omega
          exact_mod_cast this
        · rw [abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ m))]
          exact_mod_cast hge
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hpow : (M : ℝ) ^ (2 * k) ≤ (|(m : ℝ)|) ^ (2 * k) :=
        Real.rpow_le_rpow hM_pos.le hM_le (by linarith)
      have hmul1 : (1 : ℝ) ≤ (M : ℝ) ^ (-2 * k) * (|(m : ℝ)|) ^ (2 * k) := by
        have hinv : (M : ℝ) ^ (-2 * k) * (M : ℝ) ^ (2 * k) = 1 := by
          rw [← Real.rpow_add hM_pos]; simp
        calc
          (1 : ℝ) = (M : ℝ) ^ (-2 * k) * (M : ℝ) ^ (2 * k) := hinv.symm
          _ ≤ (M : ℝ) ^ (-2 * k) * (|(m : ℝ)|) ^ (2 * k) :=
                mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hM_pos.le _)
      calc
        ‖c m‖ ^ 2 = 1 * ‖c m‖ ^ 2 := (one_mul _).symm
        _ ≤ ((M : ℝ) ^ (-2 * k) * (|(m : ℝ)|) ^ (2 * k)) * ‖c m‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hmul1 (sq_nonneg _)
        _ = (M : ℝ) ^ (-2 * k) * ((|(m : ℝ)|) ^ (2 * k) * ‖c m‖ ^ 2) := by ring
  have hsumm_c2 : Summable (fun m : ℤ => if m ∈ freqGrid1D M then (0 : ℝ) else ‖c m‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) hle_m (hsumm_tail.mul_left _)
  exact hsumm_c2.tsum_le_tsum hle_m (hsumm_tail.mul_left _)

private lemma sobolev_bounds_1D {L k : ℝ} {c : ℤ → ℂ}
    (hL : 0 < L) (hk : 1 / 2 < k)
    (hc : Summable (fun m : ℤ => (|(m : ℝ)|) ^ (2 * k) * ‖c m‖ ^ 2)) :
    (∀ M : ℕ, 0 < M →
      (∑ ξ ∈ freqGrid1D M,
          ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2 ≤
        aliasConst1D k * ((2 * M : ℝ)) ^ (-2 * k) * sobolevTailSq1D M k c) ∧
      (sobolevTailSq1D M k c ≤ sobolevSeminormSq1D k c) ∧
      (Real.sqrt (∑ ξ ∈ freqGrid1D M,
          ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2) ≤
        Real.sqrt (aliasConst1D k) * ((2 * M : ℝ)) ^ (-k) *
          Real.sqrt (sobolevSeminormSq1D k c)) ∧
      ((∑ ξ ∈ freqGrid1D M,
          ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2) +
        (∑' m : ℤ, if m ∈ freqGrid1D M then 0 else ‖c m‖ ^ 2) ≤
        (aliasConst1D k + (2 : ℝ) ^ (2 * k)) * ((2 * M : ℝ)) ^ (-2 * k) *
          sobolevTailSq1D M k c) ∧
      (∀ ξ ∈ freqGrid1D M,
        ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ≤
          Real.sqrt (aliasConst1D k) * ((2 * M : ℝ)) ^ (-k) *
            Real.sqrt (sobolevSeminormSq1D k c))) ∧
    Filter.Tendsto
      (fun M : ℕ => ((2 * M : ℝ)) ^ k * Real.sqrt (∑ ξ ∈ freqGrid1D M,
        ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2))
      Filter.atTop (nhds 0) := by
  have hc_norm : Summable (fun m : ℤ => ‖c m‖) := summable_norm_of_sobolev1D hk hc
  have hmain_M : ∀ M : ℕ, 0 < M →
      (∑ ξ ∈ freqGrid1D M,
          ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2 ≤
        aliasConst1D k * ((2 * M : ℝ)) ^ (-2 * k) * sobolevTailSq1D M k c) ∧
      (sobolevTailSq1D M k c ≤ sobolevSeminormSq1D k c) ∧
      (Real.sqrt (∑ ξ ∈ freqGrid1D M,
          ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2) ≤
        Real.sqrt (aliasConst1D k) * ((2 * M : ℝ)) ^ (-k) *
          Real.sqrt (sobolevSeminormSq1D k c)) ∧
      ((∑ ξ ∈ freqGrid1D M,
          ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2) +
        (∑' m : ℤ, if m ∈ freqGrid1D M then 0 else ‖c m‖ ^ 2) ≤
        (aliasConst1D k + (2 : ℝ) ^ (2 * k)) * ((2 * M : ℝ)) ^ (-2 * k) *
          sobolevTailSq1D M k c) ∧
      (∀ ξ ∈ freqGrid1D M,
        ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ≤
          Real.sqrt (aliasConst1D k) * ((2 * M : ℝ)) ^ (-k) *
            Real.sqrt (sobolevSeminormSq1D k c)) := by
    intro M hM
    have h2M_rpos : (0 : ℝ) < (2 * M : ℝ) := by positivity
    have hl2_tail :
        (∑ ξ ∈ freqGrid1D M,
            ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2) ≤
          aliasConst1D k * ((2 * M : ℝ)) ^ (-2 * k) * sobolevTailSq1D M k c := by
      calc
        (∑ ξ ∈ freqGrid1D M,
            ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2)
            ≤ ∑ ξ ∈ freqGrid1D M, (aliasConst1D k * ((2 * M : ℝ)) ^ (-2 * k)) *
                (∑' j : ℤ, if j = 0 then (0 : ℝ) else
                  (|((ξ + (2 * M : ℤ) * j : ℤ) : ℝ)|) ^ (2 * k) * ‖c (ξ + (2 * M : ℤ) * j)‖ ^ 2) :=
              Finset.sum_le_sum (fun ξ hξ => pointwise_sq_bound_1D hL hk hM hc hc_norm hξ)
        _ = (aliasConst1D k * ((2 * M : ℝ)) ^ (-2 * k)) *
              ∑ ξ ∈ freqGrid1D M, ∑' j : ℤ, if j = 0 then (0 : ℝ) else
                (|((ξ + (2 * M : ℤ) * j : ℤ) : ℝ)|) ^ (2 * k) * ‖c (ξ + (2 * M : ℤ) * j)‖ ^ 2 := by
              rw [← Finset.mul_sum]
        _ = aliasConst1D k * ((2 * M : ℝ)) ^ (-2 * k) * sobolevTailSq1D M k c := by
              rw [sum_tsum_residue_1D hM hc]
              rfl
    have htail_le : sobolevTailSq1D M k c ≤ sobolevSeminormSq1D k c := by
      unfold sobolevTailSq1D sobolevSeminormSq1D
      have hsumm_tail : Summable (fun m : ℤ =>
          if m ∈ freqGrid1D M then (0 : ℝ) else (|(m : ℝ)|) ^ (2 * k) * ‖c m‖ ^ 2) :=
        Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
          (fun m => by split_ifs <;> [positivity; exact le_rfl]) hc
      exact hsumm_tail.tsum_le_tsum (fun m => by split_ifs <;> [positivity; exact le_rfl]) hc
    have hsqrt_bound :
        Real.sqrt (∑ ξ ∈ freqGrid1D M,
            ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2) ≤
          Real.sqrt (aliasConst1D k) * ((2 * M : ℝ)) ^ (-k) *
            Real.sqrt (sobolevSeminormSq1D k c) := by
      have hC0 : 0 ≤ aliasConst1D k := aliasConst1D_nonneg k
      have hN0 : 0 ≤ ((2 * M : ℝ)) ^ (-2 * k) := Real.rpow_nonneg h2M_rpos.le _
      have hsq : ∑ ξ ∈ freqGrid1D M,
            ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2 ≤
          aliasConst1D k * ((2 * M : ℝ)) ^ (-2 * k) * sobolevSeminormSq1D k c :=
        le_trans hl2_tail (mul_le_mul_of_nonneg_left htail_le (mul_nonneg hC0 hN0))
      calc
        Real.sqrt (∑ ξ ∈ freqGrid1D M,
            ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2)
            ≤ Real.sqrt (aliasConst1D k * ((2 * M : ℝ)) ^ (-2 * k) * sobolevSeminormSq1D k c) :=
              Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (aliasConst1D k) * Real.sqrt (((2 * M : ℝ)) ^ (-2 * k)) *
              Real.sqrt (sobolevSeminormSq1D k c) := by
              rw [Real.sqrt_mul (mul_nonneg hC0 hN0), Real.sqrt_mul hC0]
        _ = Real.sqrt (aliasConst1D k) * ((2 * M : ℝ)) ^ (-k) *
              Real.sqrt (sobolevSeminormSq1D k c) := by
              congr 2
              have hpow : ((2 * M : ℝ)) ^ (-2 * k) = (((2 * M : ℝ)) ^ (-k)) ^ 2 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul h2M_rpos.le]
                congr 1; push_cast; ring
              rw [hpow, Real.sqrt_sq (Real.rpow_nonneg h2M_rpos.le _)]
    have htrunc := trunc_bound_1D hk hM hc
    have hfull :
        (∑ ξ ∈ freqGrid1D M,
            ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2) +
          (∑' m : ℤ, if m ∈ freqGrid1D M then 0 else ‖c m‖ ^ 2) ≤
          (aliasConst1D k + (2 : ℝ) ^ (2 * k)) * ((2 * M : ℝ)) ^ (-2 * k) *
            sobolevTailSq1D M k c := by
      linarith
    have hlinf : ∀ ξ ∈ freqGrid1D M,
        ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ≤
          Real.sqrt (aliasConst1D k) * ((2 * M : ℝ)) ^ (-k) *
            Real.sqrt (sobolevSeminormSq1D k c) := by
      intro ξ hξ
      have hle_sum :
          ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2 ≤
            ∑ η ∈ freqGrid1D M,
              ‖dft1D L (2 * M) (fourierEval1D L c) η - cft1D L (fourierEval1D L c) η‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun η => ‖dft1D L (2 * M) (fourierEval1D L c) η - cft1D L (fourierEval1D L c) η‖ ^ 2)
          (fun η _ => sq_nonneg _) hξ
      calc
        ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖
            = Real.sqrt (‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (∑ η ∈ freqGrid1D M,
              ‖dft1D L (2 * M) (fourierEval1D L c) η - cft1D L (fourierEval1D L c) η‖ ^ 2) :=
              Real.sqrt_le_sqrt hle_sum
        _ ≤ Real.sqrt (aliasConst1D k) * ((2 * M : ℝ)) ^ (-k) *
              Real.sqrt (sobolevSeminormSq1D k c) := hsqrt_bound
    exact ⟨hl2_tail, htail_le, hsqrt_bound, hfull, hlinf⟩
  refine ⟨hmain_M, ?_⟩
  have htail_tendsto : Filter.Tendsto (fun M : ℕ => sobolevTailSq1D M k c) Filter.atTop (nhds 0) := by
    have hsub : (fun M : ℕ => sobolevTailSq1D M k c) =
        fun M => (∑' m : ℤ, (|(m : ℝ)|) ^ (2 * k) * ‖c m‖ ^ 2) -
          ∑ m ∈ freqGrid1D M, (|(m : ℝ)|) ^ (2 * k) * ‖c m‖ ^ 2 := by
      ext M
      exact tsum_compl_eq_sub_sum (freqGrid1D M) hc
    rw [hsub]
    have hlim := hc.hasSum.comp tendsto_freqGrid1D_atTop
    have hdiff := (tendsto_const_nhds (x := ∑' m : ℤ, (|(m : ℝ)|) ^ (2 * k) * ‖c m‖ ^ 2)).sub hlim
    simpa [sub_self] using hdiff
  have hupper_tendsto :
      Filter.Tendsto (fun M : ℕ => Real.sqrt (aliasConst1D k) * Real.sqrt (sobolevTailSq1D M k c))
        Filter.atTop (nhds 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp htail_tendsto
    simpa [Real.sqrt_zero] using h1.const_mul (Real.sqrt (aliasConst1D k))
  refine squeeze_zero' (Filter.Eventually.of_forall fun M => ?_) ?_ hupper_tendsto
  · exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)
  · refine Filter.eventually_atTop.mpr ⟨1, fun M hM => ?_⟩
    have h2M_pos : (0 : ℝ) < (2 * M : ℝ) := by positivity
    have hl2 := (hmain_M M hM).1
    have hC0 : 0 ≤ aliasConst1D k := aliasConst1D_nonneg k
    have hN0 : 0 ≤ ((2 * M : ℝ)) ^ (-2 * k) := Real.rpow_nonneg h2M_pos.le _
    have hsqrt := Real.sqrt_le_sqrt hl2
    rw [Real.sqrt_mul (mul_nonneg hC0 hN0), Real.sqrt_mul hC0] at hsqrt
    have hpow : ((2 * M : ℝ)) ^ (-2 * k) = (((2 * M : ℝ)) ^ (-k)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2M_pos.le]
      congr 1; push_cast; ring
    rw [hpow, Real.sqrt_sq (Real.rpow_nonneg h2M_pos.le _)] at hsqrt
    have hcancel : ((2 * M : ℝ)) ^ k * ((2 * M : ℝ)) ^ (-k) = 1 := by
      rw [← Real.rpow_add h2M_pos]; simp
    calc
      ((2 * M : ℝ)) ^ k * Real.sqrt (∑ ξ ∈ freqGrid1D M,
          ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2)
          ≤ ((2 * M : ℝ)) ^ k * (Real.sqrt (aliasConst1D k) * ((2 * M : ℝ)) ^ (-k) *
              Real.sqrt (sobolevTailSq1D M k c)) :=
            mul_le_mul_of_nonneg_left hsqrt (Real.rpow_nonneg h2M_pos.le _)
      _ = Real.sqrt (aliasConst1D k) * (((2 * M : ℝ)) ^ k * ((2 * M : ℝ)) ^ (-k)) *
            Real.sqrt (sobolevTailSq1D M k c) := by ring
      _ = Real.sqrt (aliasConst1D k) * Real.sqrt (sobolevTailSq1D M k c) := by
            rw [hcancel, mul_one]

private lemma pointwise_sq_bound_2D {L k : ℝ} {c : ℤ × ℤ → ℂ} {M : ℕ}
    (hL : 0 < L) (hk : 1 < k) (hM : 0 < M)
    (hc : Summable (fun m : ℤ × ℤ => (euclidNorm2D m) ^ (2 * k) * ‖c m‖ ^ 2))
    (hc_norm : Summable (fun m : ℤ × ℤ => ‖c m‖))
    {ξ : ℤ × ℤ} (hξ : ξ ∈ freqGrid2D M) :
    ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2 ≤
      (aliasConst2D k * ((2 * M : ℝ)) ^ (-2 * k)) *
        (∑' j : ℤ × ℤ, if j = 0 then (0 : ℝ) else
          (euclidNorm2D (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)) ^ (2 * k) *
            ‖c (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)‖ ^ 2) := by
  have h2M_pos : 0 < 2 * M := by omega
  rw [dft2D_sub_cft2D hL h2M_pos hc_norm ξ]
  have hinj_nat : Function.Injective
      (fun j : ℤ × ℤ => (ξ.1 + ((2 * M : ℕ) : ℤ) * j.1, ξ.2 + ((2 * M : ℕ) : ℤ) * j.2)) := by
    intro x y hxy
    rcases Prod.mk.inj hxy with ⟨h1, h2⟩
    have hN0 : ((2 * M : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr h2M_pos.ne'
    exact Prod.ext (mul_left_cancel₀ hN0 (add_left_cancel h1))
      (mul_left_cancel₀ hN0 (add_left_cancel h2))
  have hinj_int : Function.Injective
      (fun j : ℤ × ℤ => (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)) := by
    intro x y hxy
    rcases Prod.mk.inj hxy with ⟨h1, h2⟩
    have hN0 : (2 * M : ℤ) ≠ 0 := by omega
    exact Prod.ext (mul_left_cancel₀ hN0 (add_left_cancel h1))
      (mul_left_cancel₀ hN0 (add_left_cancel h2))
  have hs_c : Summable (fun j : ℤ × ℤ =>
      ‖if j = 0 then (0 : ℂ) else c (ξ.1 + ((2 * M : ℕ) : ℤ) * j.1, ξ.2 + ((2 * M : ℕ) : ℤ) * j.2)‖) := by
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) (hc_norm.comp_injective hinj_nat)
    split_ifs
    · simp
    · exact le_rfl
  have htri : ‖∑' j : ℤ × ℤ,
        if j = 0 then (0 : ℂ) else c (ξ.1 + ((2 * M : ℕ) : ℤ) * j.1, ξ.2 + ((2 * M : ℕ) : ℤ) * j.2)‖ ≤
      ∑' j : ℤ × ℤ,
        if j = 0 then (0 : ℝ) else ‖c (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)‖ := by
    calc
      ‖∑' j : ℤ × ℤ,
          if j = 0 then (0 : ℂ) else c (ξ.1 + ((2 * M : ℕ) : ℤ) * j.1, ξ.2 + ((2 * M : ℕ) : ℤ) * j.2)‖
          ≤ ∑' j : ℤ × ℤ,
              ‖if j = 0 then (0 : ℂ) else c (ξ.1 + ((2 * M : ℕ) : ℤ) * j.1, ξ.2 + ((2 * M : ℕ) : ℤ) * j.2)‖ :=
            norm_tsum_le_tsum_norm hs_c
      _ = ∑' j : ℤ × ℤ,
            if j = 0 then (0 : ℝ) else ‖c (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)‖ := by
            congr 1; ext j; split_ifs <;> simp
  let a : ℤ × ℤ → ℝ := fun j =>
    if j = 0 then 0 else (euclidNorm2D (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)) ^ (-k)
  let b : ℤ × ℤ → ℝ := fun j =>
    if j = 0 then 0 else
      (euclidNorm2D (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)) ^ k *
        ‖c (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)‖
  have ha0 : ∀ j, 0 ≤ a j := fun j => by
    dsimp [a]; split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (euclidNorm2D_nonneg _) _
  have hb0 : ∀ j, 0 ≤ b j := fun j => by
    dsimp [b]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg (euclidNorm2D_nonneg _) _) (norm_nonneg _)
  obtain ⟨hw_summ, hw_le⟩ := uniform_weight_bound_2D hM hk hξ
  have ha2_eq : (fun j => a j ^ 2) =
      (fun j : ℤ × ℤ => if j = 0 then (0 : ℝ) else
        (euclidNorm2D (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)) ^ (-2 * k)) := by
    ext j; dsimp [a]; split_ifs
    · simp
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (euclidNorm2D_nonneg _)]
      congr 1; push_cast; ring
  have ha2 : Summable (fun j => a j ^ 2) := by rw [ha2_eq]; exact hw_summ
  have hb2_eq : (fun j => b j ^ 2) =
      (fun j : ℤ × ℤ => if j = 0 then (0 : ℝ) else
        (euclidNorm2D (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)) ^ (2 * k) *
          ‖c (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)‖ ^ 2) := by
    ext j; dsimp [b]; split_ifs
    · simp
    · rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (euclidNorm2D_nonneg _)]
      congr 2; push_cast; ring
  have hb2 : Summable (fun j => b j ^ 2) := by
    rw [hb2_eq]
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (hc.comp_injective hinj_int)
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg (Real.rpow_nonneg (euclidNorm2D_nonneg _) _) (sq_nonneg _)
    · split_ifs
      · exact mul_nonneg (Real.rpow_nonneg (euclidNorm2D_nonneg _) _) (sq_nonneg _)
      · exact le_rfl
  have hfactor : (fun j : ℤ × ℤ =>
        if j = 0 then (0 : ℝ) else ‖c (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)‖) =
      (fun j => a j * b j) := by
    ext j; dsimp [a, b]
    by_cases hj : j = 0
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      have hlow := shifted_lattice_2D_lower_bound hM hξ hj
      have hpos : (0 : ℝ) < euclidNorm2D (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2) :=
        lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hM) (max_abs_pos_of_ne_zero hj)) hlow
      rw [← mul_assoc, ← Real.rpow_add hpos]
      simp
  have hcs := tsum_cauchy_schwarz_sq ha0 hb0 ha2 hb2
  have hB_nn : 0 ≤ ∑' j, b j ^ 2 := tsum_nonneg (fun j => sq_nonneg _)
  calc
    ‖∑' j : ℤ × ℤ,
        if j = 0 then (0 : ℂ) else c (ξ.1 + ((2 * M : ℕ) : ℤ) * j.1, ξ.2 + ((2 * M : ℕ) : ℤ) * j.2)‖ ^ 2
        ≤ (∑' j : ℤ × ℤ,
            if j = 0 then (0 : ℝ) else ‖c (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ = (∑' j, a j * b j) ^ 2 := by rw [hfactor]
    _ ≤ (∑' j, a j ^ 2) * (∑' j, b j ^ 2) := hcs
    _ ≤ (aliasConst2D k * ((2 * M : ℝ)) ^ (-2 * k)) * (∑' j, b j ^ 2) := by
          rw [ha2_eq]
          exact mul_le_mul_of_nonneg_right hw_le hB_nn
    _ = (aliasConst2D k * ((2 * M : ℝ)) ^ (-2 * k)) *
          (∑' j : ℤ × ℤ, if j = 0 then (0 : ℝ) else
            (euclidNorm2D (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)) ^ (2 * k) *
              ‖c (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)‖ ^ 2) := by
          rw [hb2_eq]

private lemma trunc_bound_2D {k : ℝ} {c : ℤ × ℤ → ℂ} {M : ℕ}
    (hk : 1 < k) (hM : 0 < M)
    (hc : Summable (fun m : ℤ × ℤ => (euclidNorm2D m) ^ (2 * k) * ‖c m‖ ^ 2)) :
    (∑' m : ℤ × ℤ, if m ∈ freqGrid2D M then (0 : ℝ) else ‖c m‖ ^ 2) ≤
      (2 : ℝ) ^ (2 * k) * ((2 * M : ℝ)) ^ (-2 * k) * sobolevTailSq2D M k c := by
  have hsumm_tail : Summable (fun m : ℤ × ℤ =>
      if m ∈ freqGrid2D M then (0 : ℝ) else (euclidNorm2D m) ^ (2 * k) * ‖c m‖ ^ 2) :=
    Summable.of_nonneg_of_le
      (fun m => by split_ifs <;> [exact le_rfl; exact mul_nonneg (Real.rpow_nonneg (euclidNorm2D_nonneg _) _) (sq_nonneg _)])
      (fun m => by split_ifs <;> [exact mul_nonneg (Real.rpow_nonneg (euclidNorm2D_nonneg _) _) (sq_nonneg _); exact le_rfl])
      hc
  have hfac_eq : (2 : ℝ) ^ (2 * k) * ((2 * M : ℝ)) ^ (-2 * k) = (M : ℝ) ^ (-2 * k) := by
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ (M : ℝ))]
    have h2pow : (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (-2 * k) = 1 := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2)]; simp
    calc
      (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (-2 * k) * (M : ℝ) ^ (-2 * k))
          = ((2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (-2 * k)) * (M : ℝ) ^ (-2 * k) := by ring
      _ = (M : ℝ) ^ (-2 * k) := by rw [h2pow, one_mul]
  rw [hfac_eq, sobolevTailSq2D, ← tsum_mul_left]
  have hle_m : ∀ m : ℤ × ℤ,
      (if m ∈ freqGrid2D M then (0 : ℝ) else ‖c m‖ ^ 2) ≤
        (M : ℝ) ^ (-2 * k) *
          (if m ∈ freqGrid2D M then (0 : ℝ) else (euclidNorm2D m) ^ (2 * k) * ‖c m‖ ^ 2) := by
    intro m
    by_cases hm : m ∈ freqGrid2D M
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      rw [mem_freqGrid2D_iff] at hm
      have hM_le : (M : ℝ) ≤ euclidNorm2D m := by
        have hcases : (m.1 < -(M : ℤ) ∨ (M : ℤ) ≤ m.1) ∨ (m.2 < -(M : ℤ) ∨ (M : ℤ) ≤ m.2) := by
          omega
        rcases hcases with (hlt | hge) | (hlt | hge)
        · refine le_trans ?_ (abs_le_euclidNorm2D_fst m)
          rw [abs_of_neg (by exact_mod_cast (by omega : m.1 < 0))]
          have : (M : ℤ) ≤ -m.1 := by omega
          exact_mod_cast this
        · refine le_trans ?_ (abs_le_euclidNorm2D_fst m)
          rw [abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ m.1))]
          exact_mod_cast hge
        · refine le_trans ?_ (abs_le_euclidNorm2D_snd m)
          rw [abs_of_neg (by exact_mod_cast (by omega : m.2 < 0))]
          have : (M : ℤ) ≤ -m.2 := by omega
          exact_mod_cast this
        · refine le_trans ?_ (abs_le_euclidNorm2D_snd m)
          rw [abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ m.2))]
          exact_mod_cast hge
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hpow : (M : ℝ) ^ (2 * k) ≤ (euclidNorm2D m) ^ (2 * k) :=
        Real.rpow_le_rpow hM_pos.le hM_le (by linarith)
      have hmul1 : (1 : ℝ) ≤ (M : ℝ) ^ (-2 * k) * (euclidNorm2D m) ^ (2 * k) := by
        have hinv : (M : ℝ) ^ (-2 * k) * (M : ℝ) ^ (2 * k) = 1 := by
          rw [← Real.rpow_add hM_pos]; simp
        calc
          (1 : ℝ) = (M : ℝ) ^ (-2 * k) * (M : ℝ) ^ (2 * k) := hinv.symm
          _ ≤ (M : ℝ) ^ (-2 * k) * (euclidNorm2D m) ^ (2 * k) :=
                mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hM_pos.le _)
      calc
        ‖c m‖ ^ 2 = 1 * ‖c m‖ ^ 2 := (one_mul _).symm
        _ ≤ ((M : ℝ) ^ (-2 * k) * (euclidNorm2D m) ^ (2 * k)) * ‖c m‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hmul1 (sq_nonneg _)
        _ = (M : ℝ) ^ (-2 * k) * ((euclidNorm2D m) ^ (2 * k) * ‖c m‖ ^ 2) := by ring
  have hsumm_c2 : Summable (fun m : ℤ × ℤ => if m ∈ freqGrid2D M then (0 : ℝ) else ‖c m‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) hle_m (hsumm_tail.mul_left _)
  exact hsumm_c2.tsum_le_tsum hle_m (hsumm_tail.mul_left _)

private lemma sobolev_bounds_2D {L k : ℝ} {c : ℤ × ℤ → ℂ}
    (hL : 0 < L) (hk : 1 < k)
    (hc : Summable (fun m : ℤ × ℤ => (euclidNorm2D m) ^ (2 * k) * ‖c m‖ ^ 2)) :
    (∀ M : ℕ, 0 < M →
      (∑ ξ ∈ freqGrid2D M,
          ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2 ≤
        aliasConst2D k * ((2 * M : ℝ)) ^ (-2 * k) * sobolevTailSq2D M k c) ∧
      (sobolevTailSq2D M k c ≤ sobolevSeminormSq2D k c) ∧
      (Real.sqrt (∑ ξ ∈ freqGrid2D M,
          ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2) ≤
        Real.sqrt (aliasConst2D k) * ((2 * M : ℝ)) ^ (-k) *
          Real.sqrt (sobolevSeminormSq2D k c)) ∧
      ((∑ ξ ∈ freqGrid2D M,
          ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2) +
        (∑' m : ℤ × ℤ, if m ∈ freqGrid2D M then 0 else ‖c m‖ ^ 2) ≤
        (aliasConst2D k + (2 : ℝ) ^ (2 * k)) * ((2 * M : ℝ)) ^ (-2 * k) *
          sobolevTailSq2D M k c) ∧
      (∀ ξ ∈ freqGrid2D M,
        ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ≤
          Real.sqrt (aliasConst2D k) * ((2 * M : ℝ)) ^ (-k) *
            Real.sqrt (sobolevSeminormSq2D k c))) ∧
    Filter.Tendsto
      (fun M : ℕ => ((2 * M : ℝ)) ^ k * Real.sqrt (∑ ξ ∈ freqGrid2D M,
        ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2))
      Filter.atTop (nhds 0) := by
  have hc_norm : Summable (fun m : ℤ × ℤ => ‖c m‖) := summable_norm_of_sobolev2D hk hc
  have hmain_M : ∀ M : ℕ, 0 < M →
      (∑ ξ ∈ freqGrid2D M,
          ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2 ≤
        aliasConst2D k * ((2 * M : ℝ)) ^ (-2 * k) * sobolevTailSq2D M k c) ∧
      (sobolevTailSq2D M k c ≤ sobolevSeminormSq2D k c) ∧
      (Real.sqrt (∑ ξ ∈ freqGrid2D M,
          ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2) ≤
        Real.sqrt (aliasConst2D k) * ((2 * M : ℝ)) ^ (-k) *
          Real.sqrt (sobolevSeminormSq2D k c)) ∧
      ((∑ ξ ∈ freqGrid2D M,
          ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2) +
        (∑' m : ℤ × ℤ, if m ∈ freqGrid2D M then 0 else ‖c m‖ ^ 2) ≤
        (aliasConst2D k + (2 : ℝ) ^ (2 * k)) * ((2 * M : ℝ)) ^ (-2 * k) *
          sobolevTailSq2D M k c) ∧
      (∀ ξ ∈ freqGrid2D M,
        ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ≤
          Real.sqrt (aliasConst2D k) * ((2 * M : ℝ)) ^ (-k) *
            Real.sqrt (sobolevSeminormSq2D k c)) := by
    intro M hM
    have h2M_rpos : (0 : ℝ) < (2 * M : ℝ) := by positivity
    have hl2_tail :
        (∑ ξ ∈ freqGrid2D M,
            ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2) ≤
          aliasConst2D k * ((2 * M : ℝ)) ^ (-2 * k) * sobolevTailSq2D M k c := by
      calc
        (∑ ξ ∈ freqGrid2D M,
            ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2)
            ≤ ∑ ξ ∈ freqGrid2D M, (aliasConst2D k * ((2 * M : ℝ)) ^ (-2 * k)) *
                (∑' j : ℤ × ℤ, if j = 0 then (0 : ℝ) else
                  (euclidNorm2D (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)) ^ (2 * k) *
                    ‖c (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)‖ ^ 2) :=
              Finset.sum_le_sum (fun ξ hξ => pointwise_sq_bound_2D hL hk hM hc hc_norm hξ)
        _ = (aliasConst2D k * ((2 * M : ℝ)) ^ (-2 * k)) *
              ∑ ξ ∈ freqGrid2D M, ∑' j : ℤ × ℤ, if j = 0 then (0 : ℝ) else
                (euclidNorm2D (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)) ^ (2 * k) *
                  ‖c (ξ.1 + (2 * M : ℤ) * j.1, ξ.2 + (2 * M : ℤ) * j.2)‖ ^ 2 := by
              rw [← Finset.mul_sum]
        _ = aliasConst2D k * ((2 * M : ℝ)) ^ (-2 * k) * sobolevTailSq2D M k c := by
              rw [sum_tsum_residue_2D hM hc]
              rfl
    have htail_le : sobolevTailSq2D M k c ≤ sobolevSeminormSq2D k c := by
      unfold sobolevTailSq2D sobolevSeminormSq2D
      have hsumm_tail : Summable (fun m : ℤ × ℤ =>
          if m ∈ freqGrid2D M then (0 : ℝ) else (euclidNorm2D m) ^ (2 * k) * ‖c m‖ ^ 2) :=
        Summable.of_nonneg_of_le
          (fun m => by split_ifs <;> [exact le_rfl; exact mul_nonneg (Real.rpow_nonneg (euclidNorm2D_nonneg _) _) (sq_nonneg _)])
          (fun m => by split_ifs <;> [exact mul_nonneg (Real.rpow_nonneg (euclidNorm2D_nonneg _) _) (sq_nonneg _); exact le_rfl])
          hc
      exact hsumm_tail.tsum_le_tsum
        (fun m => by split_ifs <;> [exact mul_nonneg (Real.rpow_nonneg (euclidNorm2D_nonneg _) _) (sq_nonneg _); exact le_rfl])
        hc
    have hsqrt_bound :
        Real.sqrt (∑ ξ ∈ freqGrid2D M,
            ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2) ≤
          Real.sqrt (aliasConst2D k) * ((2 * M : ℝ)) ^ (-k) *
            Real.sqrt (sobolevSeminormSq2D k c) := by
      have hC0 : 0 ≤ aliasConst2D k := aliasConst2D_nonneg k
      have hN0 : 0 ≤ ((2 * M : ℝ)) ^ (-2 * k) := Real.rpow_nonneg h2M_rpos.le _
      have hsq : ∑ ξ ∈ freqGrid2D M,
            ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2 ≤
          aliasConst2D k * ((2 * M : ℝ)) ^ (-2 * k) * sobolevSeminormSq2D k c :=
        le_trans hl2_tail (mul_le_mul_of_nonneg_left htail_le (mul_nonneg hC0 hN0))
      calc
        Real.sqrt (∑ ξ ∈ freqGrid2D M,
            ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2)
            ≤ Real.sqrt (aliasConst2D k * ((2 * M : ℝ)) ^ (-2 * k) * sobolevSeminormSq2D k c) :=
              Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (aliasConst2D k) * Real.sqrt (((2 * M : ℝ)) ^ (-2 * k)) *
              Real.sqrt (sobolevSeminormSq2D k c) := by
              rw [Real.sqrt_mul (mul_nonneg hC0 hN0), Real.sqrt_mul hC0]
        _ = Real.sqrt (aliasConst2D k) * ((2 * M : ℝ)) ^ (-k) *
              Real.sqrt (sobolevSeminormSq2D k c) := by
              congr 2
              have hpow : ((2 * M : ℝ)) ^ (-2 * k) = (((2 * M : ℝ)) ^ (-k)) ^ 2 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul h2M_rpos.le]
                congr 1; push_cast; ring
              rw [hpow, Real.sqrt_sq (Real.rpow_nonneg h2M_rpos.le _)]
    have htrunc := trunc_bound_2D hk hM hc
    have hfull :
        (∑ ξ ∈ freqGrid2D M,
            ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2) +
          (∑' m : ℤ × ℤ, if m ∈ freqGrid2D M then 0 else ‖c m‖ ^ 2) ≤
          (aliasConst2D k + (2 : ℝ) ^ (2 * k)) * ((2 * M : ℝ)) ^ (-2 * k) *
            sobolevTailSq2D M k c := by
      linarith
    have hlinf : ∀ ξ ∈ freqGrid2D M,
        ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ≤
          Real.sqrt (aliasConst2D k) * ((2 * M : ℝ)) ^ (-k) *
            Real.sqrt (sobolevSeminormSq2D k c) := by
      intro ξ hξ
      have hle_sum :
          ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2 ≤
            ∑ η ∈ freqGrid2D M,
              ‖dft2D L (2 * M) (fourierEval2D L c) η - cft2D L (fourierEval2D L c) η‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun η => ‖dft2D L (2 * M) (fourierEval2D L c) η - cft2D L (fourierEval2D L c) η‖ ^ 2)
          (fun η _ => sq_nonneg _) hξ
      calc
        ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖
            = Real.sqrt (‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (∑ η ∈ freqGrid2D M,
              ‖dft2D L (2 * M) (fourierEval2D L c) η - cft2D L (fourierEval2D L c) η‖ ^ 2) :=
              Real.sqrt_le_sqrt hle_sum
        _ ≤ Real.sqrt (aliasConst2D k) * ((2 * M : ℝ)) ^ (-k) *
              Real.sqrt (sobolevSeminormSq2D k c) := hsqrt_bound
    exact ⟨hl2_tail, htail_le, hsqrt_bound, hfull, hlinf⟩
  refine ⟨hmain_M, ?_⟩
  have htail_tendsto : Filter.Tendsto (fun M : ℕ => sobolevTailSq2D M k c) Filter.atTop (nhds 0) := by
    have hsub : (fun M : ℕ => sobolevTailSq2D M k c) =
        fun M => (∑' m : ℤ × ℤ, (euclidNorm2D m) ^ (2 * k) * ‖c m‖ ^ 2) -
          ∑ m ∈ freqGrid2D M, (euclidNorm2D m) ^ (2 * k) * ‖c m‖ ^ 2 := by
      ext M
      exact tsum_compl_eq_sub_sum (freqGrid2D M) hc
    rw [hsub]
    have hlim := hc.hasSum.comp tendsto_freqGrid2D_atTop
    have hdiff := (tendsto_const_nhds (x := ∑' m : ℤ × ℤ, (euclidNorm2D m) ^ (2 * k) * ‖c m‖ ^ 2)).sub hlim
    simpa [sub_self] using hdiff
  have hupper_tendsto :
      Filter.Tendsto (fun M : ℕ => Real.sqrt (aliasConst2D k) * Real.sqrt (sobolevTailSq2D M k c))
        Filter.atTop (nhds 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp htail_tendsto
    simpa [Real.sqrt_zero] using h1.const_mul (Real.sqrt (aliasConst2D k))
  refine squeeze_zero' (Filter.Eventually.of_forall fun M => ?_) ?_ hupper_tendsto
  · exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)
  · refine Filter.eventually_atTop.mpr ⟨1, fun M hM => ?_⟩
    have h2M_pos : (0 : ℝ) < (2 * M : ℝ) := by positivity
    have hl2 := (hmain_M M hM).1
    have hC0 : 0 ≤ aliasConst2D k := aliasConst2D_nonneg k
    have hN0 : 0 ≤ ((2 * M : ℝ)) ^ (-2 * k) := Real.rpow_nonneg h2M_pos.le _
    have hsqrt := Real.sqrt_le_sqrt hl2
    rw [Real.sqrt_mul (mul_nonneg hC0 hN0), Real.sqrt_mul hC0] at hsqrt
    have hpow : ((2 * M : ℝ)) ^ (-2 * k) = (((2 * M : ℝ)) ^ (-k)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2M_pos.le]
      congr 1; push_cast; ring
    rw [hpow, Real.sqrt_sq (Real.rpow_nonneg h2M_pos.le _)] at hsqrt
    have hcancel : ((2 * M : ℝ)) ^ k * ((2 * M : ℝ)) ^ (-k) = 1 := by
      rw [← Real.rpow_add h2M_pos]; simp
    calc
      ((2 * M : ℝ)) ^ k * Real.sqrt (∑ ξ ∈ freqGrid2D M,
          ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2)
          ≤ ((2 * M : ℝ)) ^ k * (Real.sqrt (aliasConst2D k) * ((2 * M : ℝ)) ^ (-k) *
              Real.sqrt (sobolevTailSq2D M k c)) :=
            mul_le_mul_of_nonneg_left hsqrt (Real.rpow_nonneg h2M_pos.le _)
      _ = Real.sqrt (aliasConst2D k) * (((2 * M : ℝ)) ^ k * ((2 * M : ℝ)) ^ (-k)) *
            Real.sqrt (sobolevTailSq2D M k c) := by ring
      _ = Real.sqrt (aliasConst2D k) * Real.sqrt (sobolevTailSq2D M k c) := by
            rw [hcancel, mul_one]

/-! ### Section 6: Exact sharpness of the N^{-k} rate (1D and 2D) -/

private lemma sharpness_1D {L k : ℝ} {M : ℕ} (hL : 0 < L) (_hk : 0 < k) (hM : 0 < M) :
    ∃ c : ℤ → ℂ,
      Summable (fun m : ℤ => (|(m : ℝ)|) ^ (2 * k) * ‖c m‖ ^ 2) ∧
      0 < sobolevSeminormSq1D k c ∧
      Real.sqrt (∑ ξ ∈ freqGrid1D M,
        ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2) =
        ((2 * M : ℝ)) ^ (-k) * Real.sqrt (sobolevSeminormSq1D k c) := by
  let c : ℤ → ℂ := fun m => if m = (2 * M : ℤ) then 1 else 0
  have hc_norm : Summable (fun m : ℤ => ‖c m‖) :=
    summable_of_ne_finset_zero (s := {(2 * M : ℤ)}) (fun m hm => by
      simp only [Finset.mem_singleton] at hm
      simp [c, hm])
  have hc_sob : Summable (fun m : ℤ => (|(m : ℝ)|) ^ (2 * k) * ‖c m‖ ^ 2) :=
    summable_of_ne_finset_zero (s := {(2 * M : ℤ)}) (fun m hm => by
      simp only [Finset.mem_singleton] at hm
      simp [c, hm])
  have h2M_rpos : (0 : ℝ) < (2 * M : ℝ) := by positivity
  have hsob_val : sobolevSeminormSq1D k c = ((2 * M : ℝ)) ^ (2 * k) := by
    unfold sobolevSeminormSq1D
    rw [tsum_eq_single (2 * M : ℤ)]
    · simp only [c, ↓reduceIte, norm_one, one_pow, mul_one]
      congr 1
      push_cast
      exact abs_of_pos h2M_rpos
    · intro m hm
      simp [c, hm]
  have h2M_pos : 0 < 2 * M := by omega
  have herr_term : ∀ ξ ∈ freqGrid1D M,
      ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2 =
        if ξ = 0 then (1 : ℝ) else 0 := by
    intro ξ hξ
    rw [dft1D_sub_cft1D hL h2M_pos hc_norm ξ]
    have hξ' : -(M : ℤ) ≤ ξ ∧ ξ < (M : ℤ) := (mem_freqGrid1D_iff M ξ).mp hξ
    by_cases hξ0 : ξ = 0
    · subst hξ0
      simp only [↓reduceIte]
      have htsum : (∑' j : ℤ, if j = 0 then (0 : ℂ) else c (0 + ((2 * M : ℕ) : ℤ) * j)) = 1 := by
        rw [tsum_eq_single (1 : ℤ)]
        · simp [c]
        · intro j hj
          by_cases hj0 : j = 0
          · simp [hj0]
          · simp only [hj0, ↓reduceIte, c]
            have hne : (0 : ℤ) + ((2 * M : ℕ) : ℤ) * j ≠ (2 * M : ℤ) := by
              push_cast
              intro heq
              have : (2 * M : ℤ) * j = (2 * M : ℤ) * 1 := by linarith
              exact hj (mul_left_cancel₀ (by omega) this)
            rw [if_neg hne]
      rw [htsum]
      simp
    · simp only [hξ0, ↓reduceIte]
      have hzero : ∀ j : ℤ,
          (if j = 0 then (0 : ℂ) else c (ξ + ((2 * M : ℕ) : ℤ) * j)) = 0 := by
        intro j
        by_cases hj0 : j = 0
        · simp [hj0]
        · simp only [hj0, ↓reduceIte, c]
          have hne : ξ + ((2 * M : ℕ) : ℤ) * j ≠ (2 * M : ℤ) := by
            push_cast
            intro heq
            have : ξ = (2 * M : ℤ) * (1 - j) := by linarith
            rcases lt_trichotomy (1 - j) 0 with hlt | heq0 | hgt
            · nlinarith
            · exact hξ0 (by nlinarith)
            · nlinarith
          rw [if_neg hne]
      have htsum : (∑' j : ℤ, if j = 0 then (0 : ℂ) else c (ξ + ((2 * M : ℕ) : ℤ) * j)) = 0 := by
        simp_rw [hzero]
        exact tsum_zero
      rw [htsum]
      simp
  have hsum_eq : (∑ ξ ∈ freqGrid1D M,
      ‖dft1D L (2 * M) (fourierEval1D L c) ξ - cft1D L (fourierEval1D L c) ξ‖ ^ 2) = 1 := by
    rw [Finset.sum_congr rfl herr_term, Finset.sum_ite_eq']
    have h0mem : (0 : ℤ) ∈ freqGrid1D M := by
      rw [mem_freqGrid1D_iff]
      omega
    simp [h0mem]
  refine ⟨c, hc_sob, ?_, ?_⟩
  · rw [hsob_val]
    exact Real.rpow_pos_of_pos h2M_rpos _
  · rw [hsum_eq, hsob_val, Real.sqrt_one]
    have hpow : ((2 * M : ℝ)) ^ (2 * k) = (((2 * M : ℝ)) ^ k) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2M_rpos.le]
      congr 1; push_cast; ring
    rw [hpow, Real.sqrt_sq (Real.rpow_nonneg h2M_rpos.le _), ← Real.rpow_add h2M_rpos]
    simp

private lemma sharpness_2D {L k : ℝ} {M : ℕ} (hL : 0 < L) (_hk : 0 < k) (hM : 0 < M) :
    ∃ c : ℤ × ℤ → ℂ,
      Summable (fun m : ℤ × ℤ => (euclidNorm2D m) ^ (2 * k) * ‖c m‖ ^ 2) ∧
      0 < sobolevSeminormSq2D k c ∧
      Real.sqrt (∑ ξ ∈ freqGrid2D M,
        ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2) =
        ((2 * M : ℝ)) ^ (-k) * Real.sqrt (sobolevSeminormSq2D k c) := by
  let c : ℤ × ℤ → ℂ := fun m => if m = ((2 * M : ℤ), (0 : ℤ)) then 1 else 0
  have hc_norm : Summable (fun m : ℤ × ℤ => ‖c m‖) :=
    summable_of_ne_finset_zero (s := {((2 * M : ℤ), (0 : ℤ))}) (fun m hm => by
      simp only [Finset.mem_singleton] at hm
      simp [c, hm])
  have hc_sob : Summable (fun m : ℤ × ℤ => (euclidNorm2D m) ^ (2 * k) * ‖c m‖ ^ 2) :=
    summable_of_ne_finset_zero (s := {((2 * M : ℤ), (0 : ℤ))}) (fun m hm => by
      simp only [Finset.mem_singleton] at hm
      simp [c, hm])
  have h2M_rpos : (0 : ℝ) < (2 * M : ℝ) := by positivity
  have hsob_val : sobolevSeminormSq2D k c = ((2 * M : ℝ)) ^ (2 * k) := by
    unfold sobolevSeminormSq2D
    rw [tsum_eq_single ((2 * M : ℤ), (0 : ℤ))]
    · simp only [c, ↓reduceIte, norm_one, one_pow, mul_one, euclidNorm2D]
      congr 1
      push_cast
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq h2M_rpos.le]
    · intro m hm
      simp [c, hm]
  have h2M_pos : 0 < 2 * M := by omega
  have herr_term : ∀ ξ ∈ freqGrid2D M,
      ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2 =
        if ξ = (0, 0) then (1 : ℝ) else 0 := by
    intro ξ hξ
    rw [dft2D_sub_cft2D hL h2M_pos hc_norm ξ]
    have hξ' := (mem_freqGrid2D_iff M ξ).mp hξ
    by_cases hξ0 : ξ = (0, 0)
    · subst hξ0
      simp only [↓reduceIte]
      have htsum : (∑' j : ℤ × ℤ,
          if j = 0 then (0 : ℂ) else
            c ((0 : ℤ) + ((2 * M : ℕ) : ℤ) * j.1, (0 : ℤ) + ((2 * M : ℕ) : ℤ) * j.2)) = 1 := by
        rw [tsum_eq_single ((1 : ℤ), (0 : ℤ))]
        · simp [c]
        · intro j hj
          by_cases hj0 : j = 0
          · simp [hj0]
          · simp only [hj0, ↓reduceIte, c]
            have hne : ((0 : ℤ) + ((2 * M : ℕ) : ℤ) * j.1, (0 : ℤ) + ((2 * M : ℕ) : ℤ) * j.2) ≠
                ((2 * M : ℤ), (0 : ℤ)) := by
              intro heq
              rcases Prod.mk.inj heq with ⟨ha, hb⟩
              push_cast at ha hb
              have hj1 : j.1 = 1 := mul_left_cancel₀ (by omega : (2 * M : ℤ) ≠ 0) (by linarith)
              have hj2 : j.2 = 0 := mul_left_cancel₀ (by omega : (2 * M : ℤ) ≠ 0) (by linarith)
              exact hj (Prod.ext hj1 hj2)
            rw [if_neg hne]
      rw [htsum]
      simp
    · simp only [hξ0, ↓reduceIte]
      have hzero : ∀ j : ℤ × ℤ,
          (if j = 0 then (0 : ℂ) else
            c (ξ.1 + ((2 * M : ℕ) : ℤ) * j.1, ξ.2 + ((2 * M : ℕ) : ℤ) * j.2)) = 0 := by
        intro j
        by_cases hj0 : j = 0
        · simp [hj0]
        · simp only [hj0, ↓reduceIte, c]
          have hne : (ξ.1 + ((2 * M : ℕ) : ℤ) * j.1, ξ.2 + ((2 * M : ℕ) : ℤ) * j.2) ≠
              ((2 * M : ℤ), (0 : ℤ)) := by
            intro heq
            rcases Prod.mk.inj heq with ⟨ha, hb⟩
            push_cast at ha hb
            have hξ1_0 : ξ.1 = 0 := by
              have : ξ.1 = (2 * M : ℤ) * (1 - j.1) := by linarith
              rcases lt_trichotomy (1 - j.1) 0 with hlt | heq0 | hgt <;> nlinarith
            have hξ2_0 : ξ.2 = 0 := by
              have : ξ.2 = (2 * M : ℤ) * (-j.2) := by linarith
              rcases lt_trichotomy (-j.2) 0 with hlt | heq0 | hgt <;> nlinarith
            exact hξ0 (Prod.ext hξ1_0 hξ2_0)
          rw [if_neg hne]
      have htsum : (∑' j : ℤ × ℤ,
          if j = 0 then (0 : ℂ) else
            c (ξ.1 + ((2 * M : ℕ) : ℤ) * j.1, ξ.2 + ((2 * M : ℕ) : ℤ) * j.2)) = 0 := by
        simp_rw [hzero]
        exact tsum_zero
      rw [htsum]
      simp
  have hsum_eq : (∑ ξ ∈ freqGrid2D M,
      ‖dft2D L (2 * M) (fourierEval2D L c) ξ - cft2D L (fourierEval2D L c) ξ‖ ^ 2) = 1 := by
    rw [Finset.sum_congr rfl herr_term, Finset.sum_ite_eq']
    have h0mem : ((0 : ℤ), (0 : ℤ)) ∈ freqGrid2D M := by
      rw [mem_freqGrid2D_iff]
      omega
    simp [h0mem]
  refine ⟨c, hc_sob, ?_, ?_⟩
  · rw [hsob_val]
    exact Real.rpow_pos_of_pos h2M_rpos _
  · rw [hsum_eq, hsob_val, Real.sqrt_one]
    have hpow : ((2 * M : ℝ)) ^ (2 * k) = (((2 * M : ℝ)) ^ k) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2M_rpos.le]
      congr 1; push_cast; ring
    rw [hpow, Real.sqrt_sq (Real.rpow_nonneg h2M_rpos.le _), ← Real.rpow_add h2M_rpos]
    simp

end OMA.P_mo_160844

theorem OMA.solution : type_of% @OMA.S_mo_160844.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L N c ξ hL hN hc
    exact ⟨OMA.P_mo_160844.cft1D_fourierEval1D hL hc ξ,
      OMA.P_mo_160844.dft1D_fourierEval1D hL hN hc ξ,
      OMA.P_mo_160844.dft1D_sub_cft1D hL hN hc ξ⟩
  · intro L N c ξ hL hN hc
    exact ⟨OMA.P_mo_160844.cft2D_fourierEval2D hL hc ξ,
      OMA.P_mo_160844.dft2D_fourierEval2D hL hN hc ξ,
      OMA.P_mo_160844.dft2D_sub_cft2D hL hN hc ξ⟩
  · intro L k c hL hk hc
    exact OMA.P_mo_160844.sobolev_bounds_1D hL hk hc
  · intro L k c hL hk hc
    exact OMA.P_mo_160844.sobolev_bounds_2D hL hk hc
  · intro L k M hL hk hM
    exact OMA.P_mo_160844.sharpness_1D hL hk hM
  · intro L k M hL hk hM
    exact OMA.P_mo_160844.sharpness_2D hL hk hM
