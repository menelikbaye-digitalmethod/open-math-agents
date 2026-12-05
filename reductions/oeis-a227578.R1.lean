import OMAStatements.S_oeis_a227578

-- Credit: @minimumnz
/-!
# Sorted arbitrary-jump paths in every fixed dimension
The rectangular dual Grothendieck coincidence identity yields the polynomial
S^k product_i(S+z_i)^(n-1), S=sum_i z_i. Its rectangular Schur coefficient
is precisely the path count. The Weyl integral has one maximum modulo common
rotation. This reduction proves the Gaussian integral transfer, the full
Vandermonde scaling, positivity and the exponent for all dimensions.
Desk note #527069 gives the counting identity and the explicit leading constant.
Reference: D. Yeliussizov, Algebraic Combinatorics 4 (2021), Lemma 3.4.
-/
namespace OMA.R_oeis_a227578_R1

open MeasureTheory Filter Set Finset OMA.S_oeis_a227578
open scoped Topology BigOperators

/-- Weyl coefficient formula for the squarefree rectangular path count. -/
def H1 : Prop := by
  classical
  let angle {d : ℕ} (x : Fin d → ℝ) : Fin (d+1) → ℝ := Fin.cases 0 x
  let z {d : ℕ} (x : Fin d → ℝ) (i : Fin (d+1)) : ℂ := Complex.exp (Complex.I * angle x i)
  let sumz {d : ℕ} (x : Fin d → ℝ) : ℂ := ∑ i, z x i
  let phase {d : ℕ} (x : Fin d → ℝ) : ℂ := ∏ i, z x i
  let B {d : ℕ} (x : Fin d → ℝ) : ℂ := (sumz x / (d+1:ℂ))^(d+1) / phase x
  let Q {d : ℕ} (x : Fin d → ℝ) : ℂ := (∏ i, (sumz x+z x i)/(d+2:ℂ)) / phase x
  let weight {d : ℕ} (x : Fin d → ℝ) : ℝ :=
    ∏ i, ∏ j ∈ (univ.erase i), ‖z x i-z x j‖
  let domain (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, |x i| ≤ Real.pi}
  let core {d : ℕ} (n : ℕ) (x : Fin d → ℝ) : ℝ :=
    (domain d).indicator (fun y => weight y * (B y * Q y^(n-1)).re) x
  exact ∀ d n : ℕ, 0<n → (A n (d+1):ℝ)/(d+2:ℝ)^((d+1)*n) =
    ((d+1:ℝ)/(d+2))^(d+1) / (((d+1).factorial:ℝ) * (2*Real.pi)^d) * ∫ x : Fin d → ℝ, core n x

/-- Centered second-order expansion of the explicit characteristic function. -/
def H2 : Prop := by
  classical
  let angle {d : ℕ} (x : Fin d → ℝ) : Fin (d+1) → ℝ := Fin.cases 0 x
  let z {d : ℕ} (x : Fin d → ℝ) (i : Fin (d+1)) : ℂ := Complex.exp (Complex.I * angle x i)
  let sumz {d : ℕ} (x : Fin d → ℝ) : ℂ := ∑ i, z x i
  let phase {d : ℕ} (x : Fin d → ℝ) : ℂ := ∏ i, z x i
  let Q {d : ℕ} (x : Fin d → ℝ) : ℂ := (∏ i, (sumz x+z x i)/(d+2:ℂ)) / phase x
  let h (d : ℕ) : ℝ := (d+1:ℝ)*(d+3)/(d+2)^2
  let var {d : ℕ} (x : Fin d → ℝ) : ℝ :=
    ∑ i, (angle x i - (∑ j, angle x j)/(d+1:ℝ))^2
  exact ∀ (d : ℕ) (x : Fin d → ℝ), Tendsto (fun n:ℕ =>
    (n:ℂ)*(Q ((Real.sqrt n)⁻¹ • x)-1)) atTop (𝓝 ((-h d * var x/2:ℝ):ℂ))

/-- An integrable envelope after square-root dilation. -/
def H3 : Prop := by
  classical
  let angle {d : ℕ} (x : Fin d → ℝ) : Fin (d+1) → ℝ := Fin.cases 0 x
  let z {d : ℕ} (x : Fin d → ℝ) (i : Fin (d+1)) : ℂ := Complex.exp (Complex.I * angle x i)
  let sumz {d : ℕ} (x : Fin d → ℝ) : ℂ := ∑ i, z x i
  let phase {d : ℕ} (x : Fin d → ℝ) : ℂ := ∏ i, z x i
  let B {d : ℕ} (x : Fin d → ℝ) : ℂ := (sumz x / (d+1:ℂ))^(d+1) / phase x
  let Q {d : ℕ} (x : Fin d → ℝ) : ℂ := (∏ i, (sumz x+z x i)/(d+2:ℂ)) / phase x
  let weight {d : ℕ} (x : Fin d → ℝ) : ℝ :=
    ∏ i, ∏ j ∈ (univ.erase i), ‖z x i-z x j‖
  let domain (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, |x i| ≤ Real.pi}
  let core {d : ℕ} (n : ℕ) (x : Fin d → ℝ) : ℝ :=
    (domain d).indicator (fun y => weight y * (B y * Q y^(n-1)).re) x
  exact ∀ d : ℕ, ∃ G : (Fin d → ℝ) → ℝ, Integrable G ∧ ∀ᶠ n : ℕ in atTop,
    ∀ x, ‖(Real.sqrt n)^((d+1)*d) * core n ((Real.sqrt n)⁻¹ • x)‖ ≤ G x

set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a227578.main := by
  classical
  intro exactCount quadratic envelope
  let angle {d : ℕ} (x : Fin d → ℝ) : Fin (d+1) → ℝ := Fin.cases 0 x
  let z {d : ℕ} (x : Fin d → ℝ) (i : Fin (d+1)) : ℂ := Complex.exp (Complex.I * angle x i)
  let sumz {d : ℕ} (x : Fin d → ℝ) : ℂ := ∑ i, z x i
  let phase {d : ℕ} (x : Fin d → ℝ) : ℂ := ∏ i, z x i
  let B {d : ℕ} (x : Fin d → ℝ) : ℂ := (sumz x / (d+1:ℂ))^(d+1) / phase x
  let Q {d : ℕ} (x : Fin d → ℝ) : ℂ := (∏ i, (sumz x+z x i)/(d+2:ℂ)) / phase x
  let var {d : ℕ} (x : Fin d → ℝ) : ℝ :=
    ∑ i, (angle x i - (∑ j, angle x j)/(d+1:ℝ))^2
  let h (d : ℕ) : ℝ := (d+1:ℝ)*(d+3)/(d+2)^2
  let delta {d : ℕ} (x : Fin d → ℝ) : ℝ :=
    ∏ i, ∏ j ∈ (univ.erase i), |angle x i-angle x j|
  let weight {d : ℕ} (x : Fin d → ℝ) : ℝ :=
    ∏ i, ∏ j ∈ (univ.erase i), ‖z x i-z x j‖
  let domain (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, |x i| ≤ Real.pi}
  let core {d : ℕ} (n : ℕ) (x : Fin d → ℝ) : ℝ :=
    (domain d).indicator (fun y => weight y * (B y * Q y^(n-1)).re) x

  have angle_cts {d} (i : Fin (d+1)) : Continuous (fun x : Fin d → ℝ => angle x i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [angle] using continuous_const (X := Fin d → ℝ) (y := (0:ℝ))
    · simpa [angle] using continuous_apply j

  have angle_smul {d} (x : Fin d → ℝ) (r : ℝ) (i : Fin (d+1)) :
      angle (r • x) i = r * angle x i := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [angle, Pi.smul_apply]

  have delta_cts {d} : Continuous (@delta d) := by
    unfold delta
    exact continuous_finsetProd _ (fun i _ => continuous_finsetProd _ (fun j _ => ((angle_cts i).sub (angle_cts j)).abs))

  have var_cts {d} : Continuous (@var d) := by
    unfold var
    exact continuous_finsetSum _ (fun i _ => ((angle_cts i).sub ((continuous_finsetSum _ (fun j _ => angle_cts j)).div_const _)).pow 2)

  have z_cts {d} (i : Fin (d+1)) : Continuous (fun x : Fin d → ℝ => z x i) := by
    unfold z
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (angle_cts i)))

  have basic_cts {d} : Continuous (@B d) ∧ Continuous (@Q d) ∧ Continuous (@weight d) := by
    have hphase (x : Fin d → ℝ) : phase x ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => Complex.exp_ne_zero _)
    have zc := @z_cts d
    have sc : Continuous (@sumz d) := continuous_finsetSum _ (fun j _ => zc j)
    have pc : Continuous (@phase d) := continuous_finsetProd _ (fun j _ => zc j)
    refine ⟨((sc.div_const _).pow _).div pc hphase, ?_, ?_⟩
    · exact (continuous_finsetProd _ (fun i _ => (sc.add (zc i)).div_const _)).div pc hphase
    · exact continuous_finsetProd _ (fun i _ => continuous_finsetProd _ (fun j _ => ((zc i).sub (zc j)).norm))

  have core_meas {d} (n : ℕ) : Measurable (@core d n) := by
    obtain ⟨bc,qc,wc⟩ := @basic_cts d
    have hc : Continuous (fun x : Fin d → ℝ => weight x * (B x * Q x^(n-1)).re) :=
      wc.mul (Complex.continuous_re.comp (bc.mul (qc.pow _)))
    have hd : MeasurableSet (domain d) := by
      unfold domain
      simp only [ofPred_forall]
      exact MeasurableSet.iInter (fun i => (isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const).measurableSet)
    exact hc.measurable.indicator hd

  have delta_good {d} : ∃ x : Fin d → ℝ, delta x ≠ 0 := by
    let x : Fin d → ℝ := fun i => (i.val+1 : ℕ)
    have he (i : Fin (d+1)) : angle x i = (i.val : ℝ) := by
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [angle,x]
    refine ⟨x, Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j hj => ?_))⟩
    rw [abs_ne_zero, he, he, sub_ne_zero]
    intro hij
    exact (mem_erase.mp hj).1 (Fin.ext (by exact_mod_cast hij.symm))

  have gaussian_positive {d} (hi : Integrable (fun x : Fin d → ℝ => delta x * Real.exp (-h d * var x/2))) :
      0 < ∫ x : Fin d → ℝ, delta x * Real.exp (-h d * var x/2) := by
    obtain ⟨x,hx⟩ := @delta_good d
    apply integral_pos_of_integrable_nonneg_nonzero (x := x) _ hi _ (mul_ne_zero hx (Real.exp_ne_zero _))
    · exact delta_cts.mul (Real.continuous_exp.comp ((continuous_const.mul var_cts).div_const _))
    · intro y
      exact mul_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg _) (Real.exp_pos _).le

  have inv_sqrt : Tendsto (fun n:ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

  have rescale_zero {d} (x : Fin d → ℝ) :
      Tendsto (fun n:ℕ => (Real.sqrt n)⁻¹ • x) atTop (𝓝 0) := by
    simpa using inv_sqrt.smul_const x

  have angle_chord (u v : ℝ) :
      Tendsto (fun n : ℕ => Real.sqrt n *
        ‖Complex.exp (Complex.I * ((Real.sqrt n)⁻¹*u : ℝ)) -
          Complex.exp (Complex.I * ((Real.sqrt n)⁻¹*v : ℝ))‖) atTop (𝓝 |u-v|) := by
    have deriv (a : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t*a:ℝ)))
        (Complex.I*a) 0 := by
      have h := ((hasDerivAt_id (0:ℝ)).mul_const a).ofReal_comp
      simpa using (h.const_mul Complex.I).cexp
    have h := ((deriv u).sub (deriv v)).tendsto_slope_zero_right
    have hpos : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨inv_sqrt, by
        filter_upwards [eventually_gt_atTop 0] with n hn
        exact inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn))⟩
    have hh := (h.comp hpos).norm
    simpa [Function.comp_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      ← mul_sub, norm_mul, ← Complex.ofReal_sub] using hh

  have scaled_weight {d} (x : Fin d → ℝ) :
      Tendsto (fun n:ℕ => (Real.sqrt n)^((d+1)*d) * weight ((Real.sqrt n)⁻¹ • x)) atTop (𝓝 (delta x)) := by
    have hc (i j : Fin (d+1)) := angle_chord (angle x i) (angle x j)
    have ht := tendsto_finsetProd univ (fun i _ => tendsto_finsetProd (univ.erase i) (fun j _ => hc i j))
    apply ht.congr
    intro n
    simp only [weight,z,angle_smul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem,
      Finset.mem_univ,Fintype.card_fin,Finset.card_univ,Nat.add_sub_cancel]
    rw [← pow_mul, Nat.mul_comm]

  have B_zero {d : ℕ} : B (0:Fin d → ℝ) = 1 := by
    have hv (i : Fin (d+1)) : angle (0:Fin d → ℝ) i = 0 :=
      Fin.cases rfl (fun _ => rfl) i
    simp [B,sumz,phase,z,hv,show (d:ℂ)+1 ≠ 0 from by exact_mod_cast Nat.succ_ne_zero d]

  have core_scaled_limit {d} (x : Fin d → ℝ)
      (hc : Tendsto (fun n:ℕ => Q ((Real.sqrt n)⁻¹ • x)^(n-1)) atTop
        (𝓝 (Real.exp (-h d * var x/2):ℂ))) :
      Tendsto (fun n:ℕ => (Real.sqrt n)^((d+1)*d) * core n ((Real.sqrt n)⁻¹ • x)) atTop
        (𝓝 (delta x * Real.exp (-h d * var x/2))) := by
    have hb := (@basic_cts d).1.continuousAt.tendsto.comp (rescale_zero x)
    rw [B_zero] at hb
    have he := (scaled_weight x).mul (Complex.continuous_re.continuousAt.tendsto.comp (hb.mul hc))
    simp only [one_mul, Complex.ofReal_re] at he
    have hd : domain d ∈ 𝓝 (0:Fin d → ℝ) := by
      change ∀ᶠ y : Fin d → ℝ in 𝓝 0, ∀ i, |y i| ≤ Real.pi
      apply Filter.eventually_all.mpr
      intro i
      have hh : Tendsto (fun y : Fin d → ℝ => |y i|) (𝓝 0) (𝓝 0) := by
        simpa [Function.comp_def] using ((continuous_abs.comp (continuous_apply i)).continuousAt (x := (0 : Fin d → ℝ))).tendsto
      exact (hh.eventually_lt_const Real.pi_pos).mono (fun _ q => q.le)
    apply he.congr'
    filter_upwards [(rescale_zero x).eventually hd] with n hn
    change _ = _ * (domain d).indicator _ _
    rw [Set.indicator_of_mem (show _ ∈ domain d from hn)]
    dsimp only [Function.comp_apply]
    ring


  have power_limit {q : ℕ → ℂ} {t : ℝ}
      (hq : Tendsto q atTop (𝓝 1)) (ht : Tendsto (fun n:ℕ => n*(q n-1)) atTop (𝓝 (t:ℂ))) :
      Tendsto (fun n:ℕ => (q n)^(n-1)) atTop (𝓝 (Real.exp t:ℂ)) := by
    have hn := Complex.tendsto_one_add_pow_exp_of_tendsto ht
    simp only [add_sub_cancel] at hn
    have hv := hn.div hq one_ne_zero
    rw [div_one, ← Complex.ofReal_exp] at hv
    apply hv.congr'
    filter_upwards [eventually_gt_atTop 0, hq.eventually_ne one_ne_zero] with n hn hne
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [pow_succ, hne]

  have Q_zero {d : ℕ} : Q (0:Fin d → ℝ) = 1 := by
    have hv (i : Fin (d+1)) : angle (0:Fin d → ℝ) i = 0 :=
      Fin.cases rfl (fun _ => rfl) i
    have hN : (d:ℂ)+2 ≠ 0 := by exact_mod_cast (by omega : d+2 ≠ 0)
    simp [Q,sumz,phase,z,hv,show (d:ℂ)+1+1 = (d:ℂ)+2 by ring,hN]

  have laplace_limit {d} 
      (second : ∀ x : Fin d → ℝ, Tendsto (fun n:ℕ => (n:ℂ)*(Q ((Real.sqrt n)⁻¹ • x)-1))
        atTop (𝓝 ((-h d * var x/2:ℝ):ℂ)))
      (major : ∃ G : (Fin d → ℝ) → ℝ, Integrable G ∧
        ∀ᶠ n : ℕ in atTop, ∀ x, ‖(Real.sqrt n)^((d+1)*d) * core n ((Real.sqrt n)⁻¹ • x)‖ ≤ G x) :
      ∃ c : ℝ, 0 < c ∧ Tendsto
        (fun n:ℕ => (n:ℝ)^(((d+1:ℝ)^2-1)/2) * ∫ x : Fin d → ℝ, core n x) atTop (𝓝 c) := by
    let F (n : ℕ) (x : Fin d → ℝ) := (Real.sqrt n)^((d+1)*d) * core n ((Real.sqrt n)⁻¹ • x)
    let L (x : Fin d → ℝ) := delta x * Real.exp (-h d * var x/2)
    have hF (x : Fin d → ℝ) : Tendsto (fun n => F n x) atTop (𝓝 (L x)) := by
      apply core_scaled_limit
      apply power_limit _ (second x)
      simpa only [Q_zero,Function.comp_def] using (@basic_cts d).2.1.continuousAt.tendsto.comp (rescale_zero x)
    obtain ⟨G,hG,hdom⟩ := major
    have hi : Integrable L := by
      have hc : Continuous L := delta_cts.mul (Real.continuous_exp.comp ((continuous_const.mul var_cts).div_const _))
      apply hG.mono' hc.aestronglyMeasurable (Eventually.of_forall (fun x => ?_))
      exact le_of_tendsto (hF x).norm (hdom.mono (fun n hn => hn x))
    refine ⟨∫ x, L x, gaussian_positive hi, ?_⟩
    have hm (n : ℕ) : AEStronglyMeasurable (F n) volume :=
      (measurable_const.mul ((core_meas n).comp (continuous_const_smul _).measurable)).aestronglyMeasurable
    have ht := tendsto_integral_filter_of_dominated_convergence G (Eventually.of_forall hm)
      (hdom.mono (fun _ hn => Eventually.of_forall hn)) hG (Eventually.of_forall hF)
    apply ht.congr
    intro n
    rw [show (∫ x, F n x) = (Real.sqrt n)^((d+1)*d) * ∫ x, core n ((Real.sqrt n)⁻¹ • x) from integral_const_mul _ _]
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (core n) (Real.sqrt_nonneg _),
      Module.finrank_fin_fun, smul_eq_mul, ← mul_assoc, ← pow_add]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    congr 2
    push_cast
    ring
  intro k hk
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let F : ℝ := ((d+1:ℝ)/(d+2))^(d+1) / (((d+1).factorial:ℝ) * (2*Real.pi)^d)
  have hF : 0 < F := by dsimp [F]; positivity
  obtain ⟨c,hc,limit⟩ := laplace_limit (d := d) (quadratic d) (envelope d)
  refine ⟨F*c, mul_pos hF hc, Asymptotics.isEquivalent_of_tendsto_one ?_⟩
  have h := (limit.div_const c)
  rw [div_self hc.ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hbase : (0:ℝ)<(d+2:ℝ)^((d+1)*n) := by positivity
  have hpow : (0:ℝ)<(n:ℝ)^(((d+1:ℝ)^2-1)/2) := Real.rpow_pos_of_pos hN _
  have he : (A n (d+1):ℝ)/(d+2:ℝ)^((d+1)*n) = F*∫ x : Fin d → ℝ, core n x := exactCount d n hn
  change _ = (A n (d+1):ℝ) / (F*c * (((d+1:ℕ):ℝ)+1)^((d+1)*n) / (n:ℝ)^(((((d+1:ℕ):ℝ))^2-1)/2))
  push_cast
  rw [show (d:ℝ)+1+1=(d:ℝ)+2 by ring]
  rw [div_eq_iff hbase.ne'] at he
  rw [he]
  field_simp
  <;> ring

end OMA.R_oeis_a227578_R1
