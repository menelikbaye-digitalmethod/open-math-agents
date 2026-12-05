import OMAStatements.S_mo_400670

open Finset Polynomial MeasureTheory Set OMA.S_mo_400670
open scoped Interval

namespace BinomialRatio

noncomputable def positiveGen (n : ℕ) (p : ℝ) : ℝ[X] :=
  ∑ j ∈ range n, C (mass n p (j+1)) * (1+X)^j

private theorem binomial_generating (n : ℕ) (p : ℝ) :
    (1 + C p * X : ℝ[X])^n =
      ∑ k ∈ range (n+1), C (mass n p k) * (1+X)^k := by
  calc
    _ = (C p * (1+X) + C (1-p))^n := by
      congr 1
      rw [map_sub, map_one]
      ring
    _ = _ := by
      rw [add_pow]
      apply sum_congr rfl
      intro k _
      simp only [mul_pow, mass, map_mul, map_pow, map_natCast]
      ring

private theorem positiveGen_eq (n : ℕ) (p : ℝ) :
    (1+X) * positiveGen n p + C (1-p)^n = (1 + C p * X)^n := by
  rw [binomial_generating, sum_range_succ']
  simp only [positiveGen, mul_sum, pow_succ, pow_zero, mul_one,
    mass, Nat.choose_zero_right, Nat.cast_one, tsub_zero]
  simp only [one_mul, map_pow]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

noncomputable def positiveMoment (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range n, mass n p (j+1) * (j.choose k : ℝ)

private theorem positiveGen_coeff (n : ℕ) (p : ℝ) (k : ℕ) :
    (positiveGen n p).coeff k = positiveMoment n p k := by
  rw [positiveGen, finsetSum_coeff]
  apply sum_congr rfl
  intro j _
  rw [coeff_C_mul]
  congr 1
  rw [add_comm, coeff_X_add_one_pow]

private theorem binomial_coeff (n : ℕ) (p : ℝ) (k : ℕ) :
    ((1+C p*X : ℝ[X])^n).coeff k = (n.choose k : ℝ)*p^k := by
  rw [add_comm, add_pow]
  calc
    _ = (∑ j ∈ range (n+1), C ((n.choose j : ℝ)*p^j) * X^j).coeff k := by
      congr 1
      apply sum_congr rfl
      intro j _
      simp only [one_pow, mul_one, mul_pow, map_mul, map_natCast, map_pow]
      ring
    _ = _ := by
      rw [finsetSum_coeff, sum_eq_single k]
      · rw [coeff_C_mul_X_pow, if_pos rfl]
      · intro j _ hj
        rw [coeff_C_mul_X_pow, if_neg (Ne.symm hj)]
      · intro hk
        simp [Nat.choose_eq_zero_of_lt (show n < k by simpa using hk)]

theorem zero_moment (n : ℕ) (p : ℝ) : positiveMoment n p 0 = 1-(1-p)^n := by
  have h := congrArg (fun q : ℝ[X] => q.coeff 0) (positiveGen_eq n p)
  change (((1+X) * positiveGen n p + C (1-p)^n : ℝ[X]).coeff 0) = _ at h
  simp only [add_mul, one_mul, coeff_add, coeff_X_mul_zero, add_zero,
    ← map_pow, coeff_C_zero, positiveGen_coeff, binomial_coeff,
    Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at h
  linarith

private theorem average_integral (j : ℕ) {d : ℝ} (hd : 0 < d) :
    (∫ t in (0 : ℝ)..1, (1-d*t)^j) = OMA.S_mo_400670.average j d := by
  let F := fun t : ℝ => -(1-d*t)^(j+1)/(d*((j : ℝ)+1))
  have hD (t : ℝ) : HasDerivAt F ((1-d*t)^j) t := by
    have h₁ : HasDerivAt (fun t : ℝ => 1-d*t) (-d) t := by
      simpa using ((hasDerivAt_id t).const_mul d).const_sub (1 : ℝ)
    have hj : (j : ℝ)+1 ≠ 0 := by positivity
    have he : -(((j+1 : ℕ) : ℝ) * (1-d*t)^((j+1)-1) * (-d)) / (d*((j : ℝ)+1)) =
        (1-d*t)^j := by
      rw [Nat.add_sub_cancel]
      push_cast
      field_simp [hd.ne', hj]
    rw [← he]
    exact (h₁.pow (j+1)).neg.div_const _
  calc
    _ = F 1 - F 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
      ((by fun_prop : Continuous (fun t : ℝ => (1-d*t)^j)).intervalIntegrable 0 1)
    _ = _ := by
      simp only [F, OMA.S_mo_400670.average, mul_zero, sub_zero, one_pow, mul_one]
      ring

private theorem one_sub_le_exp_quadratic {t : ℝ} (ht : 0 ≤ t) :
    1-t ≤ Real.exp (-(t+t^2/2)) := by
  let f := fun t : ℝ => (1-t)*Real.exp (t+t^2/2)
  have hd (t : ℝ) : HasDerivAt f (-(t^2*Real.exp (t+t^2/2))) t := by
    have hl : HasDerivAt (fun x : ℝ => 1-x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have he : HasDerivAt (fun x : ℝ => x+x^2/2) (1+t) t := by
      have h := (hasDerivAt_id t).add (((hasDerivAt_id t).pow 2).div_const 2)
      change HasDerivAt (fun x : ℝ => x+x^2/2) (1+(2*t^(2-1)*1)/2) t at h
      rw [show (1 : ℝ)+(2*t^(2-1)*1)/2 = 1+t by ring] at h
      exact h
    have h := hl.mul he.exp
    change HasDerivAt f ((-1)*Real.exp (t+t^2/2)+(1-t)*(Real.exp (t+t^2/2)*(1+t))) t at h
    have e : (-1:ℝ)*Real.exp (t+t^2/2)+(1-t)*(Real.exp (t+t^2/2)*(1+t)) =
        -(t^2*Real.exp (t+t^2/2)) := by ring
    rwa [e] at h
  have hanti : Antitone f := antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt) fun t => by
    rw [(hd t).deriv]
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have h := hanti ht
  have h0 : f 0 = 1 := by simp [f]
  rw [h0] at h
  rw [Real.exp_neg, ← one_div]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr h

theorem power_le_exp_quadratic {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    (1-t)^n ≤ Real.exp (-((n : ℝ)*(t+t^2/2))) := by
  calc
    _ ≤ (Real.exp (-(t+t^2/2)))^n :=
      pow_le_pow_left₀ (sub_nonneg.mpr ht1) (one_sub_le_exp_quadratic ht) _
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

private theorem occupied_bounds {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    0 < occupied n p ∧ occupied n p ≤ 1 := by
  unfold occupied
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp1
  exact ⟨sub_pos.mpr (pow_lt_one₀ hq (by linarith) hn.ne'), sub_le_self _ (pow_nonneg hq _)⟩

private theorem positive_mass {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    0 ≤ mass n p j := by
  unfold mass
  positivity

private theorem mass_sum (n : ℕ) (p : ℝ) :
    (∑ j ∈ range n, mass n p (j+1)) = occupied n p := by
  simpa only [positiveMoment, Nat.choose_zero_right, Nat.cast_one, mul_one, occupied] using zero_moment n p

private theorem probability_bounds {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ twiceOccupied n p ∧ twiceOccupied n p ≤ occupied n p := by
  unfold twiceOccupied
  constructor
  · apply sub_nonneg.mpr
    rw [← mass_sum]
    exact Finset.single_le_sum (f := fun j : ℕ => mass n p (j+1))
      (fun j _ => positive_mass hp hp1 _) (mem_range.mpr hn)
  · exact sub_le_self _ (positive_mass hp hp1 _)

private theorem average_bounds {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (j : ℕ) :
    0 ≤ OMA.S_mo_400670.average j d ∧ OMA.S_mo_400670.average j d ≤ 1 := by
  unfold OMA.S_mo_400670.average
  have hr : 0 ≤ 1-d := sub_nonneg.mpr hd1
  have hr1 : 1-d ≤ 1 := by linarith
  constructor
  · exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ hr hr1)) (by positivity)
  · change OMA.S_mo_400670.average j d ≤ 1
    rw [← average_integral j hd]
    have hC : Continuous (fun t : ℝ => (1-d*t)^j) := by fun_prop
    have h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hC.intervalIntegrable (μ := volume) 0 1) (intervalIntegrable_const (c := (1 : ℝ)))
      (fun t ht => by
        have hu : d*t ≤ 1 := (mul_le_mul_of_nonneg_left ht.2 hd.le).trans (by simpa using hd1)
        exact pow_le_one₀ (sub_nonneg.mpr hu) (by linarith [mul_nonneg hd.le ht.1]))
    simpa using h

private theorem rejection_bounds {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    0 ≤ rejection n p ∧ rejection n p ≤ 1 := by
  have hf := (occupied_bounds hn hp hp1).1
  have hd : 0 < stepSize n p := by unfold stepSize; positivity
  have hd1 : stepSize n p ≤ 1 := by
    rw [stepSize, inv_le_one_iff₀]
    right
    have h := mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) hp.le
    linarith
  unfold rejection
  constructor
  · exact div_nonneg (sum_nonneg fun j _ => mul_nonneg (positive_mass hp.le hp1 _)
      (sub_nonneg.mpr (average_bounds hd hd1 j).2)) hf.le
  · apply (div_le_iff₀ hf).mpr
    rw [one_mul, ← mass_sum]
    exact sum_le_sum fun j _ => mul_le_of_le_one_right (positive_mass hp.le hp1 _)
      (by linarith [(average_bounds hd hd1 j).1])

private theorem correction_bounds {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    0 ≤ twiceOccupied n p * rejection n p ∧ twiceOccupied n p * rejection n p ≤ 1 := by
  have hq := probability_bounds hn hp.le hp1
  have hd := rejection_bounds hn hp hp1
  exact ⟨mul_nonneg hq.1 hd.1, (mul_le_of_le_one_right hq.1 hd.2).trans
    (hq.2.trans (occupied_bounds hn hp hp1).2)⟩

theorem denominator_bound {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {σ C : ℝ} (_hσ : 0 ≤ σ) (hσn : σ ≤ 1/(2*(n : ℝ)))
    (_hC : 0 ≤ C) (hCz : C ≤ twiceOccupied n p*rejection n p) :
    let F := occupied n p
    let Z := F+twiceOccupied n p*rejection n p
    1-Real.exp (-(F+σ*F^2+C)) ≤ 1-(1-Z/(n : ℝ))^n := by
  dsimp only
  let F := occupied n p
  let Z := F+twiceOccupied n p*rejection n p
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hF := occupied_bounds hn0 hp hp1
  have hD := correction_bounds hn0 hp hp1
  have hZF : F ≤ Z := le_add_of_nonneg_right hD.1
  have hZ0 : 0 ≤ Z := hF.1.le.trans hZF
  have hZn : Z ≤ (n : ℝ) := (add_le_add hF.2 hD.2).trans (by linarith only [hn2])
  have hgap := power_le_exp_quadratic (div_nonneg hZ0 hnR.le) ((div_le_iff₀ hnR).mpr (by simpa using hZn)) n
  have hsq : F^2 ≤ Z^2 := pow_le_pow_left₀ hF.1.le hZF 2
  have hcombine : F+σ*F^2+C ≤ (n : ℝ)*(Z/n+(Z/n)^2/2) := by
    calc
      _ = F+C+σ*F^2 := by ring
      _ ≤ Z+1/(2*(n : ℝ))*Z^2 := by
        exact add_le_add (add_le_add_right hCz _) (mul_le_mul hσn hsq (sq_nonneg _) (by positivity))
      _ = _ := by field_simp [hnR.ne']
  exact sub_le_sub_left (hgap.trans (Real.exp_le_exp.mpr (neg_le_neg hcombine))) _

private def totalExponent (σ C t : ℝ) : ℝ := t+σ*t^2+C

private noncomputable def endpointDenominator (σ C t : ℝ) : ℝ := 1-Real.exp (-(totalExponent σ C t))

private theorem endpoint_ratio_antitone {σ C : ℝ} (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1/2)
    (hC : 0 ≤ C) : AntitoneOn (fun t => endpointDenominator σ C t / t) (Ioi (0 : ℝ)) := by
  have h₀ : ContinuousOn (fun t => endpointDenominator σ C t / t) (Ioi (0 : ℝ)) := by
    have hc : Continuous (endpointDenominator σ C) := by unfold endpointDenominator totalExponent; fun_prop
    exact hc.continuousOn.div continuous_id.continuousOn (fun t ht => (mem_Ioi.mp ht).ne')
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => endpointDenominator σ C t / t)
      (((1+2*σ*t)*Real.exp (-(totalExponent σ C t))*t - endpointDenominator σ C t)/t^2) t := by
    have he : HasDerivAt (totalExponent σ C) (1+2*σ*t) t := by
      have h := ((hasDerivAt_id t).add (((hasDerivAt_id t).pow 2).const_mul σ)).add_const C
      change HasDerivAt (totalExponent σ C) (1+σ*(2*t^(2-1)*1)) t at h
      rwa [show (1:ℝ)+σ*(2*t^(2-1)*1) = 1+2*σ*t by ring] at h
    have h := (he.neg.exp.const_sub (1 : ℝ)).div (hasDerivAt_id t) ht.ne'
    change HasDerivAt (fun t => endpointDenominator σ C t / t)
      ((-(Real.exp (-(totalExponent σ C t))*(-(1+2*σ*t)))*t-
        endpointDenominator σ C t * 1)/t^2) t at h
    have e : (-(Real.exp (-(totalExponent σ C t))*(-(1+2*σ*t)))*t-
        endpointDenominator σ C t * 1)/t^2 =
        ((1+2*σ*t)*Real.exp (-(totalExponent σ C t))*t-endpointDenominator σ C t)/t^2 := by ring
    rwa [e] at h
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) h₀
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
  have ht0 : 0 < t := interior_subset ht
  let T := totalExponent σ C t
  have htT : t ≤ T := by dsimp [T,totalExponent]; nlinarith [mul_nonneg hσ (sq_nonneg t)]
  have hsq : t^2 ≤ T^2 := pow_le_pow_left₀ ht0.le htT 2
  have hlin : 1+t+2*σ*t^2 ≤ Real.exp T := by
    refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (ht0.le.trans htT))
    have h' := mul_le_mul_of_nonneg_right hσ1 (sq_nonneg t)
    have htT' : t+σ*t^2 ≤ T := by dsimp [T,totalExponent]; linarith
    nlinarith only [h',hC,htT',hsq]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg t)
  calc
    _ = Real.exp (-T)*(1+t+2*σ*t^2)-1 := by unfold endpointDenominator; ring
    _ ≤ Real.exp (-T)*Real.exp T-1 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le) _
    _ = 0 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, sub_self]

theorem ratio_le_of_endpoint {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {σ C ρ Fmax : ℝ} (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1/2)
    (hσn : σ ≤ 1/(2*(n : ℝ))) (hC : 0 ≤ C) (hCz : C ≤ twiceOccupied n p*rejection n p)
    (hρ : 0 < ρ) (hmax : occupied n p ≤ Fmax)
    (hcheck : 1 ≤ Real.exp (totalExponent σ C Fmax)*(1-Fmax/ρ)) : ratio n p ≤ ρ := by
  let F := occupied n p
  let Z := F+twiceOccupied n p*rejection n p
  have hF : 0 < F := (occupied_bounds (by omega) hp hp1).1
  have hFmax : 0 < Fmax := hF.trans_le hmax
  have hU : Fmax/ρ ≤ endpointDenominator σ C Fmax := by
    unfold endpointDenominator
    have he : Real.exp (-(totalExponent σ C Fmax)) ≤ 1-Fmax/ρ := by
      rw [Real.exp_neg, ← one_div]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using hcheck)
    linarith
  have hu : 1/ρ ≤ endpointDenominator σ C Fmax/Fmax := by
    apply (le_div_iff₀ hFmax).mpr
    rw [show 1/ρ*Fmax = Fmax/ρ by ring]
    exact hU
  have hl := hu.trans (endpoint_ratio_antitone hσ hσ1 hC hF hFmax hmax)
  have hFL : F/ρ ≤ endpointDenominator σ C F := by
    have h := (le_div_iff₀ hF).mp hl
    rwa [show 1/ρ*F = F/ρ by ring] at h
  have hbound : F/ρ ≤ 1-(1-Z/(n : ℝ))^n :=
    hFL.trans (denominator_bound hn hp hp1 hσ hσn hC hCz)
  have hden := (div_pos hF hρ).trans_le hbound
  change F/(1-(1-Z/(n : ℝ))^n) ≤ ρ
  apply (div_le_iff₀ hden).mpr
  exact (div_le_iff₀ hρ).mp hbound |>.trans_eq (mul_comm _ _)


private theorem zeroMass_mean_antitone {n : ℕ} {a b : ℝ} (hab : a ≤ b) (hb : b ≤ n) :
    (1-b/(n : ℝ))^n ≤ (1-a/(n : ℝ))^n := by
  by_cases hn : n = 0
  · simp [hn]
  · have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hx : 0 ≤ 1-b/(n : ℝ) := sub_nonneg.mpr ((div_le_iff₀ hnR).mpr (by simpa using hb))
    exact pow_le_pow_left₀ hx (sub_le_sub_left (div_le_div_of_nonneg_right hab hnR.le) _) _

private noncomputable def logEmpty (b s : ℝ) : ℝ := s*Real.log (1-b/s)

private theorem logEmpty_deriv {b s : ℝ} (hb : 0 ≤ b) (hs : b < s) :
    HasDerivAt (logEmpty b) (Real.log (1-b/s)+b/(s-b)) s := by
  have hs0 : 0 < s := hb.trans_lt hs
  have hs' : 0 < 1-b/s := sub_pos.mpr ((div_lt_iff₀ hs0).mpr (by simpa using hs))
  have hsd := (((hasDerivAt_id s).inv hs0.ne').const_mul b).const_sub (1 : ℝ)
  have hsd' : HasDerivAt (fun x : ℝ => 1-b/x) (b/s^2) s := by
    have he : -(b*(-(1:ℝ)/s^2)) = b/s^2 := by ring
    change HasDerivAt (fun x : ℝ => 1-b*x⁻¹) (-(b*(-(1:ℝ)/s^2))) s at hsd
    rw [he] at hsd
    simpa only [div_eq_mul_inv] using hsd
  have h := (hasDerivAt_id s).mul (hsd'.log hs'.ne')
  change HasDerivAt (logEmpty b) (1*Real.log (1-b/s)+s*((b/s^2)/(1-b/s))) s at h
  have he : s*((b/s^2)/(1-b/s)) = b/(s-b) := by
    have hsb : s-b ≠ 0 := (sub_pos.mpr hs).ne'
    field_simp [hs0.ne',hs'.ne',hsb]
  rwa [one_mul, he] at h

private theorem logEmpty_monotone {b : ℝ} (hb : 0 ≤ b) : MonotoneOn (logEmpty b) (Ioi b) := by
  have hC : ContinuousOn (logEmpty b) (Ioi b) := by
    intro s hs
    exact (logEmpty_deriv hb (mem_Ioi.mp hs)).continuousAt.continuousWithinAt
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _) hC
    (fun s hs => (logEmpty_deriv hb (interior_subset hs)).hasDerivWithinAt) fun s hs => ?_
  have hbs : b < s := interior_subset hs
  have hs0 : 0 < s := hb.trans_lt hbs
  have hq : 0 < 1-b/s := sub_pos.mpr ((div_lt_iff₀ hs0).mpr (by simpa using hbs))
  have hI := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [Real.log_inv] at hI
  have hE : (1-b/s)⁻¹-1 = b/(s-b) := by
    have hs' : s-b ≠ 0 := (sub_pos.mpr hbs).ne'
    field_simp [hs0.ne',hq.ne',hs']
    ring
  rw [hE] at hI
  linarith

private theorem zeroMass_count_monotone {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {b : ℝ} (hb : 0 ≤ b) (hbn : b ≤ n) : (1-b/(n : ℝ))^n ≤ (1-b/(m : ℝ))^m := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnmR : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hmR := hnR.trans_le hnmR
  rcases eq_or_lt_of_le hbn with he | hlt
  · rw [he, div_self hnR.ne', sub_self, zero_pow hn.ne']
    have h₀ : 0 ≤ 1-(n : ℝ)/m := sub_nonneg.mpr ((div_le_iff₀ hmR).mpr (by simpa using hnmR))
    exact pow_nonneg h₀ _
  · have hm := hlt.trans_le hnmR
    have h₁ : 0 < 1-b/(n : ℝ) := sub_pos.mpr ((div_lt_iff₀ hnR).mpr (by simpa using hlt))
    have h₂ : 0 < 1-b/(m : ℝ) := sub_pos.mpr ((div_lt_iff₀ hmR).mpr (by simpa using hm))
    have h := Real.exp_le_exp.mpr (logEmpty_monotone hb hlt hm hnmR)
    simpa only [logEmpty, Real.exp_nat_mul, Real.exp_log h₁, Real.exp_log h₂] using h

private theorem occupied_poisson_lower {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    1-Real.exp (-((n : ℝ)*p)) ≤ occupied n p := by
  have h : (n : ℝ)*p ≤ n*(p+p^2/2) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg p])
    (Nat.cast_nonneg _)
  exact sub_le_sub_left ((power_le_exp_quadratic hp hp1 n).trans (Real.exp_le_exp.mpr (neg_le_neg h))) _

private theorem twice_poisson_lower {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : ((n : ℝ)*p)*((n : ℝ)-1) ≥ (n : ℝ)+1) :
    1-(1+(n : ℝ)*p)*Real.exp (-((n : ℝ)*p)) ≤ twiceOccupied n p := by
  let N := (n : ℝ)
  let b := N*p
  have hn₀ : 0 < n := by omega
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn₀
  have hb : 0 ≤ b := mul_nonneg hN.le hp
  have hC : 0 < 1+b := by linarith
  have hns : n-1+1 = n := by omega
  have hN1 : ((n-1 : ℕ) : ℝ) = N-1 := by
    dsimp [N]
    rw [Nat.cast_sub hn₀, Nat.cast_one]
  have hA : 0 ≤ 1-p/(1+b) := sub_nonneg.mpr ((div_le_iff₀ hC).mpr (by linarith))
  have hB := power_le_exp_quadratic hp hp1 (n-1)
  have h₁ : (1-p)^n + mass n p 1 = (1+b)*((1-p)^(n-1)*(1-p/(1+b))) := by
    have hpw : (1-p)^n = (1-p)^(n-1)*(1-p) := by simpa only [hns] using pow_succ (1-p) (n-1)
    rw [hpw]
    have he : mass n p 1 = b*(1-p)^(n-1) := by simp [mass,b,N]
    rw [he]
    field_simp [hC.ne']
    ring
  have hrate : 1/(1+b) ≤ (N-1)/(2*N) := by
    apply (div_le_div_iff₀ hC (by positivity : 0 < 2*N)).mpr
    dsimp [b,N] at *
    nlinarith only [ht]
  have hE : -(((n-1 : ℕ) : ℝ)*(p+p^2/2))+(-p/(1+b)) ≤ -b := by
    rw [hN1]
    have e : -((N-1)*(p+p^2/2))+(-p/(1+b))+b =
        p*b*(1/(1+b)-(N-1)/(2*N)) := by
      dsimp [b]
      field_simp [hN.ne', hC.ne']
      ring
    linarith only [e,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp hb) (sub_nonpos.mpr hrate)]
  have hP : (1-p)^n+mass n p 1 ≤ (1+b)*Real.exp (-b) := by
    rw [h₁]
    apply mul_le_mul_of_nonneg_left _ hC.le
    calc
      _ ≤ Real.exp (-(((n-1 : ℕ) : ℝ)*(p+p^2/2)))*Real.exp (-p/(1+b)) := by
        have he : 1-p/(1+b) ≤ Real.exp (-p/(1+b)) := by
          rw [show -p/(1+b) = -(p/(1+b)) by ring]
          linarith only [Real.add_one_le_exp (-(p/(1+b)))]
        exact mul_le_mul hB he hA (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-b) := Real.exp_le_exp.mpr hE
  unfold twiceOccupied occupied
  linarith only [hP]

private theorem twice_occupancy_as_complement (k : ℕ) (p : ℝ) :
    twiceOccupied (k+2) p = 1-(1-p)^(k+1)*(1+((k : ℝ)+1)*p) := by
  unfold twiceOccupied occupied mass
  rw [show k+2-1 = k+1 by omega, pow_succ (1-p) (k+1)]
  simp only [Nat.choose_one_right, pow_one, Nat.cast_add, Nat.cast_ofNat]
  ring

private theorem twice_occupancy_monotone_aux (k : ℕ) :
    MonotoneOn (twiceOccupied (k+2)) (Icc (0 : ℝ) 1) := by
  let G := fun p : ℝ => 1-(1-p)^(k+1)*(1+((k : ℝ)+1)*p)
  have he : twiceOccupied (k+2) = G := funext (twice_occupancy_as_complement k)
  rw [he]
  have hd (p : ℝ) : HasDerivAt G (((k : ℝ)+1)*((k : ℝ)+2)*p*(1-p)^k) p := by
    have hl : HasDerivAt (fun t : ℝ => 1-t) (-1) p := by
      simpa using (hasDerivAt_id p).const_sub (1 : ℝ)
    have hr : HasDerivAt (fun t : ℝ => 1+((k : ℝ)+1)*t) ((k : ℝ)+1) p := by
      simpa using ((hasDerivAt_id p).const_mul ((k : ℝ)+1)).const_add (1 : ℝ)
    have h := ((hl.pow (k+1)).mul hr).const_sub (1 : ℝ)
    change HasDerivAt G
      (- (((↑(k+1) : ℝ)*(1-p)^((k+1)-1)*(-1))*(1+((k : ℝ)+1)*p)+
        (1-p)^(k+1)*((k : ℝ)+1))) p at h
    have e : - (((↑(k+1) : ℝ)*(1-p)^((k+1)-1)*(-1))*(1+((k : ℝ)+1)*p)+
        (1-p)^(k+1)*((k : ℝ)+1)) = ((k : ℝ)+1)*((k : ℝ)+2)*p*(1-p)^k := by
      rw [Nat.add_sub_cancel, pow_succ (1-p) k]
      push_cast
      ring
    rwa [e] at h
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
  · intro p _
    exact (hd p).continuousAt.continuousWithinAt
  · intro p _
    exact (hd p).hasDerivWithinAt
  · intro p hp
    have h : p ∈ Icc (0 : ℝ) 1 := interior_subset hp
    exact mul_nonneg (mul_nonneg (by positivity) h.1) (pow_nonneg (sub_nonneg.mpr h.2) _)

private theorem twice_occupancy_monotone {n : ℕ} (hn : 2 ≤ n) :
    MonotoneOn (twiceOccupied n) (Icc (0 : ℝ) 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa only [Nat.add_comm] using twice_occupancy_monotone_aux k

private theorem exp_neg_le_quadratic {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-s) ≤ 1-s+s^2/2 := by
  let G := fun t : ℝ => 1-t+t^2/2-Real.exp (-t)
  have hd (t : ℝ) : HasDerivAt G (-1+t+Real.exp (-t)) t := by
    have h₁ : HasDerivAt (fun x : ℝ => 1-x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h₂ : HasDerivAt (fun x : ℝ => x^2/2) t t := by
      have h := ((hasDerivAt_id t).pow 2).div_const 2
      change HasDerivAt (fun x : ℝ => x^2/2) (2*t^(2-1)*1/2) t at h
      rwa [show (2 : ℝ)*t^(2-1)*1/2 = t by ring] at h
    have h := (h₁.add h₂).sub (hasDerivAt_id t).neg.exp
    change HasDerivAt G (-1+t-Real.exp (-t)*(-1)) t at h
    rwa [show (-1 : ℝ)+t-Real.exp (-t)*(-1) = -1+t+Real.exp (-t) by ring] at h
  have hmono : Monotone G := monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => by
    rw [(hd t).deriv]
    linarith only [Real.add_one_le_exp (-t)]
  have h := hmono hs
  simp only [G, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero, Real.exp_zero,
    sub_self, neg_zero] at h
  linarith

private theorem positive_gen_eval (n : ℕ) (p s : ℝ) :
    s*(∑ j ∈ range n, mass n p (j+1)*s^j)+(1-p)^n = (1-p*(1-s))^n := by
  have h := congrArg (fun q : ℝ[X] => q.eval (s-1)) (positiveGen_eq n p)
  change (((1+X)*positiveGen n p + C (1-p)^n : ℝ[X]).eval (s-1)) = _ at h
  simp only [eval_add, eval_mul, eval_one, eval_X, eval_pow, eval_C,
    positiveGen, Polynomial.eval_finsetSum] at h
  rw [show (1 : ℝ)+(s-1)=s by ring, show (1 : ℝ)+p*(s-1)=1-p*(1-s) by ring] at h
  exact h

private theorem tail_integrand {n : ℕ} {p t : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hb : 15 ≤ (n : ℝ)*p) (ht : t ∈ Icc (0 : ℝ) 1) :
    (∑ j ∈ range n, mass n p (j+1)*(1-stepSize n p*t)^j) ≤
      (16/15)*Real.exp (-((15/16)*t)) := by
  let b := (n : ℝ)*p
  let d := stepSize n p
  let s := 1-d*t
  have hb' : (15 : ℝ) ≤ b := hb
  have hd0 : 0 < d := by dsimp [d,stepSize]; positivity
  have hd : d ≤ 1/16 := by
    change (1+b)⁻¹ ≤ 1/16
    rw [← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hb'])
  have hs0 : 15/16 ≤ s := by
    dsimp [s]
    have he := mul_le_mul hd ht.2 ht.1 (by norm_num : (0 : ℝ) ≤ 1/16)
    linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith [mul_nonneg hd0.le ht.1]
  have hs := (by norm_num : (0 : ℝ) < 15/16).trans_le hs0
  let z := p*(1-s)
  have hz0 : 0 ≤ z := mul_nonneg hp.le (sub_nonneg.mpr hs1)
  have hz1 : z ≤ 1 := by
    have he := mul_le_mul hp1 (show 1-s ≤ 1 by linarith) (sub_nonneg.mpr hs1) zero_le_one
    simpa [z] using he
  have hdB : (15/16 : ℝ) ≤ b*d := by
    change (15/16 : ℝ) ≤ b*(1+b)⁻¹
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (by linarith only [hb'] : 0 < 1+b)).mpr (by linarith only [hb'])
  have hZ : (15/16)*t ≤ (n : ℝ)*(z+z^2/2) := by
    calc
      _ ≤ b*d*t := mul_le_mul_of_nonneg_right hdB ht.1
      _ = (n : ℝ)*z := by dsimp [z,s,b]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg z]) (Nat.cast_nonneg _)
  have hpay : s*(∑ j ∈ range n, mass n p (j+1)*s^j) ≤ Real.exp (-((15/16)*t)) := by
    calc
      _ ≤ (1-z)^n := by linarith only [positive_gen_eval n p s, pow_nonneg (sub_nonneg.mpr hp1) n]
      _ ≤ Real.exp (-((15/16)*t)) := (power_le_exp_quadratic hz0 hz1 n).trans
        (Real.exp_le_exp.mpr (neg_le_neg hZ))
  change (∑ j ∈ range n, mass n p (j+1)*s^j) ≤ _
  calc
    _ ≤ Real.exp (-((15/16)*t))/s := (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using hpay)
    _ ≤ Real.exp (-((15/16)*t))/(15/16) := div_le_div₀ (Real.exp_pos _).le le_rfl (by norm_num) hs0
    _ = _ := by ring

private theorem tail_poly_integral :
    (∫ t in (0:ℝ)..1, (16/15)*(1-(15/16)*t+((15/16)*t)^2/2)) = 347/480 := by
  let G := fun t : ℝ => (16/15)*(t-(15/32)*t^2+(75/512)*t^3)
  have hd (t : ℝ) : HasDerivAt G ((16/15)*(1-(15/16)*t+((15/16)*t)^2/2)) t := by
    have h := (((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).const_mul (15/32 : ℝ))).add
      (((hasDerivAt_id t).pow 3).const_mul (75/512 : ℝ))).const_mul (16/15 : ℝ)
    change HasDerivAt G ((16/15)*(1-(15/32)*(2*t^(2-1)*1)+(75/512)*(3*t^(3-1)*1))) t at h
    have he : (16/15 : ℝ)*(1-(15/32)*(2*t^(2-1)*1)+(75/512)*(3*t^(3-1)*1)) =
        (16/15)*(1-(15/16)*t+((15/16)*t)^2/2) := by ring
    rwa [he] at h
  calc
    _ = G 1 - G 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous (fun t : ℝ => (16/15)*(1-(15/16)*t+((15/16)*t)^2/2))).intervalIntegrable 0 1)
    _ = _ := by norm_num [G]

private theorem tail_average_numerator {n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hb : 15 ≤ (n : ℝ)*p) : (∑ j ∈ range n, mass n p (j+1)*OMA.S_mo_400670.average j (stepSize n p)) ≤ 347/480 := by
  let d := stepSize n p
  have hd : 0 < d := by dsimp [d,stepSize]; positivity
  have hsum : (∑ j ∈ range n, mass n p (j+1)*OMA.S_mo_400670.average j d) =
      ∫ t in (0:ℝ)..1, ∑ j ∈ range n, mass n p (j+1)*(1-d*t)^j := by
    simp_rw [← average_integral _ hd, ← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_finsetSum fun k _ =>
      (by fun_prop : Continuous (fun t : ℝ => mass n p (k+1)*(1-d*t)^k)).intervalIntegrable 0 1).symm
  have hC : Continuous (fun t : ℝ => ∑ j ∈ range n, mass n p (j+1)*(1-d*t)^j) := by fun_prop
  have hP : Continuous (fun t : ℝ => (16/15)*(1-(15/16)*t+((15/16)*t)^2/2)) := by fun_prop
  rw [hsum,← tail_poly_integral]
  exact intervalIntegral.integral_mono_on (by norm_num) (hC.intervalIntegrable 0 1)
    (hP.intervalIntegrable 0 1) fun t ht =>
      (tail_integrand hp hp1 hb ht).trans (mul_le_mul_of_nonneg_left
        (exp_neg_le_quadratic (mul_nonneg (by norm_num) ht.1)) (by norm_num))

private theorem exp_neg_fifteen_le : Real.exp (-15) ≤ 1/1000 := by
  rw [Real.exp_neg, ← one_div]
  have h := Real.pow_div_factorial_le_exp 15 (by norm_num) 4
  have h' : (1000 : ℝ) ≤ 15^4/((4:ℕ).factorial : ℝ) := by norm_num [Nat.factorial]
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (h'.trans h)

private theorem tail_correction {n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hb : 15 ≤ (n : ℝ)*p) : 1/4 ≤ twiceOccupied n p*rejection n p := by
  let b := (n : ℝ)*p
  have hb0 : (15 : ℝ) ≤ b := hb
  have hbn : b ≤ (n : ℝ) := by simpa [b] using mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hnR : (15 : ℝ) ≤ n := hb0.trans hbn
  have hn : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have hQ : 1-(1+b)*Real.exp (-b) ≤ twiceOccupied n p := by
    apply twice_poisson_lower hn hp.le hp1
    have h := mul_le_mul_of_nonneg_right hb0 (show (0:ℝ) ≤ n-1 by linarith)
    change b*((n : ℝ)-1) ≥ (n : ℝ)+1
    linarith only [h,hnR]
  have hQ' : (984/1000:ℝ) ≤ twiceOccupied n p := by
    have hE : 1+b ≤ 16*Real.exp (b-15) := by linarith only [Real.add_one_le_exp (b-15), hb0]
    have hE' := mul_le_mul_of_nonneg_right hE (Real.exp_pos (-b)).le
    rw [mul_assoc, ← Real.exp_add, show b-15+(-b)=(-15:ℝ) by ring] at hE'
    have hK := mul_le_mul_of_nonneg_left exp_neg_fifteen_le (by norm_num : (0:ℝ) ≤ 16)
    linarith only [hQ,hE',hK]
  have hF : (999/1000:ℝ) ≤ occupied n p := by
    have he := Real.exp_le_exp.mpr (neg_le_neg hb0)
    have h := occupied_poisson_lower (n:=n) hp.le hp1
    linarith only [he,h,exp_neg_fifteen_le]
  have hD : (27/100:ℝ) ≤ rejection n p := by
    unfold rejection
    apply (le_div_iff₀ (show 0 < occupied n p by linarith only [hF])).mpr
    simp_rw [mul_sub, mul_one]
    rw [sum_sub_distrib, mass_sum]
    linarith only [hF,tail_average_numerator hp hp1 hb]
  calc
    (1/4:ℝ) ≤ (984/1000)*(27/100) := by norm_num
    _ ≤ _ := mul_le_mul hQ' hD (by norm_num) ((by norm_num : (0:ℝ) ≤ 984/1000).trans hQ')


/-- The conditional loss at a point of the rejection integral. -/
private noncomputable def lossAt (n : ℕ) (p v : ℝ) : ℝ :=
  (∑ j ∈ range n, mass n p (j+1)*(1-(1-stepSize n p*v)^j))/occupied n p

private theorem loss_at_zero (n : ℕ) (p : ℝ) : lossAt n p 0 = 0 := by
  simp [lossAt]

private theorem loss_continuous (n : ℕ) (p : ℝ) : Continuous (lossAt n p) := by
  unfold lossAt
  fun_prop

private theorem step_in_unit {n : ℕ} (hn : 0<n) {p : ℝ} (hp : 0<p) :
    0 < stepSize n p ∧ stepSize n p < 1 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  constructor
  · unfold stepSize; positivity
  · unfold stepSize
    rw [inv_lt_one₀ (by positivity)]
    linarith only [mul_pos hnR hp]

private theorem loss_nonneg {n : ℕ} (hn : 0<n) {p : ℝ} (hp : 0<p) (hp1 : p≤1)
    {v : ℝ} (hv : v∈Set.Icc (0:ℝ) 1) : 0 ≤ lossAt n p v := by
  have hd := step_in_unit hn hp
  have hvd : 0 ≤ stepSize n p*v := mul_nonneg hd.1.le hv.1
  have hvd' : stepSize n p*v ≤ 1 := (mul_le_mul_of_nonneg_left hv.2 hd.1.le).trans (by simpa using hd.2.le)
  unfold lossAt
  apply div_nonneg _ (occupied_bounds hn hp hp1).1.le
  apply sum_nonneg
  intro j _
  exact mul_nonneg (positive_mass hp.le hp1 _) (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)))

private theorem loss_integral {n : ℕ} (hn : 0<n) {p : ℝ} (hp : 0<p) :
    (∫ v in (0:ℝ)..1, lossAt n p v) = rejection n p := by
  unfold lossAt rejection
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum (fun j _ => (by fun_prop :
      Continuous (fun v : ℝ => mass n p (j+1) * (1-(1-stepSize n p*v)^j))).intervalIntegrable 0 1)]
  congr 1
  apply sum_congr rfl
  intro j _
  have hi : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hi
    ((by fun_prop : Continuous (fun v : ℝ => (1-stepSize n p*v)^j)).intervalIntegrable 0 1),
    average_integral j (step_in_unit hn hp).1]
  norm_num

private theorem loss_concave {n : ℕ} (hn : 0<n) {p : ℝ} (hp : 0<p) (hp1 : p≤1) :
    ConcaveOn ℝ (Set.Icc 0 1) (lossAt n p) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hd := step_in_unit hn hp
  have hpos (v : ℝ) (hv : v≤1) : 0 ≤ 1-stepSize n p*v := by
    have h := mul_le_mul_of_nonneg_left hv hd.1.le
    linarith only [h,hd.2]
  simp only [smul_eq_mul,lossAt,← mul_div_assoc,← add_div,Finset.mul_sum,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (occupied_bounds hn hp hp1).1.le
  apply sum_le_sum
  intro j _
  have he : a*(1-stepSize n p*x)+b*(1-stepSize n p*y) = 1-stepSize n p*(a*x+b*y) := by
    linear_combination hab
  have hj := (convexOn_pow (𝕜:=ℝ) j).2 (show (1-stepSize n p*x) ∈ Set.Ici 0 from hpos x hx.2)
    (show (1-stepSize n p*y) ∈ Set.Ici 0 from hpos y hy.2) ha hb hab
  simp only [smul_eq_mul,he] at hj
  have hl : a*(1-(1-stepSize n p*x)^j)+b*(1-(1-stepSize n p*y)^j) ≤
      1-(1-stepSize n p*(a*x+b*y))^j := by linarith only [hj,hab]
  simpa only [mul_add,mul_left_comm] using mul_le_mul_of_nonneg_left hl (positive_mass hp.le hp1 (j+1))

private theorem panel_lower {f : ℝ→ℝ} (hf : Continuous f) (hc : ConcaveOn ℝ (Set.Icc 0 1) f)
    {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) (hab : a<b) :
    (b-a)/2*(f a+f b) ≤ ∫ v in a..b, f v := by
  have hden : b-a ≠ 0 := (sub_pos.mpr hab).ne'
  let chord (v : ℝ) := ((b-v)*f a+(v-a)*f b)/(b-a)
  have hc' : Continuous chord := by dsimp [chord]; fun_prop
  have hpoint (v : ℝ) (hv : v∈Set.Icc a b) : chord v ≤ f v := by
    have h₀ : 0 ≤ (b-v)/(b-a) := div_nonneg (sub_nonneg.mpr hv.2) (sub_pos.mpr hab).le
    have h₁ : 0 ≤ (v-a)/(b-a) := div_nonneg (sub_nonneg.mpr hv.1) (sub_pos.mpr hab).le
    have hs : (b-v)/(b-a)+(v-a)/(b-a)=1 := by
      rw [← add_div]; field_simp [hden]; ring
    have e : (b-v)/(b-a)*a+(v-a)/(b-a)*b=v := by field_simp [hden]; ring
    have h := hc.2 ha hb h₀ h₁ hs
    simp only [smul_eq_mul,e] at h
    calc
      chord v = (b-v)/(b-a)*f a+(v-a)/(b-a)*f b := by dsimp [chord]; ring
      _ ≤ f v := h
  have he : (∫ v in a..b, chord v) = (b-a)/2*(f a+f b) := by
    have hl : chord = fun v => ((b*f a-a*f b)+(f b-f a)*v)/(b-a) := by
      funext v; dsimp [chord]; ring
    have hi : IntervalIntegrable (fun _ : ℝ => b*f a-a*f b) MeasureTheory.volume a b :=
      continuous_const.intervalIntegrable a b
    rw [hl,intervalIntegral.integral_div,intervalIntegral.integral_add hi
      ((by fun_prop : Continuous (fun v : ℝ => (f b-f a)*v)).intervalIntegrable a b),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
    simp only [smul_eq_mul]
    field_simp [hden]
    ring
  rw [← he]
  exact intervalIntegral.integral_mono_on hab.le (hc'.intervalIntegrable a b) (hf.intervalIntegrable a b) hpoint

private theorem rejection_quadrature {n : ℕ} (hn : 0<n) {p : ℝ} (hp : 0<p) (hp1 : p≤1) :
    lossAt n p (1/2)/2 + lossAt n p 1/4 ≤ rejection n p := by
  have hc := loss_continuous n p
  have hconc := loss_concave hn hp hp1
  have h₀ := panel_lower hc hconc (a:=0) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
  have h₁ := panel_lower hc hconc (a:=1/2) (b:=1) (by norm_num) (by norm_num) (by norm_num)
  have hsplit : (∫ v in (0:ℝ)..1/2, lossAt n p v) + (∫ v in (1/2:ℝ)..1, lossAt n p v) =
      ∫ v in (0:ℝ)..1, lossAt n p v := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (1/2)) (hc.intervalIntegrable (1/2) 1)
  rw [loss_integral hn hp] at hsplit
  rw [loss_at_zero] at h₀
  linarith only [h₀,h₁,hsplit]

private theorem loss_eq {n : ℕ} (hn : 0<n) {p : ℝ} (hp : 0<p) (hp1 : p≤1)
    {v : ℝ} (hv : v∈Set.Icc (0:ℝ) 1) :
    let s := stepSize n p*v
    lossAt n p v = (1-(1-p*s)^n-s*occupied n p)/((1-s)*occupied n p) := by
  dsimp
  let C := ∑ j ∈ range n, mass n p (j+1)*(1-stepSize n p*v)^j
  let s := stepSize n p*v
  have hP := positive_gen_eval n p (1-s)
  rw [show (1:ℝ)-(1-s)=s by ring] at hP
  change (1-s)*C+(1-p)^n=(1-p*s)^n at hP
  have hF := zero_moment n p
  simp only [positiveMoment,Nat.choose_zero_right,Nat.cast_one,mul_one] at hF
  change (∑ j ∈ range n, mass n p (j+1))=occupied n p at hF
  have hs : s<1 := (mul_le_mul_of_nonneg_left hv.2 (step_in_unit hn hp).1.le).trans_lt
    (by simpa using (step_in_unit hn hp).2)
  unfold lossAt
  rw [show (∑ j ∈ range n, mass n p (j+1)*(1-(1-stepSize n p*v)^j))=occupied n p-C by
    simp only [mul_sub,mul_one,sum_sub_distrib,hF,C] ]
  change (occupied n p-C)/occupied n p = (1-(1-p*s)^n-s*occupied n p)/((1-s)*occupied n p)
  have hf : occupied n p ≠ 0 := (occupied_bounds hn hp hp1).1.ne'
  apply (div_eq_div_iff hf (mul_ne_zero (sub_pos.mpr hs).ne' hf)).mpr
  have he : (occupied n p-C)*(1-s) = (1-(1-p*s)^n-s*occupied n p) := by
    unfold occupied
    linear_combination -hP
  rw [← mul_assoc,he]

end BinomialRatio


namespace PositiveInterval

open Finset

abbrev scale : ℕ := 10^18

structure Bounds where
  lower : ℕ
  upper : ℕ
  deriving DecidableEq, Repr

def Encloses (I : Bounds) (x : ℝ) : Prop :=
  (I.lower : ℝ) ≤ (scale : ℝ)*x ∧ (scale : ℝ)*x ≤ (I.upper : ℝ)

private theorem hscale : 0 < (scale : ℝ) := by norm_num [scale]

theorem nonneg {I : Bounds} {x : ℝ} (h : Encloses I x) : 0 ≤ x := by
  have h' : (0 : ℝ) ≤ (scale : ℝ)*x := (Nat.cast_nonneg I.lower).trans h.1
  exact nonneg_of_mul_nonneg_right h' hscale

def up (a b : ℕ) : ℕ := a/b+1

private theorem le_up_mul (a b : ℕ) (hb : 0 < b) : a ≤ up a b * b := by
  unfold up
  calc
    a = a/b*b+a%b := by
      rw [mul_comm (a/b) b, Nat.div_add_mod]
    _ ≤ (a/b+1)*b := by
      rw [add_mul, one_mul]
      exact Nat.add_le_add_left (Nat.le_of_lt (Nat.mod_lt _ hb)) _

def nat (n : ℕ) : Bounds := ⟨n*scale,n*scale⟩

@[simp] theorem encloses_nat (n : ℕ) : Encloses (nat n) (n : ℝ) := by
  simp [Encloses, nat, mul_comm]

def add (I J : Bounds) : Bounds := ⟨I.lower+J.lower,I.upper+J.upper⟩

theorem encloses_add {I J : Bounds} {x y : ℝ} (hx : Encloses I x) (hy : Encloses J y) :
    Encloses (add I J) (x+y) := by
  unfold Encloses add
  simpa only [Nat.cast_add, mul_add] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

def subNonneg (I J : Bounds) : Bounds := ⟨I.lower-J.upper,I.upper-J.lower⟩

private theorem cast_sub_le {a b : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : (a:ℝ)-(b:ℝ) ≤ x) :
    ((a-b : ℕ) : ℝ) ≤ x := by
  by_cases hab : b ≤ a
  · rw [Nat.cast_sub hab]; exact h
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]; exact hx

private theorem le_cast_sub {a b : ℕ} {x : ℝ} (h : x ≤ (a:ℝ)-(b:ℝ)) :
    x ≤ ((a-b : ℕ) : ℝ) := by
  by_cases hab : b ≤ a
  · rw [Nat.cast_sub hab]; exact h
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    exact h.trans (sub_nonpos.mpr (by exact_mod_cast (show a ≤ b by omega)))

theorem encloses_subNonneg {I J : Bounds} {x y : ℝ} (hx : Encloses I x) (hy : Encloses J y)
    (hxy : y ≤ x) : Encloses (subNonneg I J) (x-y) := by
  unfold Encloses subNonneg
  rw [mul_sub]
  exact ⟨cast_sub_le (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hxy hscale.le)) (sub_le_sub hx.1 hy.2),
    le_cast_sub (sub_le_sub hx.2 hy.1)⟩

def mul (I J : Bounds) : Bounds := ⟨I.lower*J.lower/scale,up (I.upper*J.upper) scale⟩

theorem encloses_mul {I J : Bounds} {x y : ℝ} (hx : Encloses I x) (hy : Encloses J y) :
    Encloses (mul I J) (x*y) := by
  have hx₀ := nonneg hx
  have hy₀ := nonneg hy
  have hlo : (↑(I.lower*J.lower/scale) : ℝ)*(scale : ℝ) ≤ (I.lower : ℝ)*J.lower := by
    exact_mod_cast Nat.div_mul_le_self (I.lower*J.lower) scale
  have hhi : (I.upper : ℝ)*J.upper ≤ (up (I.upper*J.upper) scale : ℝ)*(scale : ℝ) := by
    exact_mod_cast le_up_mul (I.upper*J.upper) scale (by norm_num [scale])
  unfold Encloses mul
  constructor
  · apply (mul_le_mul_iff_of_pos_right hscale).mp
    refine hlo.trans ((mul_le_mul hx.1 hy.1 (Nat.cast_nonneg _) (mul_nonneg hscale.le hx₀)).trans_eq ?_)
    ring
  · apply (mul_le_mul_iff_of_pos_right hscale).mp
    rw [show (scale : ℝ)*(x*y)*(scale : ℝ) = ((scale : ℝ)*x)*((scale : ℝ)*y) by ring]
    exact (mul_le_mul hx.2 hy.2 (mul_nonneg hscale.le hy₀) (Nat.cast_nonneg _)).trans hhi

def div (I J : Bounds) : Bounds := ⟨I.lower*scale/J.upper,up (I.upper*scale) J.lower⟩

theorem encloses_div {I J : Bounds} {x y : ℝ} (hx : Encloses I x) (hy : Encloses J y)
    (hJ : 0 < J.lower) : Encloses (div I J) (x/y) := by
  have hy' : 0 < (scale : ℝ)*y := (Nat.cast_pos.mpr hJ).trans_le hy.1
  have hy₀ : 0 < y := pos_of_mul_pos_right hy' hscale.le
  have hlo : (↑(I.lower*scale/J.upper) : ℝ)*(J.upper : ℝ) ≤ (I.lower : ℝ)*(scale : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (I.lower*scale) J.upper
  have hhi : (I.upper : ℝ)*(scale : ℝ) ≤ (up (I.upper*scale) J.lower : ℝ)*(J.lower : ℝ) := by
    exact_mod_cast le_up_mul (I.upper*scale) J.lower hJ
  unfold Encloses div
  rw [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hy₀).mpr
    apply (mul_le_mul_iff_of_pos_right hscale).mp
    calc
      _ = (↑(I.lower*scale/J.upper) : ℝ)*((scale : ℝ)*y) := by ring
      _ ≤ (↑(I.lower*scale/J.upper) : ℝ)*(J.upper : ℝ) := mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg _)
      _ ≤ (I.lower : ℝ)*(scale : ℝ) := hlo
      _ ≤ _ := mul_le_mul_of_nonneg_right hx.1 hscale.le
  · apply (div_le_iff₀ hy₀).mpr
    apply (mul_le_mul_iff_of_pos_right hscale).mp
    calc
      _ ≤ (I.upper : ℝ)*(scale : ℝ) := mul_le_mul_of_nonneg_right hx.2 hscale.le
      _ ≤ (up (I.upper*scale) J.lower : ℝ)*(J.lower : ℝ) := hhi
      _ ≤ (up (I.upper*scale) J.lower : ℝ)*((scale : ℝ)*y) :=
        mul_le_mul_of_nonneg_left hy.1 (Nat.cast_nonneg _)
      _ = _ := by ring

def pow (I : Bounds) : ℕ → Bounds
  | 0 => nat 1
  | n+1 => mul (pow I n) I

theorem encloses_pow {I : Bounds} {x : ℝ} (h : Encloses I x) (n : ℕ) :
    Encloses (pow I n) (x^n) := by
  induction n with
  | zero => simpa only [pow, pow_zero, Nat.cast_one] using encloses_nat 1
  | succ n ih => simpa only [pow, pow_succ] using encloses_mul ih h

def sum (I : ℕ → Bounds) : ℕ → Bounds
  | 0 => nat 0
  | n+1 => add (sum I n) (I n)

theorem encloses_sum {I : ℕ → Bounds} {a : ℕ → ℝ} (h : ∀ n, Encloses (I n) (a n)) (n : ℕ) :
    Encloses (sum I n) (∑ k ∈ range n, a k) := by
  induction n with
  | zero => simpa only [sum, range_zero, sum_empty, Nat.cast_zero] using encloses_nat 0
  | succ n ih => simpa only [sum, sum_range_succ] using encloses_add ih (h n)

def powerBit (I : Bounds) (b : Bool) (n : ℕ) (previous : Bounds) : Bounds :=
  if b then mul (mul previous previous) I
  else if n = 0 then nat 1 else mul previous previous

def power (I : Bounds) (n : ℕ) : Bounds := Nat.binaryRec (nat 1) (powerBit I) n

theorem encloses_power {I : Bounds} {x : ℝ} (h : Encloses I x) (n : ℕ) :
    Encloses (power I n) (x^n) := by
  induction n using Nat.binaryRec with
  | zero => simpa only [power, Nat.binaryRec_zero, pow_zero, Nat.cast_one] using encloses_nat 1
  | bit b n ih =>
    have he : power I (n.bit b) = powerBit I b n (power I n) := by
      exact Nat.binaryRec_eq b n (Or.inl (by simp [powerBit]))
    rw [he]
    cases b with
    | false =>
      by_cases hn : n = 0
      · subst n
        simpa only [powerBit, Nat.bit_false_zero, Bool.false_eq_true, if_false, if_pos rfl, if_true,
          pow_zero, Nat.cast_one] using encloses_nat 1
      · simpa only [powerBit, Bool.false_eq_true, if_false, if_neg hn, Nat.bit_false_apply,
          two_mul, pow_add] using encloses_mul ih ih
    | true =>
      simpa only [powerBit, if_pos rfl, if_true, Nat.bit_true_apply, two_mul, pow_succ, pow_add]
        using encloses_mul (encloses_mul ih ih) h

def horner (I : Bounds) : ℕ → ℕ → Bounds
  | 0, _ => nat 1
  | m+1, k => add (nat 1) (mul (div I (nat (k+1))) (horner I m (k+1)))

private noncomputable def hornerValue (x : ℝ) (m k : ℕ) : ℝ :=
  ∑ j ∈ range (m+1), x^j * (k.factorial : ℝ)/((k+j).factorial : ℝ)

private theorem hornerValue_zero (x : ℝ) (k : ℕ) : hornerValue x 0 k = 1 := by
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  simp [hornerValue, hk]

private theorem hornerValue_succ (x : ℝ) (m k : ℕ) :
    hornerValue x (m+1) k = 1+(x/((k : ℝ)+1))*hornerValue x m (k+1) := by
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  unfold hornerValue
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, one_mul, Nat.add_zero, div_self hk]
  rw [add_comm (1 : ℝ)]
  congr 1
  apply sum_congr rfl
  intro j _
  have he : k+(j+1)=k+1+j := by omega
  rw [he, pow_succ]
  have hf : (((k+1).factorial : ℕ) : ℝ) = ((k : ℝ)+1)*(k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  rw [hf]
  have hp : (((k+1+j).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k+1+j)).ne'
  have hk1 : (k : ℝ)+1 ≠ 0 := by positivity
  field_simp [hp,hk1]
  try ring
-- The offset form avoids reevaluating every Taylor monomial.
theorem encloses_horner {I : Bounds} {x : ℝ} (h : Encloses I x) (m k : ℕ) :
    Encloses (horner I m k) (hornerValue x m k) := by
  induction m generalizing k with
  | zero =>
    rw [horner, hornerValue_zero]
    simpa only [Nat.cast_one] using encloses_nat 1
  | succ m ih =>
    rw [horner, hornerValue_succ]
    have hOne : Encloses (nat 1) (1 : ℝ) := by simpa only [Nat.cast_one] using encloses_nat 1
    refine encloses_add hOne (encloses_mul ?_ (ih (k+1)))
    have hp : 0 < (nat (k+1)).lower := Nat.mul_pos (Nat.succ_pos k) (by norm_num [scale])
    simpa only [Nat.cast_add, Nat.cast_one] using encloses_div h (encloses_nat (k+1)) hp

def expTaylor (I : Bounds) : Bounds := horner I 22 0

private theorem encloses_expTaylor {I : Bounds} {x : ℝ} (h : Encloses I x) :
    Encloses (expTaylor I) (∑ k ∈ range 23, x^k/(k.factorial : ℝ)) := by
  simpa only [expTaylor, hornerValue, Nat.factorial_zero, Nat.cast_one, Nat.zero_add, mul_one]
    using encloses_horner h 22 0

private theorem factorial_remainder_ratio (f : ℝ) (hf : 0 < f) :
    ((23 : ℝ)+1)/(f*23) ≤ 2/f := by
  apply (div_le_div_iff₀ (mul_pos hf (by norm_num)) hf).mpr
  linarith

private theorem exp_upper_23 {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp y ≤ (∑ k ∈ range 23, y^k/(k.factorial : ℝ)) +
      2*y^23/((23 : ℕ).factorial : ℝ) := by
  have hf : 0 < ((23 : ℕ).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos 23
  refine (Real.exp_bound' hy hy1 (n := 23) (by norm_num)).trans ?_
  apply add_le_add_right
  rw [mul_div_assoc, mul_comm 2, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (factorial_remainder_ratio _ hf) (pow_nonneg hy 23)

def combine (A B : Bounds) : Bounds := ⟨A.lower, B.upper⟩

private theorem combine_sound {A B : Bounds} {l x u : ℝ} (hl : Encloses A l)
    (hu : Encloses B u) (hlx : l ≤ x) (hxu : x ≤ u) : Encloses (combine A B) x := by
  exact ⟨hl.1.trans (mul_le_mul_of_nonneg_left hlx hscale.le),
    (mul_le_mul_of_nonneg_left hxu hscale.le).trans hu.2⟩

private theorem exp_between_powers {y l u : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ Real.exp y)
    (hu : Real.exp y ≤ u) : l^32 ≤ Real.exp (32*y) ∧ Real.exp (32*y) ≤ u^32 := by
  have hx : Real.exp (32*y) = (Real.exp y)^32 := by simpa using Real.exp_nat_mul y 32
  rw [hx]
  exact ⟨pow_le_pow_left₀ hl0 hl _, pow_le_pow_left₀ (Real.exp_pos _).le hu _⟩

def exp (I : Bounds) : Bounds :=
  let J := div I (nat 32)
  let T := expTaylor J
  let R := div (mul (nat 2) (power J 23)) (nat (Nat.factorial 23))
  combine (power T 32) (power (add T R) 32)

theorem encloses_exp {I : Bounds} {x : ℝ} (h : Encloses I x) (hx32 : x ≤ 32) :
    Encloses (exp I) (Real.exp x) := by
  let y := x/32
  let J := div I (nat 32)
  let T := expTaylor J
  let R := div (mul (nat 2) (power J 23)) (nat (Nat.factorial 23))
  let t := ∑ k ∈ range 23, y^k/(k.factorial : ℝ)
  let r := 2*y^23 / ((23 : ℕ).factorial : ℝ)
  have hy : 0 ≤ y := div_nonneg (nonneg h) (by norm_num)
  have hy1 : y ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 32)).mpr (by simpa using hx32)
  have hdiv : Encloses J y := encloses_div h (encloses_nat 32) (by norm_num [nat, scale])
  have hs : Encloses T t := encloses_expTaylor hdiv
  have hr : Encloses R r := encloses_div (encloses_mul (encloses_nat 2) (encloses_power hdiv 23))
      (encloses_nat (Nat.factorial 23)) (Nat.mul_pos (Nat.factorial_pos _) (by norm_num [scale]))
  have hreal := exp_between_powers (nonneg hs) (Real.sum_le_exp_of_nonneg hy 23) (exp_upper_23 hy hy1)
  have hxy : 32*y = x := by dsimp [y]; ring
  rw [hxy] at hreal
  exact combine_sound (encloses_power hs 32) (encloses_power (encloses_add hs hr) 32) hreal.1 hreal.2



end PositiveInterval

namespace BinomialCertificate

open PositiveInterval

private def gridPoint (a : ℕ) : Bounds := ⟨a,a⟩

private def one := nat 1
private def zero := nat 0
private def targetRatio := div (nat 176) (nat 125)

private def atMostOne (I : Bounds) : Bounds := ⟨I.lower,min I.upper scale⟩

private def failure (mean : Bounds) (n : ℕ) : Bounds := subNonneg one (div mean (nat n))

private def occupancyAt (mean : Bounds) (n : ℕ) : Bounds :=
  atMostOne (subNonneg one (power (failure mean n) n))

private def atLeastTwoAt (mean : Bounds) (n : ℕ) : Bounds :=
  atMostOne (subNonneg (occupancyAt mean n) (mul mean (power (failure mean n) (n-1))))

private def poissonOccupied (mean : Bounds) : Bounds :=
  atMostOne (subNonneg one (div one (PositiveInterval.exp mean)))

private def poissonAtLeastTwo (mean : Bounds) : Bounds :=
  atMostOne (subNonneg one (div (add one mean) (PositiveInterval.exp mean)))

private def quadraticFactor (high : Option ℕ) : Bounds :=
  high.elim zero (fun n => div one (nat (2*n)))

private def nodeDecay (lo : ℕ) (hi : Option ℕ) (Z : Bounds) : Bounds :=
  if hi = some lo then power (failure Z lo) lo else
  let X := add Z (mul (quadraticFactor hi) (mul Z Z))
  let P := div one (PositiveInterval.exp X)
  ⟨0,P.upper⟩

private def nodeDenom (S F : Bounds) : Bounds := mul (subNonneg one S) F

private def nodeLower (lo : ℕ) (hi : Option ℕ) (B F V : Bounds) : ℕ :=
  let S := div V (add one B)
  let D := nodeDenom S F
  if D.lower = 0 then 0 else
  let P := nodeDecay lo hi (mul B S)
  let R := subNonneg (subNonneg one P) (mul S F)
  (div R D).lower

private def feedbackLower (lo : ℕ) (hi : Option ℕ) (B F : Bounds) (q : ℕ) : ℕ :=
  if F.lower = 0 ∨ q = 0 then 0 else
  let mid := gridPoint (nodeLower lo hi B F (div one (nat 2)))
  let top := gridPoint (nodeLower lo hi B F one)
  let correction := (add (div mid (nat 2)) (div top (nat 4))).lower
  (mul (gridPoint q) (gridPoint correction)).lower

private def endpointCheck (F C : ℕ) (high : Option ℕ) : Bool :=
  let F := gridPoint F
  let expArg := add (add F (mul (quadraticFactor high) (mul F F))) (gridPoint C)
  let factor := subNonneg one (div F targetRatio)
  decide (scale ≤ (mul (PositiveInterval.exp expArg) factor).lower)

private def qAtBox (low : ℕ) (high : Option ℕ) (a : ℕ) : ℕ :=
  if high = some low then (atLeastTwoAt (gridPoint a) low).lower
  else if a*(low-1) ≥ (low+1)*scale then (poissonAtLeastTwo (gridPoint a)).lower else 0

private def boxCheck (low : ℕ) (high : Option ℕ) (a b : ℕ) : Bool :=
  let fLow := high.elim (poissonOccupied (gridPoint a)) (occupancyAt (gridPoint a))
  let fHigh := occupancyAt (gridPoint b) low
  let f := combine fLow fHigh
  if endpointCheck f.upper 0 high then true else
  let correction := feedbackLower low high ⟨a,b⟩ f (qAtBox low high a)
  endpointCheck f.upper correction high

private def verify (low : ℕ) (high : Option ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => boxCheck low high a b
  | fuel+1, a, b =>
    if boxCheck low high a b then true
    else
      let mid := (a+b)/2
      verify low high fuel a mid && verify low high fuel mid b

private def verifyGroup (low : ℕ) (high : Option ℕ) : Bool :=
  verify low high 15 0 (((high.getD 15).min 15)*scale)

open BinomialRatio

private noncomputable def gridValue (a : ℕ) : ℝ := (a : ℝ)/(scale : ℝ)

private theorem gridScale_pos : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]

private theorem gridValue_nonneg (a : ℕ) : 0 ≤ gridValue a :=
  div_nonneg (Nat.cast_nonneg _) gridScale_pos.le

private theorem gridValue_mono : Monotone gridValue := fun _ _ h =>
  div_le_div_of_nonneg_right (by exact_mod_cast h) gridScale_pos.le

private theorem gridValue_scale : gridValue scale = 1 := by
  unfold gridValue
  exact div_self gridScale_pos.ne'

private theorem interval_bounds (a b : ℕ) {x : ℝ}
    (ha : gridValue a ≤ x) (hb : x ≤ gridValue b) : Encloses ⟨a,b⟩ x := by
  unfold gridValue at ha hb
  exact ⟨by simpa only [mul_comm] using (div_le_iff₀ gridScale_pos).mp ha,
    by simpa only [mul_comm] using (le_div_iff₀ gridScale_pos).mp hb⟩

private theorem gridPoint_sound (a : ℕ) : Encloses (gridPoint a) (gridValue a) :=
  interval_bounds a a le_rfl le_rfl

private theorem threshold_atmost_one {I : Bounds} {x : ℝ} (h : Encloses I x) (hx : x ≤ 1) :
    Encloses (atMostOne I) x := by
  refine ⟨h.1, ?_⟩
  change ((scale : ℝ)*x) ≤ ((min I.upper scale : ℕ) : ℝ)
  rw [Nat.cast_min]
  exact le_min h.2 (by simpa using mul_le_mul_of_nonneg_left hx gridScale_pos.le)

private theorem truncation_sound {I J : Bounds} {x y : ℝ} (hx : Encloses I x) (hy : Encloses J y) :
    Encloses (subNonneg I J) (max 0 (x-y)) := by
  by_cases hxy : y ≤ x
  · rw [max_eq_right (sub_nonneg.mpr hxy)]
    exact encloses_subNonneg hx hy hxy
  · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hxy))]
    have hs : (I.lower : ℝ) ≤ (J.upper : ℝ) := hx.1.trans
      ((mul_le_mul_of_nonneg_left (le_of_not_ge hxy) gridScale_pos.le).trans hy.2)
    have h : I.lower ≤ J.upper := by exact_mod_cast hs
    simp only [Encloses, subNonneg, Nat.sub_eq_zero_of_le h, Nat.cast_zero, mul_zero, le_refl, true_and]
    exact Nat.cast_nonneg _

private theorem choose_bounds {A B : Bounds} {l x u : ℝ} (hl : Encloses A l)
    (hu : Encloses B u) (hlx : l ≤ x) (hxu : x ≤ u) : Encloses (combine A B) x := by
  exact ⟨hl.1.trans (mul_le_mul_of_nonneg_left hlx gridScale_pos.le),
    (mul_le_mul_of_nonneg_left hxu gridScale_pos.le).trans hu.2⟩

private theorem lower_sound {I : Bounds} {x : ℝ} (h : Encloses I x) : gridValue I.lower ≤ x := by
  apply (div_le_iff₀ gridScale_pos).mpr
  simpa only [mul_comm] using h.1

private theorem upper_sound {I : Bounds} {x : ℝ} (h : Encloses I x) : x ≤ gridValue I.upper := by
  apply (le_div_iff₀ gridScale_pos).mpr
  simpa only [mul_comm] using h.2

private theorem lower_mul_ge_scale {A B : Bounds} (ha : scale ≤ A.lower) (hb : scale ≤ B.lower) :
    scale ≤ (mul A B).lower := by
  change scale ≤ A.lower*B.lower/scale
  apply (Nat.le_div_iff_mul_le (by norm_num [scale])).mpr
  exact Nat.mul_le_mul ha hb

private theorem lower_power_ge_scale {A : Bounds} (h : scale ≤ A.lower) (k : ℕ) :
    scale ≤ (power A k).lower := by
  induction k using Nat.binaryRec with
  | zero => simp [power,nat]
  | bit b n ih =>
    have he : power A (n.bit b) = powerBit A b n (power A n) :=
      Nat.binaryRec_eq b n (Or.inl (by simp [powerBit]))
    rw [he]
    cases b with
    | false =>
      by_cases hn : n=0
      · simp [powerBit,hn,nat]
      · simpa only [powerBit,Bool.false_eq_true,if_false,if_neg hn] using lower_mul_ge_scale ih ih
    | true => simpa only [powerBit,if_true] using lower_mul_ge_scale (lower_mul_ge_scale ih ih) h

private theorem exp_lower_ge_scale (A : Bounds) : scale ≤ (PositiveInterval.exp A).lower := by
  change scale ≤ (power (expTaylor (div A (nat 32))) 32).lower
  apply lower_power_ge_scale
  unfold expTaylor
  rw [horner]
  simp only [add,nat,one_mul]
  exact Nat.le_add_right _ _

private theorem exponent_grid_sound {F C : ℕ} (hF : F ≤ scale) (hC : C ≤ scale)
    {hi : Option ℕ} (hh : ∀ n, hi = some n → 0 < n)
    (h : endpointCheck F C hi = true) :
    1 ≤ Real.exp (totalExponent (hi.elim 0 (fun n => 1/(2*(n : ℝ)))) (gridValue C) (gridValue F)) *
      (1-gridValue F/((176:ℝ)/125)) := by
  let σ : ℝ := hi.elim 0 (fun n => 1/(2*(n : ℝ)))
  let t := gridValue F
  let c := gridValue C
  have hσ : Encloses (quadraticFactor hi) σ := by
    cases hi with
    | none => simpa only [quadraticFactor,σ,Option.elim,zero,Nat.cast_zero] using encloses_nat 0
    | some n =>
      have hn := hh n rfl
      have hd : 0 < (nat (2*n)).lower := Nat.mul_pos (Nat.mul_pos (by decide) hn) (by norm_num [scale])
      simpa only [quadraticFactor,σ,one,Option.elim,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
        using encloses_div (encloses_nat 1) (encloses_nat (2*n)) hd
  have hσ0 := PositiveInterval.nonneg hσ
  have hσ1 : σ ≤ 1/2 := by
    cases hi with
    | none => norm_num [σ]
    | some n =>
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast hh n rfl
      have hp : (0 : ℝ) < 2 := by norm_num
      exact div_le_div_of_nonneg_left zero_le_one hp (by linarith)
  have ht0 : 0 ≤ t := gridValue_nonneg F
  have ht1 : t ≤ 1 := (gridValue_mono hF).trans_eq gridValue_scale
  have hc1 : c ≤ 1 := (gridValue_mono hC).trans_eq gridValue_scale
  have ht0' := pow_le_pow_left₀ ht0 ht1 2
  have hdepth : totalExponent σ c t ≤ 32 := by
    have hb := mul_le_mul hσ1 ht0' (sq_nonneg t) (by norm_num : (0 : ℝ) ≤ 1/2)
    unfold totalExponent
    linarith only [ht1,hc1,hb]
  have hT := gridPoint_sound F
  have hExp := encloses_exp (encloses_add (encloses_add hT (encloses_mul hσ (encloses_mul hT hT)))
    (gridPoint_sound C)) (show t+σ*(t*t)+c ≤ 32 by simpa only [totalExponent,pow_two] using hdepth)
  have hρ : Encloses targetRatio ((176 : ℝ)/125) := by
    simpa only [targetRatio,Nat.cast_ofNat] using encloses_div (encloses_nat 176) (encloses_nat 125) (by decide)
  have hone : Encloses one (1 : ℝ) := by simpa only [one,Nat.cast_one] using encloses_nat 1
  have hR : 0 < targetRatio.lower := by decide
  have hfac := encloses_subNonneg hone (encloses_div hT hρ hR)
    ((div_le_iff₀ (by norm_num : (0:ℝ) < 176/125)).mpr (by linarith only [ht1]))
  have hprod := lower_sound (encloses_mul hExp hfac)
  have hc : scale ≤ (mul (PositiveInterval.exp (add (add (gridPoint F)
      (mul (quadraticFactor hi) (mul (gridPoint F) (gridPoint F)))) (gridPoint C)))
      (subNonneg one (div (gridPoint F) targetRatio))).lower := of_decide_eq_true h
  have hv := (gridValue_mono hc).trans hprod
  rw [gridValue_scale] at hv
  simpa only [totalExponent,pow_two] using hv

private theorem verify_covers {P : ℝ → Prop} {nlo : ℕ} {nhi : Option ℕ} {L : ℕ}
    (localProof : ∀ a b, a ≤ b → b ≤ L → boxCheck nlo nhi a b = true →
      ∀ x : ℝ, gridValue a ≤ x → x ≤ gridValue b → P x)
    (fuel a b : ℕ) (hab : a ≤ b) (hL : b ≤ L) (h : verify nlo nhi fuel a b = true) :
    ∀ x : ℝ, gridValue a ≤ x → x ≤ gridValue b → P x := by
  induction fuel generalizing a b with
  | zero => exact localProof a b hab hL h
  | succ fuel ih =>
    by_cases hbox : boxCheck nlo nhi a b = true
    · exact localProof a b hab hL hbox
    · simp only [verify,hbox,Bool.false_eq_true,if_false,Bool.and_eq_true] at h
      let m := (a+b)/2
      have ham : a ≤ m := by dsimp [m]; omega
      have hmb : m ≤ b := by dsimp [m]; omega
      intro x hx₁ hx₂
      by_cases hx : x ≤ gridValue m
      · exact ih a m ham (hmb.trans hL) h.1 x hx₁ hx
      · exact ih m b hmb hL h.2 x (le_of_not_ge hx) hx₂

private def groupContains (lo : ℕ) (hi : Option ℕ) (n : ℕ) : Prop :=
  lo ≤ n ∧ ∀ m, hi = some m → n ≤ m

private theorem natural_lower_pos {n : ℕ} (hn : 0 < n) : 0 < (nat n).lower :=
  Nat.mul_pos hn (by norm_num [scale])

private theorem one_sound : Encloses one (1 : ℝ) := by simpa only [one,Nat.cast_one] using encloses_nat 1

private theorem zero_sound : Encloses zero (0 : ℝ) := by simpa only [zero,Nat.cast_zero] using encloses_nat 0

private theorem quotient_nonneg {n : ℕ} (_hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x/(n : ℝ) :=
  div_nonneg hx (Nat.cast_nonneg _)

private noncomputable def cappedFailure (x : ℝ) (n : ℕ) : ℝ := max 0 (1-x/(n : ℝ))

private theorem cappedFailure_bounds {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ cappedFailure x n ∧ cappedFailure x n ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (quotient_nonneg hn hx))⟩

private theorem failure_sound {I : Bounds} {x : ℝ} (h : Encloses I x) {n : ℕ} (hn : 0 < n) :
    Encloses (failure I n) (cappedFailure x n) :=
  truncation_sound one_sound (encloses_div h (encloses_nat n) (natural_lower_pos hn))

private theorem occupancyAt_sound {I : Bounds} {x : ℝ} (h : Encloses I x) {n : ℕ} (hn : 0 < n) :
    Encloses (occupancyAt I n) (1-(cappedFailure x n)^n) := by
  have hP := encloses_power (failure_sound h hn) n
  have hB := cappedFailure_bounds hn (PositiveInterval.nonneg h)
  exact threshold_atmost_one (encloses_subNonneg one_sound hP (pow_le_one₀ hB.1 hB.2))
    (sub_le_self _ (pow_nonneg hB.1 _))

private theorem cappedFailure_eq {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : a ≤ n) :
    cappedFailure a n = 1-a/(n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold cappedFailure
  rw [max_eq_right (sub_nonneg.mpr ((div_le_iff₀ hnR).mpr (by simpa using ha)))]

private theorem atLeastTwoAt_sound {I : Bounds} {x : ℝ} (h : Encloses I x) {n : ℕ} (hn : 0 < n)
    (hx : x ≤ n) : Encloses (atLeastTwoAt I n) (twiceOccupied n (x/(n : ℝ))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let p := x/(n : ℝ)
  have hp0 : 0 ≤ p := div_nonneg (PositiveInterval.nonneg h) hnR.le
  have hp1 : p ≤ 1 := (div_le_iff₀ hnR).mpr (by simpa using hx)
  have hF := occupancyAt_sound h hn
  have hW := encloses_mul h (encloses_power (failure_sound h hn) (n-1))
  have hnp : (n : ℝ)*p = x := by dsimp [p]; exact mul_div_cancel₀ _ hnR.ne'
  have he : mass n p 1 = x*(1-p)^(n-1) := by
    simp only [mass,Nat.choose_one_right,pow_one,hnp]
  rw [cappedFailure_eq hn hx] at hF hW
  have hbound := probability_bounds hn hp0 hp1
  refine threshold_atmost_one ?_ (hbound.2.trans ?_)
  · unfold twiceOccupied occupied
    rw [he]
    exact encloses_subNonneg hF hW (sub_nonneg.mp (by simpa only [twiceOccupied,occupied,he] using hbound.1))
  · unfold occupied
    exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr hp1) _)

private theorem poissonOccupied_sound {I : Bounds} {x : ℝ} (h : Encloses I x) (hx : x ≤ 32) :
    Encloses (poissonOccupied I) (1-Real.exp (-x)) := by
  have hp := (by norm_num [scale] : 0 < scale).trans_le (exp_lower_ge_scale I)
  have hE : Encloses (div one (PositiveInterval.exp I)) (Real.exp (-x)) := by
    rw [Real.exp_neg,← one_div]
    exact encloses_div one_sound (encloses_exp h hx) hp
  have hx0 := PositiveInterval.nonneg h
  have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx0)
  exact threshold_atmost_one (encloses_subNonneg one_sound hE he) (sub_le_self _ (Real.exp_pos _).le)

private theorem poissonAtLeastTwo_sound {I : Bounds} {x : ℝ} (h : Encloses I x) (hx : x ≤ 32) :
    Encloses (poissonAtLeastTwo I) (1-(1+x)*Real.exp (-x)) := by
  have hp := (by norm_num [scale] : 0 < scale).trans_le (exp_lower_ge_scale I)
  have hE : Encloses (div (add one I) (PositiveInterval.exp I)) ((1+x)*Real.exp (-x)) := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact encloses_div (encloses_add one_sound h) (encloses_exp h hx) hp
  have hx0 := PositiveInterval.nonneg h
  have he : (1+x)*Real.exp (-x) ≤ 1 := by
    calc
      _ ≤ Real.exp x*Real.exp (-x) := mul_le_mul_of_nonneg_right
        (by simpa only [add_comm] using Real.add_one_le_exp x) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  exact threshold_atmost_one (encloses_subNonneg one_sound hE he)
    (sub_le_self _ (mul_nonneg (by linarith) (Real.exp_pos _).le))

private theorem gridValue_nat_scaled (n : ℕ) : gridValue (n*scale) = n := by
  unfold gridValue
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ gridScale_pos.ne']

private theorem mean_over_count {n : ℕ} (hn : 0 < n) (p : ℝ) :
    ((n : ℝ)*p)/(n : ℝ) = p := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mul_comm,mul_div_cancel_right₀ _ hnR.ne']

private theorem f_at_box {lo n a b : ℕ} {hi : Option ℕ} (hlo : 0 < lo) (hgroup : groupContains lo hi n)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : gridValue a ≤ (n : ℝ)*p) (hb : (n : ℝ)*p ≤ gridValue b)
    (hb15 : b ≤ 15*scale) :
    Encloses (combine (hi.elim (poissonOccupied (gridPoint a)) (occupancyAt (gridPoint a)))
      (occupancyAt (gridPoint b) lo)) (occupied n p) := by
  let x := (n : ℝ)*p
  have hnx : x ≤ (n : ℝ) := by dsimp [x]; simpa using mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hn : 0 < n := hlo.trans_le hgroup.1
  have hax : gridValue a ≤ x := ha
  have hxb : x ≤ gridValue b := hb
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hga := gridValue_nonneg a
  have hb' : gridValue b ≤ 15 := (gridValue_mono hb15).trans_eq (gridValue_nat_scaled 15)
  have ha' : gridValue a ≤ 32 := by linarith only [hax,hxb,hb']
  have upper := occupancyAt_sound (gridPoint_sound b) hlo
  have hupper : occupied n p ≤ 1-(cappedFailure (gridValue b) lo)^lo := by
    by_cases h : gridValue b ≤ (lo : ℝ)
    · rw [cappedFailure_eq hlo h]
      have hxlo : x ≤ (lo : ℝ) := hxb.trans h
      have hm := zeroMass_mean_antitone (n:=lo) hxb h
      have hn' := zeroMass_count_monotone hlo hgroup.1 hx0 hxlo
      rw [mean_over_count hn] at hn'
      exact sub_le_sub_left (hm.trans hn') _
    · have hlt : (lo : ℝ) < gridValue b := lt_of_not_ge h
      have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
      have he : cappedFailure (gridValue b) lo = 0 := by
        unfold cappedFailure
        exact max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hloR).mpr (by linarith only [hlt])))
      rw [he,zero_pow hlo.ne',sub_zero]
      exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr hp1) _)
  cases hi with
  | none =>
    have he : 1-Real.exp (-(gridValue a)) ≤ occupied n p := by
      refine (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hax)) _).trans ?_
      exact occupied_poisson_lower hp hp1
    exact choose_bounds (poissonOccupied_sound (gridPoint_sound a) ha') upper he hupper
  | some m =>
    have hnm := hgroup.2 m rfl
    have hm := hn.trans_le hnm
    have hnmR : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have hna : gridValue a ≤ (n : ℝ) := ha.trans hnx
    have hma : gridValue a ≤ (m : ℝ) := hna.trans hnmR
    have lower := occupancyAt_sound (gridPoint_sound a) hm
    rw [cappedFailure_eq hm hma] at lower
    have hM := zeroMass_mean_antitone (n:=n) hax hnx
    have hN := zeroMass_count_monotone hn hnm hga hna
    rw [mean_over_count hn] at hM
    exact choose_bounds lower upper (sub_le_sub_left (hM.trans hN) _) hupper

private theorem poisson_q_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    1-(1+a)*Real.exp (-a) ≤ 1-(1+b)*Real.exp (-b) := by
  have hx : 1+b ≤ (1+a)*Real.exp (b-a) := by
    calc
      _ ≤ (1+a)*(1+(b-a)) := by nlinarith only [mul_nonneg ha (sub_nonneg.mpr hab)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (b-a))
        (by linarith only [ha])
  have hy := mul_le_mul_of_nonneg_right hx (Real.exp_pos (-b)).le
  rw [mul_assoc, ← Real.exp_add, show b-a+(-b)= -a by ring] at hy
  linarith only [hy]

private theorem gram_threshold {a lo n : ℕ} (hlo : 2 ≤ lo) (hn : lo ≤ n)
    (h : (lo+1)*scale ≤ a*(lo-1)) {x : ℝ} (hx : gridValue a ≤ x) :
    x*((n : ℝ)-1) ≥ (n : ℝ)+1 := by
  have hcast : ((((lo+1)*scale : ℕ)) : ℝ) ≤ ((a*(lo-1) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast [Nat.cast_sub (show 1 ≤ lo by omega)] at hcast
  have h0 : (lo : ℝ)+1 ≤ gridValue a*((lo : ℝ)-1) := by
    have e : gridValue a*((lo : ℝ)-1) = ((a : ℝ)*((lo : ℝ)-1))/(scale : ℝ) := by
      unfold gridValue
      ring
    rw [e]
    exact (le_div_iff₀ gridScale_pos).mpr (by simpa only [scale,Nat.cast_pow,Nat.cast_ofNat] using hcast)
  have hloR : (2 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hnR : (lo : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 ≤ gridValue a := by
    by_contra hb
    have hA := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hb)) (show (0:ℝ) ≤ lo-1 by linarith)
    linarith only [h0,hA]
  have hh := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hnR)
  have he : (n : ℝ)+1 ≤ gridValue a*((n : ℝ)-1) := by nlinarith only [hh,h0]
  exact he.trans (mul_le_mul_of_nonneg_right hx (show (0:ℝ) ≤ n-1 by linarith only [hloR,hnR]))

private theorem q_at_box {lo n a : ℕ} {hi : Option ℕ} (hlo : 3 ≤ lo) (hgroup : groupContains lo hi n)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (ha : gridValue a ≤ (n : ℝ)*p) (ha32 : gridValue a ≤ 32) :
    gridValue (qAtBox lo hi a) ≤ twiceOccupied n p := by
  have hn0 : 0 < n := (by omega : 0 < lo).trans_le hgroup.1
  have hn2 : 2 ≤ n := (by omega : 2 ≤ lo).trans hgroup.1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  let x := (n : ℝ)*p
  have hxN : x ≤ n := by dsimp [x]; simpa using mul_le_mul_of_nonneg_left hp1 hnR.le
  by_cases he : hi = some lo
  · have hnL : n ≤ lo := hgroup.2 lo he
    have hnE : n = lo := Nat.le_antisymm hnL hgroup.1
    have haN : gridValue a ≤ (n : ℝ) := ha.trans hxN
    have hq := lower_sound (atLeastTwoAt_sound (gridPoint_sound a) hn0 haN)
    have hp' : gridValue a/(n : ℝ) ≤ p := (div_le_iff₀ hnR).mpr (by simpa only [mul_comm] using ha)
    have hmono := twice_occupancy_monotone hn2
      (show gridValue a/(n : ℝ) ∈ Icc (0:ℝ) 1 from ⟨quotient_nonneg hn0 (gridValue_nonneg a),hp'.trans hp1⟩)
      (show p ∈ Icc (0:ℝ) 1 from ⟨hp.le,hp1⟩) hp'
    rw [qAtBox,if_pos he,← hnE]
    exact hq.trans hmono
  · rw [qAtBox,if_neg he]
    by_cases ht : a*(lo-1) ≥ (lo+1)*scale
    · rw [if_pos ht]
      have hB := gram_threshold (by omega) hgroup.1 ht ha
      exact (lower_sound (poissonAtLeastTwo_sound (gridPoint_sound a) ha32)).trans
        ((poisson_q_mono (gridValue_nonneg a) ha).trans (twice_poisson_lower hn2 hp.le hp1 hB))
    · rw [if_neg ht]
      simpa only [gridValue,Nat.cast_zero,zero_div] using (probability_bounds hn0 hp.le hp1).1

private noncomputable def sigma (hi : Option ℕ) : ℝ := hi.elim 0 (fun m => 1/(2*(m:ℝ)))

private theorem quadratic_sound {lo n : ℕ} {hi : Option ℕ} (hn : 0<n) (hg : groupContains lo hi n) :
    Encloses (quadraticFactor hi) (sigma hi) ∧ sigma hi ≤ 1/(2*(n:ℝ)) := by
  cases hi with
  | none => exact ⟨zero_sound,by unfold sigma; positivity⟩
  | some m =>
    have hnm := hg.2 m rfl
    have hm := hn.trans_le hnm
    have hnr : (0:ℝ)<n := by exact_mod_cast hn
    have hnmr : (n:ℝ) ≤ m := by exact_mod_cast hnm
    have he : Encloses (quadraticFactor (some m)) (sigma (some m)) := by
      simpa only [quadraticFactor,sigma,Option.elim,Nat.cast_mul,Nat.cast_ofNat] using
        encloses_div one_sound (encloses_nat (2*m)) (natural_lower_pos (Nat.mul_pos (by decide) hm))
    exact ⟨he,div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hnmr])⟩

private theorem decay_sound {lo n : ℕ} {hi : Option ℕ} (hlo : 0<lo) (hg : groupContains lo hi n)
    {p s : ℝ} (hp : 0<p) (hp1 : p ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {I : Bounds} (hI : Encloses I ((n:ℝ)*p*s)) (hz : (n:ℝ)*p*s ≤ 1) :
    Encloses (nodeDecay lo hi I) ((1-p*s)^n) := by
  have hn := hlo.trans_le hg.1
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hp0 : 0 ≤ p*s := mul_nonneg hp.le hs
  have hps : p*s ≤ 1 := (mul_le_mul_of_nonneg_left hs1 hp.le).trans (by simpa using hp1)
  by_cases he : hi=some lo
  · have hEq : n=lo := le_antisymm (hg.2 lo he) hg.1
    have hZ : (n:ℝ)*p*s ≤ (lo:ℝ) := by
      rw [← hEq,mul_assoc]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hps hnR.le
    have hD := encloses_power (failure_sound hI hlo) lo
    rw [cappedFailure_eq hlo hZ,← hEq, mul_assoc,mean_over_count hn] at hD
    simpa only [nodeDecay,if_pos he,hEq] using hD
  · let z := (n:ℝ)*p*s
    let expBox := add I (mul (quadraticFactor hi) (mul I I))
    let x := z+sigma hi*(z*z)
    have hQ := quadratic_sound hn hg
    have hσ : sigma hi ≤ 1/2 := by
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
      exact hQ.2.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hn1]))
    have hz0 : 0 ≤ z := PositiveInterval.nonneg hI
    have hz1 : z ≤ 1 := hz
    have hx : x ≤ 32 := by
      have h := mul_le_mul hσ (by nlinarith only [hz0,hz1, mul_nonneg hz0 (sub_nonneg.mpr hz1)] : z*z ≤ 1)
        (mul_nonneg hz0 hz0) (by norm_num : (0:ℝ) ≤ 1/2)
      dsimp [x]
      linarith only [h,hz1]
    have hX : Encloses expBox x := encloses_add hI (encloses_mul hQ.1 (encloses_mul hI hI))
    have hPos : 0 < (PositiveInterval.exp expBox).lower :=
      (by norm_num [scale] : 0<scale).trans_le (exp_lower_ge_scale expBox)
    have hP : Encloses (div one (PositiveInterval.exp expBox)) (Real.exp (-x)) := by
      rw [Real.exp_neg,← one_div]
      exact encloses_div one_sound (encloses_exp hX hx) hPos
    have he' : x ≤ (n:ℝ)*(p*s+(p*s)^2/2) := by
      dsimp [x]
      have hle : z+sigma hi*(z*z) ≤ z+(1/(2*(n:ℝ)))*(z*z) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hQ.2 (mul_nonneg hz0 hz0))
      refine hle.trans_eq ?_
      dsimp [z]
      field_simp [hnR.ne']
    have hreal : (1-p*s)^n ≤ Real.exp (-x) :=
      (power_le_exp_quadratic hp0 hps n).trans (Real.exp_le_exp.mpr (by linarith only [he']))
    have hE := choose_bounds zero_sound hP (pow_nonneg (sub_nonneg.mpr hps) n) hreal
    simpa only [nodeDecay,if_neg he,combine,zero,nat,zero_mul] using hE

private theorem node_sound {lo n : ℕ} {hi : Option ℕ} (hlo : 0<lo) (hg : groupContains lo hi n)
    {p v : ℝ} (hp : 0<p) (hp1 : p ≤ 1) (hv : v∈Set.Icc (0:ℝ) 1)
    {B F V : Bounds} (hB : Encloses B ((n:ℝ)*p)) (hF : Encloses F (occupied n p))
    (hV : Encloses V v) : gridValue (nodeLower lo hi B F V) ≤ lossAt n p v := by
  have hn := hlo.trans_le hg.1
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  let S := div V (add one B)
  let s := stepSize n p*v
  let D := nodeDenom S F
  have hPos : 0 < (add one B).lower := by change 0<scale+B.lower; norm_num [scale]
  have hS : Encloses S s := by
    change Encloses (div V (add one B)) ((1+(n:ℝ)*p)⁻¹*v)
    rw [mul_comm,← div_eq_mul_inv]
    exact encloses_div hV (encloses_add one_sound hB) hPos
  have hs0 : 0 ≤ s := PositiveInterval.nonneg hS
  have hs1 : s<1 := (mul_le_mul_of_nonneg_left hv.2 (step_in_unit hn hp).1.le).trans_lt
    (by simpa using (step_in_unit hn hp).2)
  have hz : (n:ℝ)*p*s ≤ 1 := by
    have hb : 0 ≤ (n:ℝ)*p := mul_nonneg hnR.le hp.le
    have hc : (n:ℝ)*p*v ≤ (n:ℝ)*p := by simpa using mul_le_mul_of_nonneg_left hv.2 hb
    dsimp [s,stepSize]
    rw [show (n:ℝ)*p*((1+(n:ℝ)*p)⁻¹*v) = ((n:ℝ)*p*v)/(1+(n:ℝ)*p) by ring]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hc])
  have hF0 := (occupied_bounds hn hp hp1).1
  have hd : Encloses D ((1-s)*occupied n p) :=
    encloses_mul (encloses_subNonneg one_sound hS hs1.le) hF
  have hl := loss_nonneg hn hp hp1 hv
  by_cases h0 : D.lower=0
  · simpa only [nodeLower,S,D,h0,if_true,gridValue,Nat.cast_zero,zero_div] using hl
  · let P := nodeDecay lo hi (mul B S)
    have hP : Encloses P ((1-p*s)^n) := decay_sound hlo hg hp hp1 hs0 hs1.le (encloses_mul hB hS) hz
    have hps : p*s ≤ 1 := (mul_le_mul_of_nonneg_left hs1.le hp.le).trans (by simpa using hp1)
    have hP1 : (1-p*s)^n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hps) (sub_le_self _ (mul_nonneg hp.le hs0))
    have he : lossAt n p v = (1-(1-p*s)^n-s*occupied n p)/((1-s)*occupied n p) := loss_eq hn hp hp1 hv
    have hnum : s*occupied n p ≤ 1-(1-p*s)^n := by
      rw [he] at hl
      have hsD := (le_div_iff₀ (mul_pos (sub_pos.mpr hs1) hF0)).mp hl
      exact sub_nonneg.mp (by simpa only [zero_mul] using hsD)
    have hR := encloses_subNonneg (encloses_subNonneg one_sound hP hP1) (encloses_mul hS hF) hnum
    have hV' := lower_sound (encloses_div hR hd (Nat.pos_of_ne_zero h0))
    rw [← he] at hV'
    simpa only [nodeLower,S,D,P,if_neg h0] using hV'

private theorem feedback_lower_sound {lo n : ℕ} {hi : Option ℕ} (hlo : 0<lo) (hg : groupContains lo hi n)
    {p : ℝ} (hp : 0<p) (hp1 : p ≤ 1) {B F : Bounds} (hB : Encloses B ((n:ℝ)*p))
    (hF : Encloses F (occupied n p)) {q : ℕ} (hq : gridValue q ≤ twiceOccupied n p) :
    gridValue (feedbackLower lo hi B F q) ≤ twiceOccupied n p*rejection n p := by
  have hn := hlo.trans_le hg.1
  by_cases hz : F.lower=0 ∨ q=0
  · simpa only [feedbackLower,hz,if_true,gridValue,Nat.cast_zero,zero_div] using (correction_bounds hn hp hp1).1
  · let V := div one (nat 2)
    let mid := gridPoint (nodeLower lo hi B F V)
    let top := gridPoint (nodeLower lo hi B F one)
    let z := (add (div mid (nat 2)) (div top (nat 4))).lower
    have hV : Encloses V ((1:ℝ)/2) := by
      exact encloses_div one_sound (encloses_nat 2) (natural_lower_pos (by decide))
    have hm := node_sound hlo hg hp hp1 (v:=1/2) (by norm_num) hB hF hV
    have ht := node_sound hlo hg hp hp1 (v:=1) (by norm_num) hB hF one_sound
    have hM := encloses_div (gridPoint_sound (nodeLower lo hi B F V)) (encloses_nat 2) (natural_lower_pos (by decide) : 0 < (nat 2).lower)
    have hT := encloses_div (gridPoint_sound (nodeLower lo hi B F one)) (encloses_nat 4) (natural_lower_pos (by decide) : 0 < (nat 4).lower)
    have hZ : gridValue z ≤ rejection n p := (lower_sound (encloses_add hM hT)).trans
      ((add_le_add (div_le_div_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 2))
        (div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 4))).trans (rejection_quadrature hn hp hp1))
    have hMul := lower_sound (encloses_mul (gridPoint_sound q) (gridPoint_sound z))
    have h := hMul.trans (mul_le_mul hq hZ (gridValue_nonneg z) (probability_bounds hn hp.le hp1).1)
    simpa only [feedbackLower,if_neg hz,V,mid,top,z] using h

private theorem box_sound {lo n a b : ℕ} {hi : Option ℕ} (hlo : 3 ≤ lo) (hgroup : groupContains lo hi n)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (ha : gridValue a ≤ (n : ℝ)*p)
    (hb : (n : ℝ)*p ≤ gridValue b) (hb15 : b ≤ 15*scale)
    (hbox : boxCheck lo hi a b = true) : ratio n p ≤ (176:ℝ)/125 := by
  let F := combine (hi.elim (poissonOccupied (gridPoint a)) (occupancyAt (gridPoint a)))
      (occupancyAt (gridPoint b) lo)
  let σ : ℝ := hi.elim 0 (fun n => 1/(2*(n : ℝ)))
  let q := qAtBox lo hi a
  let C := feedbackLower lo hi ⟨a,b⟩ F q
  have hlo0 : 0 < lo := by omega
  have hn : 0 < n := hlo0.trans_le hgroup.1
  have hn2 : 2 ≤ n := (by omega : 2 ≤ lo).trans hgroup.1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hiGood (m : ℕ) (hm : hi=some m) : 0 < m := hn.trans_le (hgroup.2 m hm)
  have hF : Encloses F (occupied n p) := f_at_box hlo0 hgroup hp.le hp1 ha hb hb15
  have hFcap : F.upper ≤ scale := Nat.min_le_right _ _
  have hc : 0 ≤ σ ∧ σ ≤ 1/2 ∧ σ ≤ 1/(2*(n : ℝ)) := by
    cases hi with
    | none => exact ⟨le_rfl,by norm_num [σ],by positivity⟩
    | some m =>
      have hm := hiGood m rfl
      have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
      have hmR : (n : ℝ) ≤ m := by exact_mod_cast hgroup.2 m rfl
      change 0 ≤ 1/(2*(m : ℝ)) ∧ 1/(2*(m : ℝ)) ≤ 1/2 ∧
        1/(2*(m : ℝ)) ≤ 1/(2*(n : ℝ))
      refine ⟨by positivity, ?_, ?_⟩
      · exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hm1])
      · exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hmR])
  have target (c : ℕ) (hc1 : c ≤ scale) (hc₂ : gridValue c ≤ twiceOccupied n p*rejection n p)
      (he : endpointCheck F.upper c hi = true) : ratio n p ≤ (176:ℝ)/125 :=
    ratio_le_of_endpoint hn2 hp hp1 hc.1 hc.2.1 hc.2.2 (gridValue_nonneg c) hc₂
      (by norm_num) (upper_sound hF) (exponent_grid_sound hFcap hc1 hiGood he)
  have hD := correction_bounds hn hp hp1
  change (if endpointCheck F.upper 0 hi then true else endpointCheck F.upper C hi) = true at hbox
  by_cases he : endpointCheck F.upper 0 hi = true
  · exact target 0 (Nat.zero_le _) (by simpa only [gridValue,Nat.cast_zero,zero_div] using hD.1) he
  · have ha32 : gridValue a ≤ 32 := by
      have hb' : gridValue b ≤ (15:ℝ) := (gridValue_mono hb15).trans_eq (gridValue_nat_scaled 15)
      linarith only [ha,hb,hb']
    have hC : gridValue C ≤ twiceOccupied n p*rejection n p :=
      feedback_lower_sound hlo0 hgroup hp hp1 (interval_bounds a b ha hb) hF (q_at_box hlo hgroup hp hp1 ha ha32)
    have hC1 : C ≤ scale := by
      have h := (div_le_iff₀ gridScale_pos).mp (hC.trans hD.2)
      have h' : (C : ℝ) ≤ (scale : ℝ) := by simpa only [one_mul] using h
      exact_mod_cast h'
    exact target C hC1 hC (by simpa only [he,Bool.false_eq_true,if_false] using hbox)

private theorem bound_one {p : ℝ} (hp : 0 < p) : ratio 1 p ≤ (176:ℝ)/125 := by
  have he : ratio 1 p = 1 := by simp [ratio,twiceOccupied,occupied,mass,hp.ne']
  rw [he]
  norm_num

private theorem bound_two {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) : ratio 2 p ≤ (176:ℝ)/125 := by
  let F := occupied 2 p
  let Z := F+twiceOccupied 2 p*rejection 2 p
  have hF := occupied_bounds (n:=2) (by decide) hp hp1
  have hD := correction_bounds (n:=2) (by decide) hp hp1
  have hZF : F ≤ Z := le_add_of_nonneg_right hD.1
  have hZ2 : Z ≤ 2 := (add_le_add hF.2 hD.2).trans (by norm_num)
  have hf : 0 ≤ 1-Z/2 := by linarith only [hZ2]
  have hpow : (1-Z/2)^2 ≤ (1-F/2)^2 :=
    pow_le_pow_left₀ hf (by linarith only [hZF]) 2
  have hV : (3/4)*F ≤ 1-(1-Z/2)^2 := by
    have h : 0 ≤ F*(1-F) := mul_nonneg hF.1.le (sub_nonneg.mpr hF.2)
    nlinarith only [h,hpow]
  have hpos : 0 < 1-(1-Z/2)^2 := (mul_pos (by norm_num) hF.1).trans_le hV
  calc
    ratio 2 p ≤ 4/3 := by
      change F/(1-(1-Z/2)^2) ≤ 4/3
      apply (div_le_iff₀ hpos).mpr
      linarith only [hV]
    _ ≤ _ := by norm_num

private theorem tailEndpoint : endpointCheck scale (scale/4) none = true := by decide +kernel

private theorem bound_tail {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hb : 15 ≤ (n : ℝ)*p) : ratio n p ≤ (176:ℝ)/125 := by
  have hC : (1/4:ℝ) ≤ twiceOccupied n p*rejection n p := tail_correction hp hp1 hb
  have he := exponent_grid_sound (le_refl scale) (Nat.div_le_self _ _) (by simp) tailEndpoint
  have hQuarter : gridValue (scale/4) = (1/4:ℝ) := by norm_num [gridValue,scale]
  simp only [Option.elim,gridValue_scale,hQuarter] at he
  exact ratio_le_of_endpoint hn hp hp1 (by norm_num) (by norm_num) (by positivity)
    (by norm_num) hC (by norm_num) (occupied_bounds (by omega) hp hp1).2 he

private theorem bound_group {lo n : ℕ} {hi : Option ℕ} (hlo : 3 ≤ lo) (hgroup : groupContains lo hi n)
    (hv : verifyGroup lo hi = true) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hb : (n : ℝ)*p ≤ 15) : ratio n p ≤ (176:ℝ)/125 := by
  let L := ((hi.getD 15).min 15)*scale
  have hL : L ≤ 15*scale := Nat.mul_le_mul_right _ (min_le_right _ _)
  have hmean : (n : ℝ)*p ≤ gridValue L := by
    rw [show L=(hi.getD 15).min 15 * scale from rfl,gridValue_nat_scaled,Nat.cast_min]
    apply le_min _ hb
    cases hi with
    | none => exact hb
    | some m =>
      have hm : (n : ℝ) ≤ m := by exact_mod_cast hgroup.2 m rfl
      have he : (n:ℝ)*p ≤ n := by simpa using mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      exact he.trans hm
  have hmean0 : gridValue 0 ≤ (n : ℝ)*p := by unfold gridValue; simp; positivity
  apply verify_covers (P:=fun x => x = (n : ℝ)*p → ratio n p ≤ (176:ℝ)/125)
    (fun a b _ hbL hBox _ ha' hb' hEq => ?_) 15 0 L (Nat.zero_le _) le_rfl hv
      ((n : ℝ)*p) hmean0 hmean rfl
  rw [hEq] at ha' hb'
  exact box_sound hlo hgroup hp hp1 ha' hb' (hbL.trans hL) hBox

private def GroupChecks : Prop :=
  (verifyGroup 3 (some 3) = true) ∧
  (verifyGroup 4 (some 4) = true) ∧
  (verifyGroup 5 (some 5) = true) ∧
  (verifyGroup 6 (some 6) = true) ∧
  (verifyGroup 7 (some 7) = true) ∧
  (verifyGroup 8 (some 8) = true) ∧
  (verifyGroup 9 (some 9) = true) ∧
  (verifyGroup 10 (some 10) = true) ∧
  (verifyGroup 11 (some 11) = true) ∧
  (verifyGroup 12 (some 12) = true) ∧
  (verifyGroup 13 (some 13) = true) ∧
  (verifyGroup 14 (some 14) = true) ∧
  (verifyGroup 15 (some 15) = true) ∧
  (verifyGroup 16 (some 16) = true) ∧
  (verifyGroup 17 (some 17) = true) ∧
  (verifyGroup 18 (some 18) = true) ∧
  (verifyGroup 19 (some 19) = true) ∧
  (verifyGroup 20 (some 20) = true) ∧
  (verifyGroup 21 (some 24) = true) ∧
  (verifyGroup 25 (some 32) = true) ∧
  (verifyGroup 33 (some 48) = true) ∧
  (verifyGroup 49 (some 72) = true) ∧
  (verifyGroup 73 (some 110) = true) ∧
  (verifyGroup 111 (some 170) = true) ∧
  (verifyGroup 171 (some 270) = true) ∧
  (verifyGroup 271 (some 440) = true) ∧
  (verifyGroup 441 (some 720) = true) ∧
  (verifyGroup 721 (some 1200) = true) ∧
  (verifyGroup 1201 (some 2100) = true) ∧
  (verifyGroup 2101 none = true)

private theorem group_cover (h : GroupChecks) {n : ℕ} (hn : 3 ≤ n) :
    ∃ lo hi, 3 ≤ lo ∧ groupContains lo hi n ∧ verifyGroup lo hi = true := by
  rcases h with ⟨c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c25,c33,c49,c73,c111,c171,c271,c441,c721,c1201,c2101⟩
  by_cases h3 : n ≤ 3
  · refine ⟨3, (some 3), by decide, ⟨by omega, ?_⟩, c3⟩
    intro m hm
    cases hm
    exact h3
  by_cases h4 : n ≤ 4
  · refine ⟨4, (some 4), by decide, ⟨by omega, ?_⟩, c4⟩
    intro m hm
    cases hm
    exact h4
  by_cases h5 : n ≤ 5
  · refine ⟨5, (some 5), by decide, ⟨by omega, ?_⟩, c5⟩
    intro m hm
    cases hm
    exact h5
  by_cases h6 : n ≤ 6
  · refine ⟨6, (some 6), by decide, ⟨by omega, ?_⟩, c6⟩
    intro m hm
    cases hm
    exact h6
  by_cases h7 : n ≤ 7
  · refine ⟨7, (some 7), by decide, ⟨by omega, ?_⟩, c7⟩
    intro m hm
    cases hm
    exact h7
  by_cases h8 : n ≤ 8
  · refine ⟨8, (some 8), by decide, ⟨by omega, ?_⟩, c8⟩
    intro m hm
    cases hm
    exact h8
  by_cases h9 : n ≤ 9
  · refine ⟨9, (some 9), by decide, ⟨by omega, ?_⟩, c9⟩
    intro m hm
    cases hm
    exact h9
  by_cases h10 : n ≤ 10
  · refine ⟨10, (some 10), by decide, ⟨by omega, ?_⟩, c10⟩
    intro m hm
    cases hm
    exact h10
  by_cases h11 : n ≤ 11
  · refine ⟨11, (some 11), by decide, ⟨by omega, ?_⟩, c11⟩
    intro m hm
    cases hm
    exact h11
  by_cases h12 : n ≤ 12
  · refine ⟨12, (some 12), by decide, ⟨by omega, ?_⟩, c12⟩
    intro m hm
    cases hm
    exact h12
  by_cases h13 : n ≤ 13
  · refine ⟨13, (some 13), by decide, ⟨by omega, ?_⟩, c13⟩
    intro m hm
    cases hm
    exact h13
  by_cases h14 : n ≤ 14
  · refine ⟨14, (some 14), by decide, ⟨by omega, ?_⟩, c14⟩
    intro m hm
    cases hm
    exact h14
  by_cases h15 : n ≤ 15
  · refine ⟨15, (some 15), by decide, ⟨by omega, ?_⟩, c15⟩
    intro m hm
    cases hm
    exact h15
  by_cases h16 : n ≤ 16
  · refine ⟨16, (some 16), by decide, ⟨by omega, ?_⟩, c16⟩
    intro m hm
    cases hm
    exact h16
  by_cases h17 : n ≤ 17
  · refine ⟨17, (some 17), by decide, ⟨by omega, ?_⟩, c17⟩
    intro m hm
    cases hm
    exact h17
  by_cases h18 : n ≤ 18
  · refine ⟨18, (some 18), by decide, ⟨by omega, ?_⟩, c18⟩
    intro m hm
    cases hm
    exact h18
  by_cases h19 : n ≤ 19
  · refine ⟨19, (some 19), by decide, ⟨by omega, ?_⟩, c19⟩
    intro m hm
    cases hm
    exact h19
  by_cases h20 : n ≤ 20
  · refine ⟨20, (some 20), by decide, ⟨by omega, ?_⟩, c20⟩
    intro m hm
    cases hm
    exact h20
  by_cases h21 : n ≤ 24
  · refine ⟨21, (some 24), by decide, ⟨by omega, ?_⟩, c21⟩
    intro m hm
    cases hm
    exact h21
  by_cases h25 : n ≤ 32
  · refine ⟨25, (some 32), by decide, ⟨by omega, ?_⟩, c25⟩
    intro m hm
    cases hm
    exact h25
  by_cases h33 : n ≤ 48
  · refine ⟨33, (some 48), by decide, ⟨by omega, ?_⟩, c33⟩
    intro m hm
    cases hm
    exact h33
  by_cases h49 : n ≤ 72
  · refine ⟨49, (some 72), by decide, ⟨by omega, ?_⟩, c49⟩
    intro m hm
    cases hm
    exact h49
  by_cases h73 : n ≤ 110
  · refine ⟨73, (some 110), by decide, ⟨by omega, ?_⟩, c73⟩
    intro m hm
    cases hm
    exact h73
  by_cases h111 : n ≤ 170
  · refine ⟨111, (some 170), by decide, ⟨by omega, ?_⟩, c111⟩
    intro m hm
    cases hm
    exact h111
  by_cases h171 : n ≤ 270
  · refine ⟨171, (some 270), by decide, ⟨by omega, ?_⟩, c171⟩
    intro m hm
    cases hm
    exact h171
  by_cases h271 : n ≤ 440
  · refine ⟨271, (some 440), by decide, ⟨by omega, ?_⟩, c271⟩
    intro m hm
    cases hm
    exact h271
  by_cases h441 : n ≤ 720
  · refine ⟨441, (some 720), by decide, ⟨by omega, ?_⟩, c441⟩
    intro m hm
    cases hm
    exact h441
  by_cases h721 : n ≤ 1200
  · refine ⟨721, (some 1200), by decide, ⟨by omega, ?_⟩, c721⟩
    intro m hm
    cases hm
    exact h721
  by_cases h1201 : n ≤ 2100
  · refine ⟨1201, (some 2100), by decide, ⟨by omega, ?_⟩, c1201⟩
    intro m hm
    cases hm
    exact h1201
  refine ⟨2101, none, by decide, ⟨by omega, ?_⟩, c2101⟩
  intro _ h
  simp at h


theorem bound_with_certificate (h : GroupChecks) (n : ℕ) {p : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp1 : p ≤ 1) : ratio n p ≤ (176:ℝ)/125 := by
  by_cases hn' : n < 3
  · have hsmall : n=1 ∨ n=2 := by omega
    rcases hsmall with rfl | rfl
    · exact bound_one hp
    · exact bound_two hp hp1
  · have hn3 : 3 ≤ n := by omega
    by_cases hmean : 15 ≤ (n : ℝ)*p
    · exact bound_tail (by omega) hp hp1 hmean
    · obtain ⟨lo,hi,hlo,hgroup,hverify⟩ := group_cover h hn3
      exact bound_group hlo hgroup hverify hp hp1 (le_of_not_ge hmean)

private theorem groupChecksVerified : GroupChecks := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end BinomialCertificate

open OMA.S_mo_400670

private theorem sourceRatio_agrees (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) :
    sourceRatio n x = ratio n (1-x) := by
  let p := 1-x
  have hp : 0 < p := sub_pos.mpr hx.2
  have hp1 : p ≤ 1 := sub_le_self _ hx.1
  have hf0 : occupied n p ≠ 0 := (BinomialRatio.occupied_bounds hn hp hp1).1.ne'
  have hf : occupied n p = 1-x^n := by
    change 1-(1-(1-x))^n = 1-x^n
    rw [show (1:ℝ)-(1-x)=x by ring]
  have hm : mass n p 1 = (n:ℝ)*x^(n-1)*p := by
    unfold mass p
    rw [Nat.choose_one_right,pow_one,show (1:ℝ)-(1-x)=x by ring]
    ring
  have hsum := BinomialRatio.zero_moment n p
  simp only [BinomialRatio.positiveMoment,Nat.choose_zero_right,Nat.cast_one,mul_one] at hsum
  change (∑ j ∈ range n, mass n p (j+1)) = occupied n p at hsum
  have he : rejection n p = 1-acceptance n p := by
    unfold rejection acceptance
    simp only [mul_sub,mul_one,sum_sub_distrib,hsum]
    rw [sub_div,div_self hf0]
  change (1-x^n)/(1-(1-((1-x^n)+((1-x^n)-(n:ℝ)*x^(n-1)*p)*(1-acceptance n p))/n)^n) = ratio n p
  unfold ratio twiceOccupied
  rw [he,hm,hf]

theorem OMA.solution : type_of% @OMA.S_mo_400670.main := by
  intro n hn x hx
  rw [sourceRatio_agrees n hn hx]
  exact BinomialCertificate.bound_with_certificate BinomialCertificate.groupChecksVerified n hn
    (sub_pos.mpr hx.2) (sub_le_self _ hx.1)
