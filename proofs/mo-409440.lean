import OMAStatements.S_mo_409440

open OMA.S_mo_409440 MeasureTheory ProbabilityTheory
namespace GaussianApprox

theorem exp_quad (u : ℝ) : |Real.exp u - (1+u+u^2/2)| ≤ |u|^3 * Real.exp |u| := by
  have H := Complex.norm_exp_sub_sum_le_norm_mul_exp (u : ℂ) 3
  rw [← Complex.ofReal_exp] at H
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at H
  exact_mod_cast H

theorem pdf_integral (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    ∫ x, gammaPDFReal a r x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (gammaPDFReal_nonneg ha hr))
      (measurable_gammaPDFReal a r).aestronglyMeasurable]
  change (∫⁻ x, gammaPDF a r x).toReal = 1
  simp [lintegral_gammaPDF_eq_one ha hr]

theorem pdf_integrable (a r : ℝ) (ha : 0 < a) (hr : 0 < r) : Integrable (gammaPDFReal a r) := by
  by_contra hn
  have he := integral_undef hn
  rw [pdf_integral a r ha hr] at he
  norm_num at he

theorem pdf_step (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    x * gammaPDFReal a r x = (a/r) * gammaPDFReal (a+1) r x := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · simp [gammaPDFReal,hx.not_ge]
  · simp [gammaPDFReal,Real.zero_rpow ha.ne']
  · simp only [gammaPDFReal,if_pos hx.le,add_sub_cancel_right,
      Real.rpow_add hr,Real.rpow_one,Real.Gamma_add_one ha.ne']
    have hxpow : x^(a-1) * x = x^a := by rw [← Real.rpow_add_one hx.ne']; congr 1; ring
    field_simp [hr.ne',ha.ne',(Real.Gamma_pos_of_pos ha).ne']
    linear_combination hxpow

noncomputable def raw (a r : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => raw a r k * ((a+k)/r)

theorem pdf_pow (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (k : ℕ) (x : ℝ) :
    gammaPDFReal a r x * x^k = raw a r k * gammaPDFReal (a+k) r x := by
  induction k with
  | zero => simp [raw]
  | succ k ih =>
    rw [pow_succ,← mul_assoc,ih,mul_assoc,mul_comm (gammaPDFReal _ _ _) x,
        pdf_step (a+k) r (by positivity) hr x,raw,Nat.cast_succ]
    ring_nf

theorem raw_moments (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    Integrable (fun x : ℝ => x^k) (gammaMeasure a r) ∧
    ∫ x : ℝ, x^k ∂gammaMeasure a r = raw a r k := by
  have hm : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  have ht : ∀ᵐ x ∂(volume : Measure ℝ), gammaPDF a r x < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hh (x : ℝ) : (gammaPDF a r x).toReal • x^k =
      raw a r k * gammaPDFReal (a+k) r x := by
    simpa [gammaPDF,ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _),smul_eq_mul] using pdf_pow a r ha hr k x
  constructor
  · rw [gammaMeasure,integrable_withDensity_iff_integrable_smul' hm ht]
    simp_rw [hh]
    exact (pdf_integrable (a+k) r (by positivity) hr).const_mul _
  · rw [gammaMeasure,integral_withDensity_eq_integral_toReal_smul hm ht]
    simp_rw [hh]
    rw [integral_const_mul,pdf_integral _ _ (by positivity) hr,mul_one]

theorem central_six (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => (x-1)^6) (gammaMeasure a a) ∧
    (∫ x : ℝ, (x-1)^6 ∂gammaMeasure a a) = (15*a^2 + 130*a + 120)/a^5 := by
  let μ := gammaMeasure a a
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure ha ha
  have int (k : ℕ) := (raw_moments a a ha ha k).1
  have val (k : ℕ) := (raw_moments a a ha ha k).2
  have decomp (x : ℝ) : (x-1)^6 =
      x^6 - 6*x^5 + 15*x^4 - 20*x^3 + 15*x^2 - 6*x^1 + 1 := by ring
  change Integrable _ μ ∧ ∫ x : ℝ, (x-1)^6 ∂μ = _
  have ints (k : ℕ) : Integrable (fun x : ℝ => x^k) μ := int k
  simp_rw [decomp]
  constructor
  · fun_prop (disch := assumption)
  · rw [integral_add,integral_sub,integral_add,integral_sub,integral_add,integral_sub]
    all_goals try (fun_prop (disch := assumption))
    simp only [integral_const_mul,integral_const,probReal_univ,one_smul,μ,val,raw]
    norm_num
    field_simp
    ring

noncomputable def w (f : ℝ → ℝ) (x : ℝ) := f x * Real.exp (-(x^2)/2)

theorem weighted (f : ℝ → ℝ) (c : ℝ) (hf : ∀ x, |f x| ≤ Real.exp (c*x^2/2))
    (s x : ℝ) (hs : s ≤ (1-c)/4) :
    |w f x| * Real.exp (s*x^2) ≤ Real.exp (-((1-c)/4)*x^2) := by
  rw [w,abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (c*x^2/2) * Real.exp (-(x^2)/2) * Real.exp (s*x^2) := by gcongr; exact hf x
    _ ≤ _ := by
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg x)]

theorem polyGaussian (b : ℝ) (hb : 0 < b) (k : ℕ) :
    Integrable (fun x : ℝ => x^(2*k) * Real.exp (-b*x^2)) := by
  simpa only [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq hb (s:=((2*k : ℕ):ℝ)) (by have := Nat.cast_nonneg (α:=ℝ) (2*k); linarith)

theorem wm_int (f : ℝ → ℝ) (mf : Measurable f) (c : ℝ) (hc : c < 1)
    (hf : ∀ x, |f x| ≤ Real.exp (c*x^2/2)) (k : ℕ) :
    Integrable (fun x : ℝ => w f x * x^(2*k)) := by
  have hb : 0 < (1-c)/4 := by linarith
  apply (polyGaussian _ hb k).mono'
  · unfold w; fun_prop
  · apply ae_of_all; intro x
    have hh := weighted f c hf 0 x hb.le
    have hp : 0 ≤ x^(2*k) := by rw [pow_mul]; positivity
    change ‖w f x * x^(2*k)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp,mul_comm (x^_)]
    exact mul_le_mul_of_nonneg_right (by simpa using hh) hp

theorem scalar_error (f : ℝ → ℝ) (mf : Measurable f) (c : ℝ) (hc : c < 1)
    (hf : ∀ x, |f x| ≤ Real.exp (c*x^2/2)) :
    ∃ η L B : ℝ, 0 < η ∧ 0 < L ∧ 0 < B ∧ ∀ q : ℝ, |q-1| ≤ η →
      |factor f q - approx f q| ≤ L * |q-1|^3 ∧ |approx f q| ≤ B := by
  let b := (1-c)/4
  have hb : 0 < b := by dsimp [b]; linarith
  let G (x : ℝ) := x^6 * Real.exp (-b*x^2)
  have intG : Integrable G := polyGaussian b hb 3
  have posG (x) : 0 ≤ G x := by dsimp [G]; positivity
  let L := 1 + ∫ x, G x
  let B := 1 + |OMA.S_mo_409440.moment f 0| + |OMA.S_mo_409440.moment f 1| + |OMA.S_mo_409440.moment f 2|
  refine ⟨min (1/2) b,L,B,lt_min (by norm_num) hb,?_,?_,?_⟩
  · have hG : 0 ≤ ∫ x, G x := integral_nonneg posG
    dsimp [L]; linarith
  · dsimp [B]; positivity
  intro q hq
  have hq1 := (abs_le.mp (hq.trans (min_le_left _ _))).1
  have qpos : 0 < q := by linarith
  let h := (1-q⁻¹)/2
  have hh : |h| ≤ |q-1| := by
    have he : h = (q-1)/(2*q) := by dsimp [h]; field_simp <;> ring
    rw [he,abs_div,abs_of_pos (show 0<2*q by positivity),div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (abs_nonneg (q-1)) (show 0 ≤ 2*q-1 by linarith)]
  have hs : |h| ≤ b := hh.trans (hq.trans (min_le_right _ _))
  have hone : |h| ≤ 1 := (hh.trans (hq.trans (min_le_left _ _))).trans (by norm_num)
  let D := (Real.sqrt (2*Real.pi*q))⁻¹
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  have hD : D ≤ 1 := by
    have : 1 ≤ 2*Real.pi*q := by nlinarith [Real.pi_gt_three,mul_nonneg (Real.pi_pos.le) (show 0≤2*q-1 by linarith)]
    have hr : 1 ≤ Real.sqrt (2*Real.pi*q) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; simpa using this
    exact inv_le_one_of_one_le₀ hr
  let P (x : ℝ) := 1+h*x^2+(h*x^2)^2/2
  let U (x : ℝ) := w f x * Real.exp (h*x^2)
  let V (x : ℝ) := w f x * P x
  have hu : Integrable U := by
    apply (integrable_exp_neg_mul_sq hb).mono'
    · unfold U w; fun_prop
    · apply ae_of_all; intro x
      rw [Real.norm_eq_abs,show U x = _ from rfl,abs_mul,abs_of_pos (Real.exp_pos _)]
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)) (weighted f c hf |h| x hs)
      exact mul_le_mul_of_nonneg_right (le_abs_self h) (sq_nonneg x)
  have vid (x) : V x = w f x*x^(2*0) + h*(w f x*x^(2*1)) + h^2/2*(w f x*x^(2*2)) := by
    dsimp [V,P]; ring
  have ints := wm_int f mf c hc hf
  have hv : Integrable V := by
    change Integrable (fun x => V x)
    simp_rw [vid]; exact ((ints 0).add ((ints 1).const_mul h)).add ((ints 2).const_mul _)
  have vint : ∫ x, V x = OMA.S_mo_409440.moment f 0 + h * OMA.S_mo_409440.moment f 1 + h^2/2 * OMA.S_mo_409440.moment f 2 := by
    simp_rw [vid]
    rw [integral_add, integral_add,integral_const_mul,integral_const_mul]
    · rfl
    · exact ints 0
    · exact (ints 1).const_mul _
    · exact (ints 0).add ((ints 1).const_mul h)
    · exact (ints 2).const_mul _
  have fid (x : ℝ) : f x * Real.exp (-(x^2)/(2*q)) = U x := by
    dsimp [U,w,h]; rw [mul_assoc,← Real.exp_add]; congr 2; field_simp; ring
  have re (x : ℝ) : |U x-V x| ≤ |h|^3 * G x := by
    change |w f x * Real.exp _ - w f x * P x| ≤ _
    rw [← mul_sub,abs_mul]
    have e := exp_quad (h*x^2)
    change |Real.exp _-P x| ≤ _ at e
    calc
      _ ≤ |w f x| * (|h*x^2|^3 * Real.exp |h*x^2|) := mul_le_mul_of_nonneg_left e (abs_nonneg _)
      _ = (|h|^3*x^6) * (|w f x| * Real.exp (|h| *x^2)) := by rw [abs_mul,abs_of_nonneg (sq_nonneg x)]; ring
      _ ≤ (|h|^3*x^6) * Real.exp (-b*x^2) := by gcongr; exact weighted f c hf |h| x hs
      _ = _ := by dsimp [G]; ring
  constructor
  · have eq : factor f q - approx f q = D * ∫ x, U x - V x := by
      unfold factor approx; simp_rw [fid]; rw [integral_sub hu hv,vint]; dsimp [D,h]; ring
    rw [eq,abs_mul,abs_of_nonneg hD₀]
    have h₁ : |∫ x, U x-V x| ≤ ∫ x, |h|^3*G x := by
      refine le_trans (abs_integral_le_integral_abs) ?_
      exact integral_mono (hu.sub hv).abs (intG.const_mul _) re
    rw [integral_const_mul] at h₁
    calc
      _ ≤ 1 * (|h|^3 * ∫ x, G x) := mul_le_mul hD h₁ (abs_nonneg _) (by norm_num)
      _ ≤ L * |q-1|^3 := by
        dsimp [L]; rw [one_mul,mul_comm (1+_)]
        gcongr; linarith
  · change |D * _| ≤ B
    rw [abs_mul,abs_of_nonneg hD₀]
    calc
      _ ≤ 1 * (|OMA.S_mo_409440.moment f 0| + |h| * |OMA.S_mo_409440.moment f 1| + (|h|^2/2)*|OMA.S_mo_409440.moment f 2|) := by
        apply mul_le_mul hD _ (abs_nonneg _) (by norm_num)
        let m := OMA.S_mo_409440.moment f
        have h₁ := abs_add_le (m 0 + h*m 1) (h^2/2*m 2)
        have h₂ := abs_add_le (m 0) (h*m 1)
        simp only [abs_mul,abs_div,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h₁ h₂
        change |m 0 + h*m 1 + h^2/2*m 2| ≤ _
        dsimp only [m] at h₁ h₂ ⊢
        linarith
      _ ≤ B := by
        have hs2 : |h|^2 ≤ 1 := by nlinarith [sq_nonneg (1-|h|),mul_nonneg (sub_nonneg.mpr hone) (add_nonneg (abs_nonneg h) zero_le_one)]
        dsimp [B]; nlinarith [mul_nonneg (sub_nonneg.mpr hone) (abs_nonneg (OMA.S_mo_409440.moment f 1)),
          mul_nonneg (show 0≤1-|h|^2/2 by linarith) (abs_nonneg (OMA.S_mo_409440.moment f 2))]

theorem outer_bound {N : ℕ} (a p : Fin N → ℝ) :
    let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 a
    let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 p
    ‖outer a - outer p‖ ≤ 2 * ‖v‖ * ‖u-v‖ + ‖u-v‖^2 := by
  intro u v
  have eq : outer a - outer p =
      InnerProductSpace.rankOne ℝ (u-v) u + InnerProductSpace.rankOne ℝ v (u-v) := by
    change InnerProductSpace.rankOne ℝ u u - InnerProductSpace.rankOne ℝ v v = _
    simp only [map_sub,ContinuousLinearMap.sub_apply]; abel
  rw [eq]
  refine (norm_add_le ..).trans ?_
  simp only [InnerProductSpace.norm_rankOne]
  have hu : ‖u‖ ≤ ‖u-v‖ + ‖v‖ := by simpa using norm_add_le (u-v) v
  nlinarith [mul_le_mul_of_nonneg_left hu (norm_nonneg (u-v))]

noncomputable def noise {N : ℕ} (q : Fin N → ℝ) := (N:ℝ) * ∑ i, (q i-1)^6

theorem deterministic (f : ℝ → ℝ) (η L B : ℝ) (hη : 0 < η) (hL : 0 < L) (hB : 0 < B)
    (hs : ∀ q : ℝ, |q-1| ≤ η → |factor f q-approx f q| ≤ L*|q-1|^3 ∧ |approx f q| ≤ B)
    (ε : ℝ) (hε : 0 < ε) : ∃ t : ℝ, 0 < t ∧ ∀ (N : ℕ), 1 ≤ N → ∀ q : Fin N → ℝ,
      noise q < t → ‖outer (fun i => factor f (q i)) - outer (fun i => approx f (q i))‖ < ε := by
  let F (z : ℝ) := 2*B*L*Real.sqrt z + L^2*z
  have hc : ContinuousAt F 0 := by unfold F; fun_prop
  obtain ⟨r,hr,hclose⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨min r (η^6),lt_min hr (by positivity),?_⟩
  intro N hN q hq
  let S := ∑ i, (q i-1)^6
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn : S ≤ noise q := by change S ≤ N*S; nlinarith [mul_nonneg (sub_nonneg.mpr hN') hS]
  have hqη (i) : |q i-1| ≤ η := by
    have H : (q i-1)^6 ≤ S := Finset.single_le_sum (f:=fun i => (q i-1)^6) (fun _ _ => by positivity) (Finset.mem_univ i)
    apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) hη.le
    rw [Even.pow_abs (by decide : Even 6)]; exact H.trans (hn.trans (hq.le.trans (min_le_right _ _)))
  let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i => factor f (q i))
  let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i => approx f (q i))
  have hv : ‖v‖^2 ≤ (N:ℝ)*B^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin N, B^2 := Finset.sum_le_sum fun i _ => by
        change (approx f (q i))^2 ≤ B^2; rw [← sq_abs]; gcongr; exact (hs _ (hqη i)).2
      _ = _ := by simp
  have hd : ‖u-v‖^2 ≤ L^2*S := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ i, (L*|q i-1|^3)^2 := Finset.sum_le_sum fun i _ => by
        change (factor f (q i)-approx f (q i))^2 ≤ _; rw [← sq_abs]; gcongr; exact (hs _ (hqη i)).1
      _ = _ := by
        dsimp [S]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl
        intro i _; rw [mul_pow,← pow_mul,Even.pow_abs (by decide : Even (3*2))]
  have hnoise : 0 ≤ noise q := hS.trans hn
  have hcross : ‖v‖ * ‖u-v‖ ≤ B*L*Real.sqrt (noise q) := by
    have hm := mul_le_mul hv hd (sq_nonneg _) (by positivity : 0 ≤ (N:ℝ)*B^2)
    have sq := Real.sq_sqrt hnoise
    have hp : (‖v‖ * ‖u-v‖)^2 ≤ (B*L*Real.sqrt (noise q))^2 := by
      simp only [mul_pow,sq]
      change _ ≤ B^2*L^2*((N:ℝ)*S)
      nlinarith only [hm]
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hp
  have hc' := hclose (x:=noise q) (by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hnoise]; exact hq.trans_le (min_le_left _ _))
  have hF : F (noise q) < ε := by
    simpa [F,Real.dist_eq,abs_of_nonneg (by positivity : 0 ≤ 2*B*L*Real.sqrt (noise q)+L^2*noise q)] using hc'
  refine lt_of_le_of_lt (outer_bound _ _) (lt_of_le_of_lt ?_ hF)
  change 2*‖v‖*‖u-v‖ + ‖u-v‖^2 ≤ _
  dsimp [F]
  nlinarith [mul_le_mul_of_nonneg_left hn (sq_nonneg L)]

end GaussianApprox

theorem OMA.solution : type_of% @OMA.S_mo_409440.main := by
  classical
  intro f mf c hc hf ε hε
  obtain ⟨η,L,B,hη,hL,hB,hs⟩ := GaussianApprox.scalar_error f mf c hc hf
  obtain ⟨t,ht,good⟩ := GaussianApprox.deterministic f η L B hη hL hB hs ε hε
  refine ⟨2120/t,by positivity,?_⟩
  intro d N hd hN
  let a := (d:ℝ)/2
  have ha₁ : 1 ≤ a := by
    dsimp [a]
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one ha₁
  let γ := gammaMeasure a a
  letI : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure ha ha
  let μ := Measure.pi fun _ : Fin N => γ
  have hi := (GaussianApprox.central_six a ha).1
  have hv := (GaussianApprox.central_six a ha).2
  have mp (i : Fin N) : MeasurePreserving (fun q : Fin N → ℝ => q i) μ γ :=
    measurePreserving_eval _ i
  have ii (i : Fin N) : Integrable (fun q : Fin N → ℝ => (q i-1)^6) μ :=
    (mp i).integrable_comp_of_integrable hi
  have vi (i : Fin N) : (∫ q, (q i-1)^6 ∂μ) = (15*a^2+130*a+120)/a^5 := by
    have hh := integral_map (μ:=μ) (mp i).measurable.aemeasurable (f:=fun x : ℝ => (x-1)^6)
      (by fun_prop)
    rw [(mp i).map_eq] at hh
    exact hh.symm.trans hv
  have ig : Integrable (GaussianApprox.noise (N:=N)) μ :=
    (integrable_finsetSum _ (fun i _ => ii i)).const_mul _
  have mg : (∫ q, GaussianApprox.noise q ∂μ) ≤ 2120*(N:ℝ)^2/(d:ℝ)^3 := by
    have hnum : 15*a^2+130*a+120 ≤ 265*a^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ha₁) ha.le,sq_nonneg (a-1)]
    have hc' : (15*a^2+130*a+120)/a^5 ≤ 2120/(d:ℝ)^3 := by
      calc
        _ ≤ (265*a^2)/a^5 := div_le_div_of_nonneg_right hnum (by positivity)
        _ = _ := by dsimp [a]; field_simp; ring
    simp only [GaussianApprox.noise,integral_const_mul,integral_finsetSum _ (fun i _ => ii i),
      vi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    calc
      _ ≤ (N:ℝ)*((N:ℝ)*(2120/(d:ℝ)^3)) := by gcongr
      _ = _ := by ring
  have hnon : 0 ≤ᵐ[μ] GaussianApprox.noise := ae_of_all _ fun q => by unfold GaussianApprox.noise; positivity
  have mark := mul_meas_ge_le_integral_of_nonneg hnon ig t
  change μ _ ≤ _
  refine (measure_mono (t:= {q : Fin N → ℝ | t ≤ GaussianApprox.noise q}) ?_).trans ?_
  · intro q hq; by_contra! h
    exact (not_lt_of_ge hq) (good N hN q (lt_of_not_ge h))
  · rw [← ofReal_measureReal (μ:=μ) (s:={q | t ≤ GaussianApprox.noise q})]
    apply ENNReal.ofReal_le_ofReal
    have he := (le_div_iff₀ ht).mpr (by simpa [mul_comm] using mark.trans mg)
    exact he.trans_eq (by ring)
