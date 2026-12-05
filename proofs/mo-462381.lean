import OMAStatements.S_mo_462381

namespace OMA.NeumannEvolution

open OMA.S_mo_462381 Set MeasureTheory Filter Real
open scoped ContDiff Topology Laplacian Gradient ENNReal Interval

private noncomputable def len := π/2
private theorem len_pos : 0<len := by unfold len; linarith [pi_pos]
private noncomputable def rho (x : ℝ) := x*(x-len)
private def react (s : ℝ) := |s|-1
private noncomputable def path (t : ℝ) (_ : ℝ) := exp (-t)-1

private theorem closed_domain : {x | rho x ≤ 0} = Icc 0 len := by
  ext x
  change x*(x-len) ≤ 0 ↔ 0 ≤ x ∧ x ≤ len
  rw [mul_nonpos_iff]
  constructor
  · rintro (⟨hx,hm⟩ | ⟨hx,hm⟩)
    · exact ⟨hx,by linarith⟩
    · linarith [len_pos]
  · rintro ⟨hx,hm⟩; exact Or.inl ⟨hx,by linarith⟩
private theorem open_domain : {x | rho x < 0} = Ioo 0 len := by
  ext x
  change x*(x-len) < 0 ↔ 0 < x ∧ x < len
  rw [mul_neg_iff]
  constructor
  · rintro (⟨hx,hm⟩ | ⟨hx,hm⟩)
    · exact ⟨hx,by linarith⟩
    · linarith [len_pos]
  · rintro ⟨hx,hm⟩; exact Or.inl ⟨hx,by linarith⟩
private theorem boundary {x : ℝ} (h : rho x=0) : x=0 ∨ x=len :=
  (mul_eq_zero.mp h).imp_right sub_eq_zero.mp
private theorem rho_grad (x : ℝ) : gradient rho x = (x-len)+x := by
  rw [gradient_eq_deriv']
  have hd : HasDerivAt rho ((x-len)+x) x := by
    unfold rho; simpa [Pi.mul_def] using (hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const len)
  exact hd.deriv
private theorem reg {x : ℝ} (h : rho x=0) : gradient rho x ≠ 0 := by
  rw [rho_grad]; rcases boundary h with rfl|rfl <;> linarith [len_pos]
private theorem flux_zero {w : ℝ → ℝ} (h : NoFlux rho w) : deriv w 0=0 ∧ deriv w len=0 := by
  have h₀ := h 0 (by simp [rho])
  have hL := h len (by simp [rho])
  rw [fderiv_eq_deriv_mul,rho_grad] at h₀ hL
  exact ⟨(mul_eq_zero.mp h₀).resolve_right (by linarith [len_pos]),
    (mul_eq_zero.mp hL).resolve_right (by linarith [len_pos])⟩
private theorem lap_real (w : ℝ → ℝ) (x : ℝ) : (Δ w) x = deriv (deriv w) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real]
  simp [iteratedDeriv_succ]

private theorem unique_steady {W : ℝ → ℝ} (h : Steady rho react W) :
    EqOn (fun _ => (1:ℝ)) W {x | rho x ≤ 0} := by
  obtain ⟨smooth,⟨B,bound⟩,eqn,flux⟩ := h
  have dW : Differentiable ℝ W := smooth.differentiable (by decide)
  have sw : ContDiff ℝ 1 (deriv W) := (smooth.of_le (show (1:WithTop ℕ∞)+1 ≤ 2 by decide)).deriv'
  have ddW := sw.differentiable (by decide)
  have second (x : ℝ) (hx : x ∈ Ioo 0 len) : deriv (deriv W) x = 1-W x := by
    have ox : rho x<0 := show x ∈ {x | rho x < 0} from open_domain ▸ hx
    have e := eqn x ox
    rw [lap_real,react,abs_of_nonneg (bound x ox.le).1] at e
    linarith
  let F := fun x => (W x-1)*cos x-deriv W x*sin x
  let H := fun x => (W x-1)*sin x+deriv W x*cos x
  have constF (x : ℝ) (hx : x ∈ Ioo 0 len) : deriv F x=0 := by
    have q := (((dW x).hasDerivAt.sub_const 1).mul (hasDerivAt_cos x)).sub
      ((ddW x).hasDerivAt.mul (hasDerivAt_sin x))
    change deriv ((fun x => W x-1)*cos - deriv W*sin) x=0
    rw [q.deriv,second x hx]; ring
  have constH (x : ℝ) (hx : x ∈ Ioo 0 len) : deriv H x=0 := by
    have q := (((dW x).hasDerivAt.sub_const 1).mul (hasDerivAt_sin x)).add
      ((ddW x).hasDerivAt.mul (hasDerivAt_cos x))
    change deriv ((fun x => W x-1)*sin + deriv W*cos) x=0
    rw [q.deriv,second x hx]; ring
  have cF : Continuous F := ((smooth.continuous.sub continuous_const).mul continuous_cos).sub
    (sw.continuous.mul continuous_sin)
  have cH : Continuous H := ((smooth.continuous.sub continuous_const).mul continuous_sin).add
    (sw.continuous.mul continuous_cos)
  have constant {v : ℝ → ℝ} (cv : Continuous v) (dv : Differentiable ℝ v)
      (z : ∀ x ∈ Ioo 0 len, deriv v x=0) {x : ℝ} (hx : x∈Icc 0 len) : v x=v 0 := by
    rcases eq_or_lt_of_le hx.1 with e|e
    · rw [←e]
    obtain ⟨c,hc,hm⟩ := exists_deriv_eq_slope v e cv.continuousOn dv.differentiableOn
    rw [z c ⟨hc.1,hc.2.trans_le hx.2⟩] at hm
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hm.symm).resolve_right (by linarith))
  obtain ⟨n₀,nL⟩ := flux_zero flux
  have difF : Differentiable ℝ F := ((dW.sub_const 1).mul differentiable_cos).sub
    (ddW.mul differentiable_sin)
  have difH : Differentiable ℝ H := ((dW.sub_const 1).mul differentiable_sin).add
    (ddW.mul differentiable_cos)
  have endF := constant cF difF constF (show len ∈ Icc 0 len from ⟨len_pos.le,le_rfl⟩)
  have W₀ : W 0=1 := sub_eq_zero.mp (by simpa [F,len,nL,show deriv W (π/2)=0 from nL] using endF.symm)
  rw [closed_domain]
  intro x hx
  have p := constant cF difF constF hx
  have q := constant cH difH constH hx
  simp [F,W₀] at p
  simp [H,W₀,n₀] at q
  change 1=W x
  linear_combination -(cos x)*p-(sin x)*q + (W x-1)*(Real.sin_sq_add_cos_sq x)


private noncomputable def dt (J : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ J p (1,0)
private theorem time_has {J : ℝ × ℝ → ℝ} (h : Differentiable ℝ J) (t x : ℝ) :
    HasDerivAt (fun s => J (s,x)) (dt J (t,x)) t := by
  have curve : HasDerivAt (fun s : ℝ => (s,x)) (1,0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (h (t,x)).hasFDerivAt.comp_hasDerivAt t curve

private theorem dt_cont {J : ℝ × ℝ → ℝ} (h : ContDiff ℝ 1 J) : Continuous (dt J) :=
  (h.continuous_fderiv (by decide)).clm_apply continuous_const

private theorem integral_time {J : ℝ × ℝ → ℝ} (h : ContDiff ℝ 1 J) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in 0..len, J (s,x)) (∫ x in 0..len, dt J (t,x)) t := by
  have hc : IsCompact ((Icc (t-1) (t+1)) ×ˢ Icc 0 len) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (dt_cont h).continuousOn
  have cont (s : ℝ) : Continuous (fun x => J (s,x)) := h.continuous.comp (continuous_const.prodMk continuous_id)
  have cont' (s : ℝ) : Continuous (fun x => dt J (s,x)) := (dt_cont h).comp (continuous_const.prodMk continuous_id)
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun s x => J (s,x)) (F':=fun s x => dt J (s,x)) (bound:=fun _ => M)
    (Icc_mem_nhds (show t-1<t by linarith) (show t<t+1 by linarith))
    (.of_forall fun s => (cont s).aestronglyMeasurable) ((cont t).intervalIntegrable _ _)
    (cont' t).aestronglyMeasurable _ intervalIntegrable_const _).2
  · filter_upwards with x hx s hs
    rw [uIoc_of_le len_pos.le] at hx
    exact hM (s,x) ⟨hs,⟨hx.1.le,hx.2⟩⟩
  · filter_upwards with x _ s _
    exact time_has (h.differentiable (by decide)) s x

private theorem no_growth {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (zero : ∀ x ∈ Icc 0 len, w (0,x)=0)
    (edge : ∀ t > 0, deriv (fun x => w (t,x)) 0=0 ∧ deriv (fun x => w (t,x)) len=0)
    (energy : ∀ t > 0, ∀ x ∈ Ioo 0 len, w (t,x)*dt w (t,x) ≤
      w (t,x)*deriv (deriv (fun z => w (t,z))) x+w (t,x)^2) :
    ∀ t ≥ 0, ∀ x ∈ Icc 0 len, w (t,x)=0 := by
  let J := fun p => w p^2
  let A := fun t => ∫ x in 0..len, J (t,x)
  let G := fun t => exp (-2*t)*A t
  have sJ : ContDiff ℝ 1 J := (hw.of_le (by decide)).pow 2
  have dA (t : ℝ) : HasDerivAt A (∫ x in 0..len, dt J (t,x)) t := integral_time sJ t
  have dtJ (t x : ℝ) : dt J (t,x)=2*w (t,x)*dt w (t,x) := by
    have z := (time_has (hw.differentiable (by decide)) t x).pow 2
    have v := time_has (sJ.differentiable (by decide)) t x
    simpa [J] using v.unique z
  have row (t : ℝ) : ContDiff ℝ 2 (fun x => w (t,x)) := hw.comp (contDiff_const.prodMk contDiff_id)
  have rate (t : ℝ) (ht : 0<t) : (∫ x in 0..len, dt J (t,x)) ≤ 2*A t := by
    let v := fun x => w (t,x)
    have sv : ContDiff ℝ 2 v := row t
    have sd : ContDiff ℝ 1 (deriv v) := (sv.of_le (show (1:WithTop ℕ∞)+1≤2 by decide)).deriv'
    have sdd : Continuous (deriv (deriv v)) := sd.continuous_deriv (by decide)
    have integ (g : ℝ → ℝ) (h : Continuous g) := h.intervalIntegrable (μ:=volume) 0 len
    have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u:=v) (v:=deriv v) (a:=0) (b:=len)
      (fun x _ => (sv.differentiable (by decide) x).hasDerivAt)
      (fun x _ => (sd.differentiable (by decide) x).hasDerivAt)
      (integ _ sd.continuous) (integ _ sdd)
    change (∫ x in 0..len, v x*deriv (deriv v) x) = _ at parts
    have ⟨el,er⟩ := edge t ht
    change deriv v 0=0 at el; change deriv v len=0 at er
    rw [el,er] at parts
    have flowCont : Continuous (fun x => dt J (t,x)) := (dt_cont sJ).comp (continuous_const.prodMk continuous_id)
    have cv : Continuous (fun x => v x*deriv (deriv v) x) := sv.continuous.mul sdd
    have cv₂ : Continuous (fun x => v x^2) := sv.continuous.pow 2
    have cmp : (∫ x in 0..len, dt J (t,x)) ≤ ∫ x in 0..len, 2*(v x*deriv (deriv v) x+v x^2) := by
      apply intervalIntegral.integral_mono_ae_restrict len_pos.le (integ _ flowCont) (integ _ (continuous_const.mul (cv.add cv₂)))
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards [volume.ae_ne len,volume.ae_ne (0:ℝ)] with x hne hn hx
      have z := energy t ht x ⟨lt_of_le_of_ne hx.1 hn.symm,lt_of_le_of_ne hx.2 hne⟩
      change dt J (t,x) ≤ 2*(v x*deriv (deriv v) x+v x^2)
      rw [dtJ]; dsimp only [v] at *; linarith
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (integ _ cv) (integ _ cv₂)] at cmp
    have nonneg : 0 ≤ ∫ x in 0..len, deriv v x*deriv v x :=
      intervalIntegral.integral_nonneg len_pos.le (fun x _ => mul_self_nonneg _)
    change _ ≤ 2*(∫ x in 0..len, v x^2)
    linarith only [cmp,parts,nonneg]
  have dG (t : ℝ) : HasDerivAt G
      ((-2*exp (-2*t))*A t+exp (-2*t)*(∫ x in 0..len, dt J (t,x))) t := by
    have ex := ((hasDerivAt_id t).const_mul (-2)).exp
    apply (ex.mul (dA t)).congr_deriv
    simp only [id_eq,mul_one]; ring
  have decrease : AntitoneOn G (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t _ => (dG t).continuousAt.continuousWithinAt)
    · intro t _; exact (dG t).differentiableAt.differentiableWithinAt
    intro t ht
    rw [interior_Ici] at ht
    rw [(dG t).deriv]
    nlinarith [mul_le_mul_of_nonneg_left (rate t ht) (exp_pos (-2*t)).le]
  have initial : A 0 = 0 := by
    change (∫ x in 0..len, w (0,x)^2) = 0
    calc _ = ∫ x in 0..len, (0:ℝ) := by
           apply intervalIntegral.integral_congr
           intro x hx
           rw [uIcc_of_le len_pos.le] at hx
           change w (0,x)^2 = 0
           rw [zero x hx]; norm_num
         _ = 0 := by simp
  intro t ht x hx
  have h := decrease (show (0:ℝ) ∈ Ici (0:ℝ) by simp) ht ht
  change exp (-2*t)*A t ≤ exp (-2*0)*A 0 at h
  rw [initial,mul_zero] at h
  by_contra ne
  have pos : 0<A t := intervalIntegral.integral_pos len_pos ((row t).continuous.pow 2).continuousOn
    (fun z _ => sq_nonneg _) ⟨x,hx,sq_pos_of_ne_zero ne⟩
  exact (not_lt_of_ge h) (mul_pos (exp_pos _) pos)

private theorem path_time (t x : ℝ) : HasDerivAt (fun s => path s x) (-exp (-t)) t := by
  simpa [path] using ((hasDerivAt_id t).neg.exp.sub_const 1)

private theorem path_nonpos {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : path t x ≤ 0 := by
  unfold path
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  linarith

private theorem path_ok : Evolves rho react (fun _ => 0) path := by
  refine ⟨?_,⟨1,?_⟩,?_,?_,?_⟩
  · change ContDiff ℝ 2 (fun p : ℝ × ℝ => exp (-p.1)-1)
    fun_prop
  · intro t ht x hx
    rw [abs_of_nonpos (path_nonpos ht x)]
    unfold path; linarith [exp_pos (-t)]
  · intro x hx; simp [path]
  · intro t ht x hx
    rw [lap_real,(path_time t x).deriv,react,abs_of_nonpos (path_nonpos ht.le x)]
    change -exp (-t) - deriv (deriv (fun _ : ℝ => exp (-t)-1)) x = -(exp (-t)-1)-1
    simp
  · intro t ht x hx
    change fderiv ℝ (fun _ : ℝ => exp (-t)-1) x (gradient rho x)=0
    simp

private theorem steady_one : Steady rho react (fun _ => 1) := by
  refine ⟨contDiff_const,⟨1,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩,?_,?_⟩
  · intro x hx; rw [lap_real]; simp [react]
  · intro x hx; simp

private theorem distance_react (a b : ℝ) : |react a-react b| ≤ |a-b| := by
  simpa [react] using abs_abs_sub_abs_le_abs_sub a b

private theorem unique_path {v : ℝ → ℝ → ℝ} (hv : Evolves rho react (fun _ => 0) v) :
    ∀ t ≥ 0, EqOn (path t) (v t) {x | rho x ≤ 0} := by
  obtain ⟨sv,_,vzero,veqn,vflux⟩ := hv
  let w := fun p : ℝ × ℝ => v p.1 p.2 - path p.1 p.2
  have sw : ContDiff ℝ 2 w := sv.sub path_ok.1
  have dx (t : ℝ) : deriv (fun z => w (t,z)) = deriv (v t) :=
    deriv_sub_const_fun (exp (-t)-1)
  have eqzero : ∀ t ≥ 0, ∀ x ∈ Icc 0 len, w (t,x)=0 := by
    apply no_growth sw
    · intro x hx
      have cx : rho x ≤ 0 := show x ∈ {x | rho x ≤ 0} from closed_domain ▸ hx
      simp [w,vzero x cx,path]
    · intro t ht
      rw [dx]; exact flux_zero (vflux t ht)
    · intro t ht x hx
      have ox : rho x < 0 := show x ∈ {x | rho x < 0} from open_domain ▸ hx
      have a := time_has (sv.differentiable (by decide)) t x
      change HasDerivAt (fun s => v s x) _ t at a
      have dw := (time_has (sw.differentiable (by decide)) t x).unique (a.sub (path_time t x))
      have ev := veqn t ht x ox
      rw [lap_real,a.deriv] at ev
      have ep : -exp (-t) = react (path t x) := by
        rw [react,abs_of_nonpos (path_nonpos ht.le x),path]; ring
      rw [ep] at dw
      have hmul : w (t,x)*(react (v t x)-react (path t x)) ≤ w (t,x)^2 := calc
        _ ≤ |w (t,x)*(react (v t x)-react (path t x))| := le_abs_self _
        _ = |w (t,x)| * |react (v t x)-react (path t x)| := abs_mul _ _
        _ ≤ |w (t,x)| * |w (t,x)| := mul_le_mul_of_nonneg_left (distance_react _ _) (abs_nonneg _)
        _ = w (t,x)^2 := by rw [←sq, sq_abs]
      have vt : dt (Function.uncurry v) (t,x)=deriv (deriv (v t)) x+react (v t x) := by linarith only [ev]
      rw [dx,dw,vt]
      linarith only [hmul]
  intro t ht x hx
  rw [closed_domain] at hx
  exact (sub_eq_zero.mp (eqzero t ht x hx)).symm

end OMA.NeumannEvolution

open OMA.NeumannEvolution OMA.S_mo_462381 Set MeasureTheory Filter
open scoped ContDiff Topology Gradient ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462381.main) := by
  intro claim
  have lip : LipschitzWith 1 react := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Real.dist_eq] using distance_react x y
  have h := claim ℝ volume rho react (fun _=>0) (fun _=>1) path
    (by unfold rho; fun_prop) (fun x => reg) (by rw [open_domain]; exact isConnected_Ioo len_pos)
    ⟨1,lip⟩ ⟨0,by simp⟩ path_ok (fun v => unique_path) steady_one (fun W => unique_steady)
  rw [open_domain] at h
  have bound : ∀ᶠ t : ℝ in atTop, volume (Ioo 0 len) ≤
      ∫⁻ x in Ioo 0 len, ENNReal.ofReal ((path t x-1)^2) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    calc volume (Ioo 0 len) = ∫⁻ _ in Ioo 0 len, (1:ℝ≥0∞) := by simp
         _ ≤ _ := by
           apply lintegral_mono
           intro x
           change 1 ≤ ENNReal.ofReal ((path t x-1)^2)
           rw [← ENNReal.ofReal_one]
           apply ENNReal.ofReal_le_ofReal
           nlinarith [path_nonpos ht x,sq_nonneg (path t x)]
  have bad : volume (Ioo 0 len) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds h bound
  rw [Real.volume_Ioo,sub_zero] at bad
  exact (not_lt_of_ge bad) (ENNReal.ofReal_pos.mpr len_pos)
