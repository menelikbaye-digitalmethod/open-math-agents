import OMAStatements.S_mo_425562

namespace RadialOperators
open scoped RealInnerProductSpace Topology
open InnerProductSpace ContinuousLinearMap Filter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- This rank-one operator sends x to v and has norm ‖v‖/‖x‖ when x is nonzero.
noncomputable def patch (x v : E) : E →L[ℝ] E := (‖x‖^2)⁻¹ • rankOne ℝ v x

theorem patch_norm (x v : E) : ‖patch x v‖ = ‖x‖⁻¹ * ‖v‖ := by
  simp only [patch,norm_smul,Real.norm_eq_abs,abs_inv,abs_pow,abs_norm,norm_rankOne]
  by_cases h : x = 0
  · simp [h]
  · field_simp [norm_ne_zero_iff.mpr h]

theorem patch_self {x v : E} (hz : x = 0 → v = 0) : patch x v x = v := by
  by_cases h : x = 0
  · simp [h,hz h,patch]
  · simp [patch,rankOne_apply, smul_smul, norm_ne_zero_iff.mpr h]

theorem patch_adj_self [CompleteSpace E] {x v : E} (h : ⟪v,x⟫ = 0) : (patch x v).adjoint x = 0 := by
  simp [patch,rankOne_apply,h]

theorem patch_away {v : E → E} {x : E} (hx : x ≠ 0) (hv : ContinuousAt v x) :
    ContinuousAt (fun y => patch y (v y)) x := by
  unfold patch
  exact ((continuousAt_id.norm.pow 2).inv₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))).smul
    (((rankOne ℝ (E := E) (F := E)).continuous.continuousAt.comp hv).clm_apply continuousAt_id)

theorem patch_cont {v : E → E} (away : ∀ x ≠ 0, ContinuousAt v x)
    (small : Tendsto (fun x => ‖x‖⁻¹ * ‖v x‖) (𝓝 0) (𝓝 0)) :
    Continuous (fun x => patch x (v x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x = 0
  · subst x
    change Tendsto _ _ (𝓝 (patch (0 : E) (v 0)))
    rw [show patch (0 : E) (v 0) = 0 by simp [patch],tendsto_zero_iff_norm_tendsto_zero]
    simpa only [patch_norm] using small
  · exact patch_away h (away x h)

theorem represent {f : E → E} (hf : Continuous f) (h0 : f 0 = 0)
    {D : E →L[ℝ] E} (hd : HasFDerivAt f D 0) :
    ∃ L : E → (E →L[ℝ] E), Continuous L ∧ L 0 = D ∧ ∀ x, L x x = f x := by
  let v (x : E) := f x-D x
  have small : Tendsto (fun x => ‖x‖⁻¹ * ‖v x‖) (𝓝 0) (𝓝 0) := by
    simpa [v,h0] using hasFDerivAt_iff_tendsto.mp hd
  refine ⟨fun x => D + patch x (v x), continuous_const.add (patch_cont (fun _ _ => (hf.sub D.continuous).continuousAt) small),?_,?_⟩
  · simp [patch]
  · intro x
    have eq := patch_self (x := x) (v := v x) (by intro h; simp [v,h,h0])
    simp [eq,v]

theorem positive_at_zero {L : E → (E →L[ℝ] E)} (cont : Continuous L)
    (pos : ∀ x, 0 ≤ ⟪L x x,x⟫) (v : E) : 0 ≤ ⟪L 0 v,v⟫ := by
  have c : Continuous (fun t : ℝ => ⟪L (t • v) v,v⟫) :=
    ((cont.comp (continuous_id.smul continuous_const)).clm_apply continuous_const).inner continuous_const
  have lim := (c.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [zero_smul] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
  have ht' : 0 < t := ht
  have e := pos (t • v)
  simp only [map_smul,real_inner_smul_left,real_inner_smul_right] at e
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right e ht') ht'

theorem radius_error {p q e s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (he : 0 ≤ e)
    (hs : 0 ≤ s) (h : |p-q^2| ≤ e*s^2) : |Real.sqrt p-q| ≤ Real.sqrt e*s := by
  have a := Real.sq_sqrt hp
  have b := Real.sq_sqrt he
  have pe := (abs_le.mp h).2
  have qe := (abs_le.mp h).1
  have se := Real.sqrt_nonneg e
  have sp := Real.sqrt_nonneg p
  have esq : (Real.sqrt e*s)^2=e*s^2 := by rw [mul_pow,b]
  rcases le_total q (Real.sqrt p) with hq' | hq'
  · rw [abs_of_nonneg (sub_nonneg.mpr hq')]
    nlinarith [mul_nonneg hq (sub_nonneg.mpr hq'),mul_nonneg se hs,
      sq_nonneg (Real.sqrt e*s-(Real.sqrt p-q))]
  · rw [abs_of_nonpos (sub_nonpos.mpr hq')]
    nlinarith [mul_nonneg sp (sub_nonneg.mpr hq'),mul_nonneg se hs,
      sq_nonneg (Real.sqrt e*s-(q-Real.sqrt p))]

open scoped MatrixOrder in
theorem positive_root {n : ℕ}
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hd : ∀ y, 0 ≤ ⟪D y,y⟫) :
    ∃ R : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ y, 0 ≤ ⟪R y,y⟫) ∧ ∀ y, ‖R y‖^2 = ⟪D y,y⟫ := by
  let e := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
  let S := (1/2 : ℝ) • (D + D.adjoint)
  have radial y : ⟪S y,y⟫ = ⟪D y,y⟫ := by
    simp only [S, smul_apply, add_apply, real_inner_smul_left, inner_add_left, adjoint_inner_left]
    rw [real_inner_comm y (D y)]
    ring
  have sym : IsSelfAdjoint S := by
    exact (show IsSelfAdjoint (1/2 : ℝ) by simp [IsSelfAdjoint]).smul (IsSelfAdjoint.add_star_self D)
  have spos : S.IsPositive := isPositive_def'.mpr ⟨sym,fun y => by
    simpa [reApplyInnerSelf_apply,radial] using hd y⟩
  have matrixPos : (e.symm S).PosSemidef := Matrix.isPositive_toEuclideanLin_iff.mp (by
    change ((e (e.symm S)).toLinearMap).IsPositive
    simpa using spos.toLinearMap)
  let r := CFC.sqrt (e.symm S)
  have rpos : r.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (e.symm S))
  let R := e r
  have rp : R.IsPositive := by
    apply (isPositive_toLinearMap_iff R).mp
    exact Matrix.isPositive_toEuclideanLin_iff.mpr rpos
  have sq : R.adjoint * R = S := by
    change star (e r) * e r = S
    rw [← map_star, ← map_mul, (CFC.sqrt_nonneg (e.symm S)).star_eq,
      CFC.sqrt_mul_sqrt_self _ matrixPos.nonneg, e.apply_symm_apply]
  refine ⟨R,fun y => rp.inner_nonneg_left y,fun y => ?_⟩
  rw [← radial,← sq,mul_apply_eq_comp,adjoint_inner_left,real_inner_self_eq_norm_sq]

theorem normed_correction {L : E → (E →L[ℝ] E)} (cont : Continuous L) (D R : E →L[ℝ] E)
    (l0 : L 0 = D) (rpos : ∀ x, 0 ≤ ⟪R x,x⟫)
    (rq : ∀ x, ‖R x‖^2 = ⟪D x,x⟫) (pos : ∀ x, 0 ≤ ⟪L x x,x⟫) :
    ∃ B : E → (E →L[ℝ] E), Continuous B ∧ B 0 = R ∧ ∀ x, ‖B x x‖^2 = ⟪L x x,x⟫ := by
  let p (x : E) := ⟪L x x,x⟫
  let e (x : E) := ‖L x-D‖
  -- The quadratic term makes v nonzero away from the origin. Rescale v to
  -- length √p, then lift the difference from R x by the rank-one correction.
  let v (x : E) := R x + ‖x‖ • x
  let w (x : E) := (Real.sqrt (p x)/‖v x‖) • v x
  have cp : Continuous p := (cont.clm_apply continuous_id).inner continuous_id
  have ce : Continuous e := (cont.sub continuous_const).norm
  have cv : Continuous v := R.continuous.add (continuous_id.norm.smul continuous_id)
  have nz {x : E} (hx : x ≠ 0) : v x ≠ 0 := by
    intro h
    have ip := congrArg (fun z : E => ⟪z,x⟫) h
    simp only [v,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,inner_zero_left] at ip
    have := mul_pos (norm_pos_iff.mpr hx) (sq_pos_of_pos (norm_pos_iff.mpr hx))
    linarith [rpos x]
  have wn (x : E) : ‖w x‖ = Real.sqrt (p x) := by
    by_cases hx : x = 0
    · simp [hx,w,v,p]
    · rw [show ‖w x‖ = |Real.sqrt (p x) / ‖v x‖| * ‖v x‖ by exact norm_smul _ _,
        abs_of_nonneg (by positivity),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (nz hx))]
  have estimate x : ‖w x-R x‖ ≤ (Real.sqrt (e x)+2*‖x‖)*‖x‖ := by
    by_cases hx : x = 0
    · simp [hx,w,v,p]
    have hv := norm_pos_iff.mpr (nz hx)
    have h1 : ‖w x-v x‖ = |Real.sqrt (p x)-‖v x‖| := by
      change ‖(Real.sqrt (p x)/‖v x‖) • v x-v x‖ = _
      rw [show (Real.sqrt (p x)/‖v x‖) • v x-v x =
          (Real.sqrt (p x)/‖v x‖-1) • v x by rw [sub_smul,one_smul],
        norm_smul,Real.norm_eq_abs]
      calc
        _ = |(Real.sqrt (p x)/‖v x‖-1)*‖v x‖| := by rw [abs_mul,abs_of_nonneg hv.le]
        _ = _ := by rw [sub_mul,div_mul_cancel₀ _ hv.ne',one_mul]
    have h2 : ‖v x-R x‖ = ‖x‖^2 := by simp [v,norm_smul,sq]
    have h3 : |p x-‖R x‖^2| ≤ e x*‖x‖^2 := by
      rw [rq]
      change |⟪L x x,x⟫-⟪D x,x⟫| ≤ _
      rw [← inner_sub_left]
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
        ((L x-D).le_opNorm x) (norm_nonneg x)).trans_eq (by dsimp [e]; ring))
    have h4 := radius_error (pos x) (norm_nonneg (R x)) (norm_nonneg (L x-D)) (norm_nonneg x) h3
    have h5 := abs_sub_le (Real.sqrt (p x)) ‖R x‖ ‖v x‖
    have h6 := abs_norm_sub_norm_le (v x) (R x)
    rw [abs_sub_comm ‖R x‖ ‖v x‖] at h5
    have h7 := norm_sub_le_norm_sub_add_norm_sub (w x) (v x) (R x)
    rw [h1,h2] at h7
    rw [h2] at h6
    nlinarith
  have away (x) (hx : x ≠ 0) : ContinuousAt (fun y => w y-R y) x :=
    (((cp.sqrt.continuousAt.div cv.norm.continuousAt (norm_ne_zero_iff.mpr (nz hx))).smul
      cv.continuousAt).sub R.continuous.continuousAt)
  have small : Tendsto (fun x => ‖x‖⁻¹ * ‖w x-R x‖) (𝓝 0) (𝓝 0) := by
    apply squeeze_zero (fun x => by positivity) (g := fun x => Real.sqrt (e x)+2*‖x‖)
    · intro x
      by_cases hx : x = 0
      · simp [hx,e,l0]
      · have h := mul_le_mul_of_nonneg_left (estimate x) (inv_nonneg.mpr (norm_nonneg x))
        rwa [mul_left_comm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx),mul_one] at h
    · have hc : Continuous (fun x : E => Real.sqrt (e x)+2*‖x‖) :=
        ce.sqrt.add (continuous_const.mul continuous_id.norm)
      simpa only [e,l0,sub_self,norm_zero,Real.sqrt_zero,mul_zero,add_zero] using hc.tendsto (0 : E)
  refine ⟨fun x => R+patch x (w x - R x),continuous_const.add (patch_cont away small),?_,?_⟩
  · simp [patch]
  · intro x
    have ew := patch_self (x := x) (v := w x-R x) (by rintro rfl; simp [w,v])
    simp only [add_apply,ew,add_sub_cancel]
    rw [wn,Real.sq_sqrt (pos x)]

theorem skew_finish [CompleteSpace E] {L B : E → (E →L[ℝ] E)} (cL : Continuous L) (cB : Continuous B)
    (D R : E →L[ℝ] E) (l0 : L 0 = D) (b0 : B 0 = R)
    (rq : ∀ y, ‖R y‖^2 = ⟪D y,y⟫) (bq : ∀ x, ‖B x x‖^2 = ⟪L x x,x⟫) :
    ∃ A : E → (E →L[ℝ] E), Continuous A ∧ (∀ x, A x x=L x x) ∧ ∀ x y, 0 ≤ ⟪A x y,y⟫ := by
  -- Replace the symmetric part by the Gram operator. The remaining error
  -- is perpendicular to x, so a skew-adjoint correction realizes it.
  let T (x : E) := D + (B x).adjoint * B x - R.adjoint * R
  have cT : Continuous T := (continuous_const.add ((adjoint.continuous.comp cB).mul cB)).sub continuous_const
  have t0 : T 0 = D := by simp [T,b0]
  have quad x y : ⟪T x y,y⟫ = ‖B x y‖^2 := by
    simp only [T,sub_apply,add_apply,mul_apply_eq_comp,inner_sub_left,inner_add_left,
      adjoint_inner_left,real_inner_self_eq_norm_sq]
    linarith [rq y]
  let v (x : E) := (L x-T x) x
  have cv : Continuous v := (cL.sub cT).clm_apply continuous_id
  have orth x : ⟪v x,x⟫ = 0 := by simp [v,inner_sub_left,quad,bq]
  let U (x : E) := patch x (v x)
  have cu : Continuous U := by
    apply patch_cont (fun _ _ => cv.continuousAt)
    apply squeeze_zero (fun x => by positivity) (g := fun x => ‖L x-T x‖)
    · intro x
      by_cases hx : x = 0
      · simp [hx]
      · have h := mul_le_mul_of_nonneg_left ((L x-T x).le_opNorm x) (inv_nonneg.mpr (norm_nonneg x))
        rwa [mul_left_comm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx),mul_one] at h
    · simpa [Pi.sub_apply,l0,t0] using (cL.sub cT).norm.tendsto (0 : E)
  refine ⟨fun x => T x + U x - (U x).adjoint,(cT.add cu).sub (adjoint.continuous.comp cu),?_,?_⟩
  · intro x
    have u := patch_self (x := x) (v := v x) (by rintro rfl; simp [v])
    simp only [U,sub_apply,add_apply,u,patch_adj_self (orth x),sub_zero]
    simp [v]
  · intro x y
    simp only [sub_apply,add_apply,inner_sub_left,inner_add_left,quad,adjoint_inner_left]
    rw [real_inner_comm y ((U x) y)]
    linarith [sq_nonneg ‖B x y‖]

end RadialOperators

open RadialOperators

theorem OMA.solution : type_of% @OMA.S_mo_425562.main := by
  intro n f hf f0 pos
  let D := fderiv ℝ f 0
  obtain ⟨L,cL,l0,lf⟩ := represent hf.continuous f0 ((hf.differentiable (by decide)).differentiableAt (x := 0)).hasFDerivAt
  have dp y := positive_at_zero cL (fun x => by rw [lf]; exact pos x) y
  rw [l0] at dp
  obtain ⟨R,rp,rq⟩ := positive_root D dp
  obtain ⟨B,cB,b0,bq⟩ := normed_correction cL D R l0 rp rq (fun x => by rw [lf]; exact pos x)
  obtain ⟨H,cH,hH,posH⟩ := skew_finish cL cB D R l0 b0 rq bq
  let e := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
  refine ⟨fun x => e.symm (H x),e.symm.toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv.continuous.comp cH,?_,?_⟩
  · intro x
    change e (e.symm _) x = _
    rw [e.apply_symm_apply,hH,lf]
  · intro x y
    change 0 ≤ inner ℝ (e (e.symm _) y) y
    rw [e.apply_symm_apply]
    exact posH _ _
