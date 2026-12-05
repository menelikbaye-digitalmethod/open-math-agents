import OMAStatements.S_mo_261133

open Polynomial Filter Set OMA.S_mo_261133
open scoped Topology


private theorem signProd (x y : ℝ) : Real.sign (x*y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy <;>
    simp [Real.sign_of_neg,Real.sign_of_pos, *, mul_neg_of_neg_of_pos,mul_neg_of_pos_of_neg,
      mul_pos_of_neg_of_neg,mul_pos]

private theorem stable {f : ℝ → ℝ} {x : ℝ} (hf : ContinuousAt f x) (h : f x ≠ 0) :
    ∀ᶠ y in 𝓝 x, Real.sign (f y)=Real.sign (f x) := by
  rcases h.lt_or_gt with h | h
  · filter_upwards [hf.eventually_lt_const h] with y hy
    rw [Real.sign_of_neg h,Real.sign_of_neg hy]
  · filter_upwards [hf.eventually_const_lt h] with y hy
    rw [Real.sign_of_pos h,Real.sign_of_pos hy]

private theorem factorRoot {P : ℝ[X]} {t : ℝ} (h : P.eval t=0) :
    ∃ Q : ℝ[X], P=(X-C t)*Q ∧ Q.eval t = P.derivative.eval t := by
  obtain ⟨Q,hQ⟩ := (dvd_iff_isRoot.mpr h : X-C t ∣ P)
  exact ⟨Q,hQ,by rw [hQ]; simp⟩

private abbrev recurs (p : ℕ → ℝ[X]) (m : ℕ) :=
  ∀ i, i+2 ≤ m → ∃ q : ℝ[X], p i = q*p (i+1)-p (i+2)

private theorem consecutive {p : ℕ → ℝ[X]} {m : ℕ} (hm : ∀ t : ℝ,(p m).eval t ≠ 0)
    (rec : recurs p m) (t : ℝ) {i : ℕ} (hi : i < m) (hz : (p (i+1)).eval t=0) :
    (p i).eval t ≠ 0 := by
  intro hi0
  have H (k : ℕ) (hk : i+k+1 ≤ m) : (p (i+k)).eval t=0 ∧ (p (i+k+1)).eval t=0 := by
    induction k with
    | zero => simpa using And.intro hi0 hz
    | succ k ih =>
      have ⟨h0,h1⟩ := ih (by omega)
      obtain ⟨q,hq⟩ := rec (i+k) (by omega)
      have := congrArg (eval t) hq
      simp only [eval_sub,eval_mul,h0,h1,mul_zero,zero_sub,zero_eq_neg] at this
      exact ⟨by simpa [Nat.add_assoc] using h1,by simpa [Nat.add_assoc] using this⟩
  have := (H (m-i-1) (by omega)).2
  rw [show i+(m-i-1)+1=m by omega] at this
  exact hm t this

private noncomputable def edge (p : ℕ → ℝ[X]) (m : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range m, Real.sign ((p i).eval x)*Real.sign ((p (i+1)).eval x)

private theorem jumpEdge {p : ℕ → ℝ[X]} {m : ℕ} (hm : ∀ t : ℝ,(p m).eval t ≠ 0)
    (rec : recurs p m) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, edge p m y-edge p m x =
      (Real.sign ((p 0).eval y)-Real.sign ((p 0).eval x))*Real.sign ((p 1).eval x) := by
  have localSign (i : ℕ) : ∀ᶠ y in 𝓝 x, (p i).eval x ≠ 0 → Real.sign ((p i).eval y)=Real.sign ((p i).eval x) := by
    by_cases h : (p i).eval x=0
    · simp [h]
    · simpa [h] using stable (p i).continuous.continuousAt h
  filter_upwards [(eventually_all_finset (Finset.range (m+1))).2 (fun i _ => localSign i)] with y h
  let u (i : ℕ) := Real.sign ((p i).eval x)
  let v (i : ℕ) := Real.sign ((p i).eval y)
  let A (i : ℕ) := (v i-u i)*u (i+1)
  have st {i : ℕ} (hi : i ≤ m) (nz : (p i).eval x ≠ 0) : v i = u i :=
    h i (Finset.mem_range.mpr (by omega)) nz
  have tel (i : ℕ) (hi : i < m) : v i*v (i+1)-u i*u (i+1) = A i-A (i+1) := by
    by_cases hz : (p (i+1)).eval x=0
    · have hnot : i+1 ≠ m := by rintro he; exact hm x (he ▸ hz)
      obtain ⟨q,hq⟩ := rec i (by omega)
      have rel := congrArg (eval x) hq
      simp only [eval_sub,eval_mul,hz,mul_zero,zero_sub] at rel
      have neg : u i = -u (i+2) := by dsimp [u]; rw [rel,Real.sign_neg]
      dsimp only [A]
      rw [st hi.le (consecutive hm rec x hi hz),neg]
      ring
    · dsimp only [A]
      rw [st (by omega) hz]
      ring
  change (∑ i ∈ Finset.range m, v i*v (i+1)) - (∑ i ∈ Finset.range m, u i*u (i+1)) = A 0
  rw [← Finset.sum_sub_distrib,Finset.sum_congr rfl (fun i hi => tel i (Finset.mem_range.mp hi))]
  rw [Finset.sum_range_sub']
  simp [A,st le_rfl (hm x)]

private noncomputable def rootSigns (P : ℝ[X]) (x : ℝ) :=
  ∑ t ∈ P.roots.toFinset, Real.sign (x-t)

private theorem jumpRoots {P : ℝ[X]} (hP : P ≠ 0) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, rootSigns P y-rootSigns P x = if P.eval x=0 then Real.sign (y-x) else 0 := by
  classical
  have H (t : ℝ) : ∀ᶠ y in 𝓝 x, t ≠ x → Real.sign (y-t)=Real.sign (x-t) := by
    by_cases h : t=x
    · simp [h]
    · simpa [h] using stable (f:=fun y => y-t) (by fun_prop) (sub_ne_zero.mpr (Ne.symm h))
  filter_upwards [(eventually_all_finset P.roots.toFinset).2 fun t _ => H t] with y hy
  unfold rootSigns
  rw [← Finset.sum_sub_distrib]
  split_ifs with h
  · rw [Finset.sum_eq_single x]
    · simp
    · intro t ht hn; rw [hy t ht hn,sub_self]
    · simp [mem_roots hP,h,IsRoot]
  · apply Finset.sum_eq_zero
    intro t ht
    have ne : t ≠ x := by rintro rfl; exact h (isRoot_of_mem_roots (Multiset.mem_toFinset.mp ht))
    rw [hy t ht ne,sub_self]

private theorem localCount {p : ℕ → ℝ[X]} {m : ℕ} (hm : ∀ t : ℝ,(p m).eval t ≠ 0)
    (rec : recurs p m) (der : p 1=(p 0).derivative) (hP : p 0 ≠ 0) :
    IsLocallyConstant (fun x => edge p m x-rootSigns (p 0) x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  by_cases hx : (p 0).eval x=0
  · have hm0 : 0 < m := by by_contra! h; exact hm x ((Nat.eq_zero_of_le_zero h) ▸ hx)
    have nz : (p 1).eval x ≠ 0 := fun h => consecutive hm rec x hm0 h hx
    obtain ⟨Q,hQ,valQ⟩ := factorRoot hx
    rw [← der] at valQ
    have snz := Real.sign_apply_eq_of_ne_zero _ nz
    filter_upwards [jumpEdge hm rec x,jumpRoots hP x,stable Q.continuous.continuousAt (valQ ▸ nz)] with y he hr hy
    rw [if_pos hx] at hr
    rw [hx,Real.sign_zero,sub_zero] at he
    have prod : Real.sign ((p 0).eval y)=Real.sign (y-x)*Real.sign ((p 1).eval x) := by
      rw [hQ,eval_mul,eval_sub,eval_X,eval_C,signProd,hy,valQ]
    rw [prod] at he
    rcases snz with hs | hs <;> rw [hs] at he <;> linarith
  · filter_upwards [jumpEdge hm rec x,jumpRoots hP x,stable (p 0).continuous.continuousAt hx] with y he hr hy
    rw [if_neg hx] at hr
    rw [hy,sub_self,zero_mul] at he
    linarith

private theorem rootDelta {P : ℝ[X]} {a b : ℝ} (hab : a<b) (ha : P.eval a ≠ 0) (hb : P.eval b ≠ 0) :
    rootSigns P b-rootSigns P a = 2*((withinRoots P a b).card:ℝ) := by
  classical
  unfold rootSigns withinRoots
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ t ∈ P.roots.toFinset, if a<t ∧ t<b then (2:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      have root := isRoot_of_mem_roots (Multiset.mem_toFinset.mp ht)
      have A : a ≠ t := fun e => ha (e ▸ root)
      have B : b ≠ t := fun e => hb (e ▸ root)
      rcases A.lt_or_gt with h | h <;> rcases B.lt_or_gt with h' | h'
      · simp [Real.sign_of_neg (sub_neg.mpr h'),Real.sign_of_neg (sub_neg.mpr h),h'.not_gt]
      · simp [Real.sign_of_pos (sub_pos.mpr h'),Real.sign_of_neg (sub_neg.mpr h),h,h']
        <;> norm_num
      · linarith
      · simp [Real.sign_of_pos (sub_pos.mpr h'),Real.sign_of_pos (sub_pos.mpr h),h.not_gt]
    _ = _ := by rw [← Finset.sum_filter]; simp [mul_comm]

private theorem pole {P : ℝ[X]} {t : ℝ} (hz : P.eval t=0) (nz : P.derivative.eval t ≠ 0) :
    ∃ δ : ℝ, 0<δ ∧ ∀ r : ℝ, 0<r → r ≤ δ →
      let S := P.map (algebraMap ℝ ℂ)
      (∮ z in C((t:ℂ),r), S.derivative.eval z / S.eval z) = 2*Real.pi*Complex.I := by
  obtain ⟨Q,hQ,eqQ⟩ := factorRoot hz
  let S := P.map (algebraMap ℝ ℂ)
  let T := Q.map (algebraMap ℝ ℂ)
  have fact : S=(X-C (t:ℂ))*T := by simp [S,T,hQ]
  have vt : T.eval (t:ℂ) ≠ 0 := by
    change eval ((algebraMap ℝ ℂ) t) (map (algebraMap ℝ ℂ) Q) ≠ 0
    rw [eval_map,eval₂_at_apply]
    exact (map_ne_zero (algebraMap ℝ ℂ)).mpr (eqQ ▸ nz)
  have ds : S.derivative.eval (t:ℂ)=T.eval (t:ℂ) := by rw [fact]; simp
  obtain ⟨δ,hd,hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (T.continuous.continuousAt.eventually_ne vt)
  refine ⟨δ,hd,?_⟩
  intro r hr hrδ
  change (∮ z in C((t:ℂ),r), S.derivative.eval z / S.eval z) = _
  have tn : ∀ z ∈ Metric.closedBall (t:ℂ) r, T.eval z ≠ 0 := fun z h =>
    hδ (Metric.closedBall_subset_closedBall hrδ h)
  let f (z : ℂ) := S.derivative.eval z / T.eval z
  have diff : DifferentiableOn ℂ f (Metric.closedBall (t:ℂ) r) :=
    S.derivative.differentiable.differentiableOn.div T.differentiable.differentiableOn tn
  calc
    _ = ∮ z in C((t:ℂ),r), (z-(t:ℂ))⁻¹ • f z := by
      apply circleIntegral.integral_congr hr.le
      intro z h
      change S.derivative.eval z / S.eval z = (z-(t:ℂ))⁻¹ • f z
      rw [show S.eval z=(z-(t:ℂ))*T.eval z by rw [fact]; simp]
      simp only [f,smul_eq_mul,div_eq_mul_inv,mul_inv_rev]
      ring
    _ = (2*Real.pi*Complex.I : ℂ) • f (t:ℂ) := diff.circleIntegral_sub_inv_smul (Metric.mem_ball_self hr)
    _ = _ := by simp [f,ds,vt]

theorem OMA.solution : type_of% @OMA.S_mo_261133.main := by
  intro p m a b hab ha hb der hm rec
  have hP : p 0 ≠ 0 := fun h => ha (by simp [h])
  have E := (localCount hm rec der hP).apply_eq_of_preconnectedSpace a b
  have R := rootDelta hab ha hb
  constructor
  · change ((m:ℝ)-edge p m a)/2-((m:ℝ)-edge p m b)/2 = _
    linarith
  · intro t ht
    have hz := isRoot_of_mem_roots (Multiset.mem_toFinset.mp (Finset.mem_filter.mp ht).1)
    have hm0 : 0 < m := by by_contra! h; exact hm t ((Nat.eq_zero_of_le_zero h) ▸ hz)
    exact pole hz (fun h => consecutive hm rec t hm0 (der ▸ h) hz)
