import OMAStatements.S_mo_487334

open OMA.S_mo_487334 Filter Set
open scoped Topology RealInnerProductSpace
namespace FiniteLyapunovBound

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private def quad (X : V →L[ℝ] V) (w:V) := ⟪X w,w⟫
private abbrev rightOp (A : V →L[ℝ] V) := 1-A
private abbrev leftOp (A : V →L[ℝ] V) := 1+A
private abbrev blend (A : V →L[ℝ] V) (d k:ℕ) := (leftOp A)^k*(rightOp A)^(d-k)

private theorem comm (A : V →L[ℝ] V) : Commute (leftOp A) (rightOp A) := by
  change (1+A)*(1-A)=(1-A)*(1+A)
  noncomm_ring

private theorem nextR (A : V →L[ℝ] V) {d k:ℕ} (h:k≤d) :
    blend A d k * rightOp A = blend A (d+1) k := by
  have E : d+1-k=(d-k)+1 := by omega
  simp only [blend,E,pow_succ,mul_assoc]

private theorem nextS (A : V →L[ℝ] V) (d k:ℕ) :
    blend A d k * leftOp A = blend A (d+1) (k+1) := by
  simp only [blend,Nat.add_sub_add_right,pow_succ]
  rw [mul_assoc,((comm A).symm.pow_left _).eq,← mul_assoc]

private theorem see (A : V →L[ℝ] V) (C : V →L[ℝ] Y) (d:ℕ) (v:V)
    (h : ∀ k≤d,C (blend A d k v)=0) : ∀ j≤d,C ((A^j) v)=0 := by
  induction d generalizing v with
  | zero =>
    intro j hj
    have H := h 0 le_rfl
    simp_all [blend]
  | succ d ih =>
    have pair (k:ℕ) (hk:k≤d) : C (blend A d k v)=0 ∧ C (blend A d k (A v))=0 := by
      have m := h k (by omega)
      have p := h (k+1) (by omega)
      rw [← nextR A hk] at m
      rw [← nextS A] at p
      simp only [ContinuousLinearMap.mul_apply,rightOp,leftOp,ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,map_add,map_sub] at m p
      have E : C (blend A d k v)=C (blend A d k (A v)) := sub_eq_zero.mp m
      have z : (2:ℝ) • C (blend A d k v)=0 := by
        change C (blend A d k v)+C (blend A d k (A v))=0 at p
        rw [← E] at p
        rwa [two_smul]
      have Z := (smul_eq_zero.mp z).resolve_left (by norm_num)
      exact ⟨Z,E ▸ Z⟩
    intro j hj
    cases j with
    | zero => exact ih v (fun k hk => (pair k hk).1) 0 (Nat.zero_le _)
    | succ j =>
      have e := ih (A v) (fun k hk => (pair k hk).2) j (by omega)
      simpa only [pow_succ,ContinuousLinearMap.mul_apply] using e

private theorem positive (A X : V →L[ℝ] V) (C : V →L[ℝ] Y)
    (stable : ∀ v,∃ z:ℝ→V,z 0=v ∧ (∀ t,HasDerivAt z (A (z t)) t) ∧ Tendsto z atTop (𝓝 0))
    (eq : ∀ v,⟪X (A v),v⟫ + ⟪X v,A v⟫ = -‖C v‖^2) (v:V) : 0 ≤ quad X v := by
  obtain ⟨z,hz,dz,lim⟩ := stable v
  have D (t:ℝ) : HasDerivAt (fun s => quad X (z s)) (-‖C (z t)‖^2) t := by
    rw [← eq (z t)]
    rw [add_comm]
    exact ((X.hasFDerivAt.comp_hasDerivAt _ (dz t)).inner ℝ (dz t))
  have an := antitone_of_deriv_nonpos (fun t => (D t).differentiableAt) (fun t => (D t).deriv ▸ neg_nonpos.mpr (sq_nonneg _))
  have co : Continuous (quad X) := X.continuous.inner continuous_id
  have l : Tendsto (fun s => quad X (z s)) atTop (𝓝 (quad X 0)) := (co.tendsto 0).comp lim
  have G := le_of_tendsto l (Filter.eventually_atTop.mpr ⟨0,fun t ht => an ht⟩)
  simpa [quad,hz] using G

private theorem diff (A X : V →L[ℝ] V) (C : V →L[ℝ] Y)
    (eq : ∀ v,⟪X (A v),v⟫ + ⟪X v,A v⟫ = -‖C v‖^2) (w:V) :
    quad X (rightOp A w)-quad X (leftOp A w)=2*‖C w‖^2 := by
  simp only [quad,rightOp,leftOp,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
  linarith [eq w]

private theorem telescope (A X : V →L[ℝ] V) (C : V →L[ℝ] Y)
    (eq : ∀ v,⟪X (A v),v⟫ + ⟪X v,A v⟫ = -‖C v‖^2) (d:ℕ) (v:V) :
    quad X (((rightOp A)^(d+1)) v) - quad X (((leftOp A)^(d+1)) v) =
      2 * ∑ k ∈ Finset.range (d+1),‖C (blend A d k v)‖^2 := by
  let T (k:ℕ) := quad X (blend A (d+1) k v)
  have terms (k:ℕ) (hk:k<d+1) : 2*‖C (blend A d k v)‖^2 = T k - T (k+1) := by
    have cr : Commute (rightOp A) (blend A d k) :=
      ((comm A).symm.pow_right _).mul_right (Commute.self_pow _ _)
    have cs : Commute (leftOp A) (blend A d k) :=
      (Commute.self_pow _ _).mul_right ((comm A).pow_right _)
    have a := congrArg (fun f : V →L[ℝ] V => f v) (cr.eq.trans (nextR A (by omega)))
    have b := congrArg (fun f : V →L[ℝ] V => f v) (cs.eq.trans (nextS A d k))
    exact (diff A X C eq _).symm.trans (by change quad X ((rightOp A*blend A d k) v)-quad X ((leftOp A*blend A d k) v)=_; rw [a,b])
  rw [Finset.mul_sum]
  calc
    _ = T 0 - T (d+1) := by simp [T,blend]
    _ = ∑ k ∈ Finset.range (d+1),(T k-T (k+1)) := (Finset.sum_range_sub' T _).symm
    _ = _ := Finset.sum_congr rfl (fun k hk => (terms k (Finset.mem_range.mp hk)).symm)

private theorem energy_pos {d p:ℕ} (A : E (d+1) →L[ℝ] E (d+1)) (C : E (d+1) →L[ℝ] E p)
    (obs : ∀ v,(∀ j≤d,C ((A^j) v)=0) → v=0) {v:E (d+1)} (hv:v≠0) : 0 < energy A C v := by
  by_contra! h
  have z : energy A C v=0 := le_antisymm h (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  apply hv (obs v (see A C d v ?_))
  intro k hk
  have H := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.range (d+1))
    (f:=fun k => ‖C (blend A d k v)‖^2) (fun _ _ => sq_nonneg _)).mp z k (Finset.mem_range.mpr (by omega))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp H)

private theorem homogeneous {d p:ℕ} (A : E (d+1) →L[ℝ] E (d+1)) (C : E (d+1) →L[ℝ] E p)
    (w:E (d+1)) (s:ℝ) : energy A C (s • w)= s^2*energy A C w := by
  simp only [energy,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Finset.mul_sum]

private theorem uniform {d p:ℕ} (A : E (d+1) →L[ℝ] E (d+1)) (C : E (d+1) →L[ℝ] E p)
    (obs : ∀ v,(∀ j≤d,C ((A^j) v)=0) → v=0) :
    let b := sInf (energy A C '' Metric.sphere 0 1)
    0 < b ∧ ∀ v,b*‖v‖^2 ≤ energy A C v := by
  classical
  have con : Continuous (energy A C) := by unfold energy; fun_prop
  have ne : (Metric.sphere (0:E (d+1)) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨x,hx,hmin⟩ := (isCompact_sphere _ _).exists_isMinOn ne con.continuousOn
  have lo : IsLeast (energy A C '' Metric.sphere 0 1) (energy A C x) :=
    ⟨⟨x,hx,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact hmin hy⟩
  have xnorm : ‖x‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hx
  dsimp only
  rw [lo.csInf_eq]
  refine ⟨energy_pos A C obs (by intro h; simp [h] at xnorm),?_⟩
  intro v
  by_cases hv:v=0
  · simp only [hv,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have nr := norm_pos_iff.mpr hv
  have mem : ‖v‖⁻¹ • v ∈ Metric.sphere 0 1 := by simp [Metric.mem_sphere,norm_smul,abs_of_pos nr,nr.ne']
  have m := hmin mem
  change energy A C x ≤ energy A C (‖v‖⁻¹ • v) at m
  rw [homogeneous,inv_pow,← div_eq_inv_mul] at m
  exact (le_div_iff₀ (sq_pos_of_pos nr)).mp m

private theorem result {d p:ℕ} (A X : E (d+1) →L[ℝ] E (d+1)) (C : E (d+1) →L[ℝ] E p)
    (stable : ∀ v,∃ z:ℝ→E (d+1),z 0=v ∧ (∀ t,HasDerivAt z (A (z t)) t) ∧ Tendsto z atTop (𝓝 0))
    (obs : ∀ v,(∀ j≤d,C ((A^j) v)=0) → v=0)
    (eq : ∀ v,⟪X (A v),v⟫ + ⟪X v,A v⟫ = -‖C v‖^2) :
    0 < bound A C ∧ ∀ v,bound A C*‖v‖^2≤quad X v := by
  obtain ⟨hpos,low⟩ := uniform A C obs
  let L := (rightOp A)^(d+1)
  let b := sInf (energy A C '' Metric.sphere 0 1)
  change 0 < b at hpos
  have inequality (v:E (d+1)) : 2*energy A C v ≤ quad X (L v) := by
    have e := telescope A X C eq d v
    have h := positive A X C stable eq (((leftOp A)^(d+1)) v)
    change quad X (L v)-_ = 2*energy A C v at e
    linarith
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v h
    change L v=0 at h
    by_contra hv
    have positiveE := energy_pos A C obs hv
    have z := inequality v
    rw [h] at z
    simp [quad] at z
    linarith
  have sur : Function.Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap) rfl).mp inj
  change 0 < 2*b/(1+‖L‖^2) ∧ _
  refine ⟨by positivity,?_⟩
  intro v
  obtain ⟨w,rfl⟩ := sur v
  have nrm := L.le_opNorm w
  have sq : ‖L w‖^2 ≤ (1+‖L‖^2)*‖w‖^2 := by
    have nz := pow_le_pow_left₀ (norm_nonneg _) nrm 2
    rw [mul_pow] at nz
    nlinarith [sq_nonneg ‖w‖]
  have denominator : 0 < 1+‖L‖^2 := by positivity
  change (2*b/(1+‖L‖^2))*‖L w‖^2 ≤ _
  calc
    _ ≤ (2*b/(1+‖L‖^2))*((1+‖L‖^2)*‖w‖^2) :=
      mul_le_mul_of_nonneg_left sq (by positivity)
    _ = 2*(b*‖w‖^2) := by field_simp
    _ ≤ 2*energy A C w := by linarith [low w]
    _ ≤ _ := inequality w

end FiniteLyapunovBound

theorem OMA.solution : type_of% @OMA.S_mo_487334.main := by
  intro d p A X C stable obs _ eq
  exact FiniteLyapunovBound.result A X C stable obs eq
