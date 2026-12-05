import OMAStatements.S_mo_265321
import Mathlib

open Set Topology
open scoped ContinuousMap

namespace CompactRetractCounterexample

-- Construct a nested exhaustion by iterating a polynomial homeomorphism.
abbrev Ambient := ℂ × ℂ

def cable : Ambient ≃ₜ Ambient where
  toFun p := (p.1 ^ 2 + p.2, p.1)
  invFun p := (p.2, p.1 - p.2 ^ 2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := ((continuous_fst.pow 2).add continuous_snd).prodMk continuous_fst
  continuous_invFun := continuous_snd.prodMk (continuous_fst.sub (continuous_snd.pow 2))

def tube : Set Ambient := {p | 2 < ‖p.1‖ ∧ ‖p.2‖ < ‖p.1‖}

lemma tube_open : IsOpen tube :=
  (isOpen_lt continuous_const continuous_fst.norm).inter
    (isOpen_lt continuous_snd.norm continuous_fst.norm)

lemma cable_mem {p : Ambient} (hp : p ∈ tube) : cable p ∈ tube := by
  obtain ⟨h₁, h₂⟩ := hp
  change 2 < ‖p.1 ^ 2 + p.2‖ ∧ ‖p.1‖ < ‖p.1 ^ 2 + p.2‖
  have h : ‖p.1 ^ 2‖ ≤ ‖p.1 ^ 2 + p.2‖ + ‖p.2‖ := by
    have he : p.1 ^ 2 + p.2 - p.2 = p.1 ^ 2 := by ring
    calc
      ‖p.1 ^ 2‖ = ‖p.1 ^ 2 + p.2 - p.2‖ := congrArg (fun z : ℂ => ‖z‖) he.symm
      _ ≤ _ := norm_sub_le _ _
  rw [norm_pow] at h
  have hh : ‖p.1‖ < ‖p.1 ^ 2 + p.2‖ := by nlinarith
  exact ⟨lt_trans h₁ hh, hh⟩

def core (z : Circle) : Ambient := (3 * (z : ℂ), 0)

lemma core_continuous : Continuous core :=
  (continuous_const.mul continuous_subtype_val).prodMk continuous_const

lemma core_mem (z : Circle) : core z ∈ tube := by
  change 2 < ‖(3 : ℂ) * z‖ ∧ ‖(0 : ℂ)‖ < ‖(3 : ℂ) * z‖
  rw [norm_mul, Circle.norm_coe, mul_one, norm_zero]
  norm_num

noncomputable def clamp (s : ℝ) : ℝ := max 0 (min 1 s)

-- In the larger stage, the previous core is homotopic to the square of the next core.
noncomputable def slide (p : ℝ × Circle) : Ambient :=
  (((3 + 6 * clamp p.1 : ℝ) : ℂ) * (p.2 : ℂ) ^ 2,
    ((3 * clamp p.1 : ℝ) : ℂ) * (p.2 : ℂ))

lemma slide_continuous : Continuous slide := by
  unfold slide clamp
  fun_prop

lemma slide_mem (p : ℝ × Circle) : slide p ∈ tube := by
  have h₀ : 0 ≤ clamp p.1 := le_max_left _ _
  have h₁ : clamp p.1 ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  change 2 < ‖((3 + 6 * clamp p.1 : ℝ) : ℂ) * (p.2 : ℂ) ^ 2‖ ∧
    ‖((3 * clamp p.1 : ℝ) : ℂ) * (p.2 : ℂ)‖ <
      ‖((3 + 6 * clamp p.1 : ℝ) : ℂ) * (p.2 : ℂ) ^ 2‖
  simp only [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 3 + 6 * clamp p.1 by linarith),
    abs_of_nonneg h₀, abs_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)]
  constructor <;> linarith

lemma slide_zero (z : Circle) : slide (0,z) = core (z ^ 2) := by
  simp [slide, clamp, core, Circle.coe_pow]

lemma slide_one (z : Circle) : slide (1,z) = cable (core z) := by
  have h : clamp 1 = 1 := by norm_num [clamp]
  apply Prod.ext
  · change (((3 + 6 * clamp 1 : ℝ) : ℂ) * (z : ℂ)^2) = (3 * (z : ℂ))^2 + 0
    rw [h]
    push_cast
    ring
  · change ((3 * clamp 1 : ℝ) : ℂ) * (z : ℂ) = 3 * (z : ℂ)
    rw [h]
    norm_num

def stage (n : ℕ) : Set Ambient := (cable^[n]) ⁻¹' tube

lemma stage_zero : stage 0 = tube := rfl

lemma stage_open (n : ℕ) : IsOpen (stage n) :=
  tube_open.preimage (cable.continuous.iterate n)

lemma stage_mono : Monotone stage := by
  apply monotone_nat_of_le_succ
  intro n p hp
  change (cable^[n+1]) p ∈ tube
  rw [Function.iterate_succ_apply']
  exact cable_mem hp

def domain : Set Ambient := ⋃ n, stage n

lemma stage_domain (n : ℕ) : stage n ⊆ domain := subset_iUnion stage n

lemma domain_open : IsOpen domain := isOpen_iUnion stage_open

lemma compact_stage {L : Set Ambient} (hL : IsCompact L) (hLU : L ⊆ domain) :
    ∃ n, L ⊆ stage n := by
  obtain ⟨s, hs⟩ := hL.elim_finite_subcover stage stage_open hLU
  refine ⟨s.sup id, ?_⟩
  intro p hp
  obtain ⟨n, hn, hpn⟩ := mem_iUnion₂.mp (hs hp)
  exact stage_mono (Finset.le_sup (f := id) hn) hpn

lemma apply_iterate_inv (n : ℕ) (p : Ambient) :
    (cable^[n]) ((cable.symm^[n]) p) = p :=
  (cable.right_inv.iterate n) p

noncomputable def loop (n : ℕ) (z : Circle) : domain :=
  ⟨(cable.symm^[n]) (core z), stage_domain n
    (show (cable^[n]) ((cable.symm^[n]) (core z)) ∈ tube by
      rw [apply_iterate_inv]; exact core_mem z)⟩

lemma loop_continuous (n : ℕ) : Continuous (loop n) :=
  ((cable.symm.continuous.iterate n).comp core_continuous).subtype_mk _

noncomputable def loopSlide (n : ℕ) (p : ℝ × Circle) : domain :=
  ⟨(cable.symm^[n+1]) (slide p), stage_domain (n+1)
    (show (cable^[n+1]) ((cable.symm^[n+1]) (slide p)) ∈ tube by
      rw [apply_iterate_inv]; exact slide_mem p)⟩

lemma loopSlide_continuous (n : ℕ) : Continuous (loopSlide n) :=
  ((cable.symm.continuous.iterate (n+1)).comp slide_continuous).subtype_mk _

lemma loopSlide_zero (n : ℕ) (z : Circle) :
    loopSlide n (0,z) = loop (n+1) (z^2) := by
  apply Subtype.ext
  simp only [loopSlide, slide_zero, loop]

lemma loopSlide_one (n : ℕ) (z : Circle) : loopSlide n (1,z) = loop n z := by
  apply Subtype.ext
  change (cable.symm^[n+1]) (slide (1,z)) = (cable.symm^[n]) (core z)
  rw [slide_one, Function.iterate_succ_apply, cable.symm_apply_apply]

lemma cable_iterate_mem (n : ℕ) {p : Ambient} (hp : p ∈ tube) :
    (cable^[n]) p ∈ tube := stage_mono (Nat.zero_le n) hp

noncomputable def phase (p : tube) : Circle :=
  ⟨p.1.1 / (‖p.1.1‖ : ℂ), by
    have hp := p.property.1
    change p.1.1 / (‖p.1.1‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact div_self (by linarith)⟩

lemma phase_continuous : Continuous phase := by
  apply Continuous.subtype_mk
  exact (continuous_fst.comp continuous_subtype_val).div
    (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_subtype_val).norm)
    fun p => by
      have hp := p.property.1
      exact_mod_cast (show ‖p.1.1‖ ≠ 0 by linarith)

lemma phase_core (z : Circle) : phase ⟨core z, core_mem z⟩ = z := by
  apply Subtype.ext
  change (3 * (z : ℂ)) / (‖(3 : ℂ) * z‖ : ℂ) = z
  rw [norm_mul, Circle.norm_coe, mul_one]
  norm_num

-- Measure winding by the change in a real lift after one full turn.
noncomputable def period : ℝ := 2 * Real.pi

lemma period_pos : 0 < period := by unfold period; positivity

lemma exp_period : Circle.exp period = 1 := by simp [period]

lemma exp_translate (t : ℝ) : Circle.exp (t + period) = Circle.exp t := by
  rw [Circle.exp_add, exp_period, mul_one]

lemma exp_cover : IsCoveringMap Circle.exp :=
  Circle.isAddQuotientCoveringMap_exp.isCoveringMap

noncomputable def lift {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (f : C(X,Circle)) (x : X) :
    C(X,ℝ) :=
  (exp_cover.existsUnique_continuousMap_lifts f x
    (Circle.exp_surjective (f x)).choose (Circle.exp_surjective (f x)).choose_spec).exists.choose

lemma lift_exp {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (f : C(X,Circle)) (x t : X) :
    Circle.exp (lift f x t) = f t :=
  congrFun (exp_cover.existsUnique_continuousMap_lifts f x
    (Circle.exp_surjective (f x)).choose (Circle.exp_surjective (f x)).choose_spec).exists.choose_spec.2 t

lemma lift_diff {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (a b : C(X,ℝ)) (h : ∀ t, Circle.exp (a t) = Circle.exp (b t)) (x t : X) :
    a t - b t = a x - b x := by
  let c := a x - b x
  have hc : Circle.exp c = 1 := by
    rw [show c = a x - b x by rfl, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, h x, mul_inv_cancel]
  let b' : C(X,ℝ) := ⟨fun t => b t + c, b.continuous.add continuous_const⟩
  have he : (a : X → ℝ) = b' := by
    refine exp_cover.eq_of_comp_eq a.continuous b'.continuous ?_ x ?_
    · funext t
      change Circle.exp (a t) = Circle.exp (b t + c)
      rw [Circle.exp_add, hc, mul_one, h t]
    · change a x = b x + (a x - b x)
      ring
  have ht : a t = b t + c := congrFun he t
  linarith [show c = a x - b x by rfl]

noncomputable def expCurve (f : C(Circle,Circle)) : C(ℝ,Circle) :=
  f.comp ⟨Circle.exp, Circle.exp.continuous⟩

noncomputable def angleChange (f : C(Circle,Circle)) : ℝ :=
  lift (expCurve f) 0 period - lift (expCurve f) 0 0

lemma angleChange_lift (f : C(Circle,Circle)) (a : C(ℝ,ℝ))
    (ha : ∀ t, Circle.exp (a t) = f (Circle.exp t)) :
    angleChange f = a period - a 0 := by
  have h := lift_diff (lift (expCurve f) 0) a
    (fun t => (lift_exp (expCurve f) 0 t).trans (ha t).symm) 0 period
  unfold angleChange
  linarith

lemma angleChange_exp (f : C(Circle,Circle)) : Circle.exp (angleChange f) = 1 := by
  unfold angleChange
  rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, lift_exp, lift_exp]
  change f (Circle.exp period) * (f (Circle.exp 0))⁻¹ = 1
  rw [exp_period, Circle.exp_zero, mul_inv_cancel]

noncomputable def square : C(Circle,Circle) := ⟨fun z => z ^ 2, continuous_id.pow _⟩

lemma angleChange_square (f : C(Circle,Circle)) :
    angleChange (f.comp square) = 2 * angleChange f := by
  let a := lift (expCurve f) 0
  let b : C(ℝ,ℝ) := ⟨fun t => a (t + t), a.continuous.comp (continuous_id.add continuous_id)⟩
  have hb : ∀ t, Circle.exp (b t) = (f.comp square) (Circle.exp t) := by
    intro t
    change Circle.exp (a (t+t)) = f (Circle.exp t ^ 2)
    rw [show Circle.exp (a (t+t)) = f (Circle.exp (t+t)) from lift_exp _ _ _,
      Circle.exp_add, pow_two]
  rw [angleChange_lift _ b hb]
  let c : C(ℝ,ℝ) := ⟨fun t => a (t + period), a.continuous.comp (continuous_id.add continuous_const)⟩
  have hca (t : ℝ) : Circle.exp (c t) = Circle.exp (a t) := by
    change Circle.exp (a (t+period)) = Circle.exp (a t)
    rw [show Circle.exp (a (t+period)) = f (Circle.exp (t+period)) from lift_exp _ _ _,
      show Circle.exp (a t) = f (Circle.exp t) from lift_exp _ _ _, exp_translate]
  have he := lift_diff c a hca 0 period
  change a (period + period) - a period = a (0 + period) - a 0 at he
  change a (period + period) - a (0 + 0) = 2 * (a period - a 0)
  simp only [zero_add] at he ⊢
  linarith

lemma angleChange_homotopy (h : C(ℝ × Circle,Circle)) (f g : C(Circle,Circle))
    (hf : ∀ z, h (0,z) = f z) (hg : ∀ z, h (1,z) = g z) :
    angleChange f = angleChange g := by
  let F : C(ℝ × ℝ,Circle) :=
    h.comp ⟨fun p => (p.1, Circle.exp p.2),
      continuous_fst.prodMk (Circle.exp.continuous.comp continuous_snd)⟩
  let A := lift F (0,0)
  let a (s : ℝ) : C(ℝ,ℝ) :=
    ⟨fun t => A (s,t), A.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let b (t : ℝ) : C(ℝ,ℝ) :=
    ⟨fun s => A (s,t), A.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have he (s t : ℝ) : Circle.exp (A (s,t)) = h (s,Circle.exp t) := lift_exp F (0,0) (s,t)
  rw [angleChange_lift f (a 0) (fun t => (he 0 t).trans (hf _)),
    angleChange_lift g (a 1) (fun t => (he 1 t).trans (hg _))]
  exact (lift_diff (b period) (b 0) (fun s => by
    change Circle.exp (A (s, period)) = Circle.exp (A (s, 0))
    rw [he, he, exp_period, Circle.exp_zero]) 0 1).symm

lemma angleChange_id : angleChange (ContinuousMap.id Circle) = period := by
  rw [angleChange_lift _ (ContinuousMap.id ℝ) (fun _ => rfl)]
  exact sub_zero _

lemma angleChange_bound (f : C(Circle,Circle)) (hn : angleChange f ≠ 0) :
    period ≤ |angleChange f| := by
  obtain ⟨j, hj⟩ := Circle.exp_eq_one.mp (angleChange_exp f)
  change angleChange f = (j : ℝ) * period at hj
  have hj0 : j ≠ 0 := by
    intro h
    apply hn
    simp [hj, h]
  have habs : (1 : ℝ) ≤ |(j : ℝ)| := by
    rcases lt_or_gt_of_ne hj0 with h | h
    · have hj' : ((j : ℝ)) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      rw [abs_of_nonpos (by linarith : (j : ℝ) ≤ 0)]
      linarith
    · have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ j)]
      exact hj'
  rw [hj, abs_mul, abs_of_pos period_pos]
  simpa using mul_le_mul_of_nonneg_right habs period_pos.le

lemma angleChange_telescope_zero (f : ℕ → C(Circle,Circle))
    (hf : ∀ n, angleChange (f n) = 2 * angleChange (f (n+1))) :
    angleChange (f 0) = 0 := by
  by_contra h₀
  have he (n : ℕ) : angleChange (f 0) = 2 ^ n * angleChange (f n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [ih, hf n, pow_succ]; ring
  have hp (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (|angleChange (f 0)| / period)
  have hfn : angleChange (f n) ≠ 0 := by
    intro hz
    apply h₀
    rw [he n, hz, mul_zero]
  have ha := congrArg abs (he n)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ n)] at ha
  have hb := mul_le_mul_of_nonneg_left (angleChange_bound (f n) hfn) (by positivity : (0 : ℝ) ≤ 2 ^ n)
  have hc := mul_le_mul_of_nonneg_right (hp n) period_pos.le
  have hd := (div_lt_iff₀ period_pos).mp hn
  have he' : (n : ℝ) * period < ((n : ℝ) + 1) * period :=
    mul_lt_mul_of_pos_right (by linarith) period_pos
  rw [← ha] at hb
  exact (lt_irrefl _) (hd.trans (he'.trans_le (hc.trans hb)))

noncomputable def forwardLoop (n : ℕ) : C(Circle,Circle) :=
  ⟨fun z => phase ⟨(cable^[n]) (core z), cable_iterate_mem n (core_mem z)⟩,
    phase_continuous.comp (((cable.continuous.iterate n).comp core_continuous).subtype_mk _)⟩

lemma angleChange_forward_succ (n : ℕ) :
    angleChange (forwardLoop (n+1)) = 2 * angleChange (forwardLoop n) := by
  let h : C(ℝ × Circle,Circle) :=
    ⟨fun p => phase ⟨(cable^[n]) (slide p), cable_iterate_mem n (slide_mem p)⟩,
      phase_continuous.comp (((cable.continuous.iterate n).comp slide_continuous).subtype_mk _)⟩
  have hr := angleChange_homotopy h ((forwardLoop n).comp square) (forwardLoop (n+1))
    (fun z => by
      apply congrArg phase
      apply Subtype.ext
      change (cable^[n]) (slide (0,z)) = (cable^[n]) (core (z^2))
      rw [slide_zero])
    (fun z => by
      apply congrArg phase
      apply Subtype.ext
      change (cable^[n]) (slide (1,z)) = (cable^[n+1]) (core z)
      rw [slide_one, Function.iterate_succ_apply])
  rw [angleChange_square] at hr
  exact hr.symm

lemma angleChange_forward_ne (n : ℕ) : angleChange (forwardLoop n) ≠ 0 := by
  induction n with
  | zero =>
    have he : forwardLoop 0 = ContinuousMap.id Circle :=
      ContinuousMap.ext phase_core
    rw [he, angleChange_id]
    exact period_pos.ne'
  | succ n ih =>
    rw [angleChange_forward_succ]
    exact mul_ne_zero (by norm_num) ih

-- Composition with a retraction would give a circle map with incompatible winding on the first core.
lemma no_stage_image (r : domain → Ambient) (hr : Continuous r) (N : ℕ)
    (hrN : ∀ x, r x ∈ stage N) (hfix : ∀ z, r (loop 0 z) = core z) : False := by
  let q : C(domain,Circle) :=
    ⟨fun x => phase ⟨(cable^[N]) (r x), hrN x⟩,
      phase_continuous.comp (((cable.continuous.iterate N).comp hr).subtype_mk _)⟩
  let f (n : ℕ) : C(Circle,Circle) := q.comp ⟨loop n, loop_continuous n⟩
  have hz : angleChange (f 0) = 0 := by
    apply angleChange_telescope_zero f
    intro n
    let h := q.comp ⟨loopSlide n, loopSlide_continuous n⟩
    have he := angleChange_homotopy h ((f (n+1)).comp square) (f n)
      (fun z => congrArg q (loopSlide_zero n z))
      (fun z => congrArg q (loopSlide_one n z))
    rw [angleChange_square] at he
    exact he.symm
  have h0 : f 0 = forwardLoop N := by
    apply ContinuousMap.ext
    intro z
    exact congrArg phase
      (Subtype.ext (congrArg (cable^[N]) (hfix z)))
  rw [h0] at hz
  exact angleChange_forward_ne N hz

-- Identify the ambient space with four-dimensional Euclidean space and compress it into a ball.
abbrev Euclid := EuclideanSpace ℝ (Fin 4)

noncomputable def pairHomeomorph : (Fin 2 → ℝ) ≃ₜ ℂ :=
  (Homeomorph.piFinTwo (fun _ => ℝ)).trans Complex.equivRealProdCLM.symm.toHomeomorph

noncomputable def euclideanHomeomorph : Euclid ≃ₜ Ambient :=
  (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph.trans
    ((Homeomorph.piCongrLeft (Y := fun _ : Fin 2 ⊕ Fin 2 => ℝ)
      (finSumFinEquiv (m := 2) (n := 2)).symm).trans
      ((Homeomorph.sumPiEquivProdPi (Fin 2) (Fin 2) (fun _ => ℝ)).trans
        (pairHomeomorph.prodCongr pairHomeomorph)))

noncomputable def intoBall : Ambient ≃ₜ Metric.ball (0 : Euclid) 1 :=
  euclideanHomeomorph.symm.trans Homeomorph.unitBall

noncomputable def embed (p : Ambient) : Euclid := (intoBall p).val

lemma embed_continuous : Continuous embed :=
  continuous_subtype_val.comp intoBall.continuous

lemma embed_open : IsOpenMap embed :=
  Metric.isOpen_ball.isOpenMap_subtype_val.comp intoBall.isOpenMap

end CompactRetractCounterexample

open CompactRetractCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265321.main) := by
  intro h
  let U : Set Euclid := embed '' domain
  let K : Set Euclid := embed '' Set.range core
  have hU : IsOpen U := embed_open _ domain_open
  have hball : U ⊆ Metric.ball (0 : Euclid) 1 := by
    rintro _ ⟨p, hp, rfl⟩
    exact (intoBall p).property
  have hUb : Bornology.IsBounded U := Metric.isBounded_ball.subset hball
  have hK : IsCompact K := (isCompact_range core_continuous).image embed_continuous
  have hKU : K ⊆ U := by
    apply Set.image_mono
    rintro _ ⟨z, rfl⟩
    exact stage_domain 0 (core_mem z)
  obtain ⟨L, hLU, hL, hKL, r, hr, hfix⟩ := h 4 U K hU hUb hK hKU
  let pull : L → Ambient := fun x => intoBall.symm ⟨x, hball (hLU x.property)⟩
  have hpull : Continuous pull :=
    intoBall.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hpullU : Set.range pull ⊆ domain := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨p, hp, he⟩ := hLU x.property
    have he' : (⟨(x : Euclid), hball (hLU x.property)⟩ :
        Metric.ball (0 : Euclid) 1) = intoBall p := Subtype.ext he.symm
    change intoBall.symm ⟨(x : Euclid), hball (hLU x.property)⟩ ∈ domain
    rw [he', intoBall.symm_apply_apply]
    exact hp
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  obtain ⟨N, hN⟩ := compact_stage (isCompact_range hpull) hpullU
  let push : domain → U := fun x => ⟨embed x, mem_image_of_mem _ x.property⟩
  have hpush : Continuous push :=
    (embed_continuous.comp continuous_subtype_val).subtype_mk _
  refine no_stage_image (pull ∘ r ∘ push) (hpull.comp (hr.comp hpush)) N
    (fun x => hN ⟨r (push x), rfl⟩) ?_
  intro z
  let x : L := ⟨embed (core z), hKL (mem_image_of_mem _ ⟨z, rfl⟩)⟩
  have he : push (loop 0 z) = ⟨x, hLU x.property⟩ := rfl
  change pull (r (push (loop 0 z))) = core z
  rw [he, hfix x]
  exact intoBall.symm_apply_apply (core z)
