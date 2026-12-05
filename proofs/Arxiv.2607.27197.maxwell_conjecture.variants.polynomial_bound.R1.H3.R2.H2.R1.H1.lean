import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R2_H2_R1
import Mathlib

/-!
Vary the strength and position of one charge. An equilibrium determines its
position from its strength and the field of the other charges. Regular values
of this map give nondegenerate equilibria, and local inverses continue a
finite family of equilibria.
-/

namespace OMA.MaxwellPerturbation

open Arxiv.«2607.27197» Filter InnerProductSpace MeasureTheory
open scoped Topology Gradient

private abbrev E := EuclideanSpace ℝ (Fin 3)

-- adapted from `OMA.Morse.coulomb` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private noncomputable def coulomb (v : E) : E := (‖v‖ ^ 3)⁻¹ • v
-- adapted from `OMA.Morse.undo` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private noncomputable def undo (w : E) : E := (Real.sqrt ‖w‖ ^ 3)⁻¹ • w

-- adapted from `OMA.Morse.norm_coulomb` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private lemma norm_coulomb (v : E) : ‖coulomb v‖ = (‖v‖⁻¹)^2 := by
  by_cases h : v = 0
  · simp [h, coulomb]
  rw [coulomb, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp [norm_ne_zero_iff.mpr h]

-- adapted from `OMA.Morse.undo_coulomb` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private lemma undo_coulomb (v : E) : undo (coulomb v) = v := by
  by_cases h : v = 0
  · simp [h, coulomb, undo]
  rw [undo, norm_coulomb, Real.sqrt_sq (by positivity), coulomb, smul_smul]
  simp [norm_ne_zero_iff.mpr h]

-- adapted from `OMA.Morse.coulomb_undo` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private lemma coulomb_undo (v : E) : coulomb (undo v) = v := by
  by_cases h : v = 0
  · simp [h, coulomb, undo]
  have hs := Real.sqrt_pos.mpr (norm_pos_iff.mpr h)
  have hn : ‖undo v‖ = (Real.sqrt ‖v‖)⁻¹ := by
    rw [undo, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
    nlinarith [Real.sq_sqrt (norm_nonneg v)]
  rw [coulomb, hn, undo, smul_smul]
  simp [hs.ne']

-- adapted from `OMA.Morse.coulomb_smooth` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private lemma coulomb_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 coulomb v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  exact ((hn.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr h))).smul contDiffAt_id

-- adapted from `OMA.Morse.undo_smooth` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private lemma undo_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 undo v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  have hp := norm_pos_iff.mpr h
  exact (((hn.sqrt hp.ne').pow 3).inv (pow_ne_zero 3 (Real.sqrt_pos.mpr hp).ne')).smul contDiffAt_id

-- adapted from `OMA.Morse.force` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private noncomputable def force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :=
  ∑ j, q j • coulomb (x - a j)

-- adapted from `OMA.Morse.force_smooth` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private lemma force_smooth {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) : ContDiffAt ℝ 1 (force q a) x := by
  unfold force
  apply ContDiffAt.sum
  intro j _
  have hs : ContDiffAt ℝ 1 (fun y : E => y - a j) x := contDiffAt_id.sub contDiffAt_const
  have hk := (coulomb_smooth (sub_ne_zero.mpr (hx j))).comp x hs
  exact (contDiffAt_const (c := q j)).smul hk

-- adapted from `OMA.Edge.dist_derivative` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private lemma dist_derivative (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x-a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

-- adapted from `OMA.Edge.charge_derivative` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
-- adapted from `OMA.Morse.deriv_force` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private lemma deriv_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = innerSL ℝ (-force q a x) := by
  rw [force, map_neg, map_sum, ← Finset.sum_neg_distrib]
  apply HasFDerivAt.fderiv
  apply HasFDerivAt.fun_sum
  intro j _
  have hn : dist x (a j) ≠ 0 := dist_ne_zero.mpr (hx j)
  have hd := dist_derivative (a j) x (hx j)
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul (q j) using 1
  simp only [coulomb, map_smul, smul_smul, ← dist_eq_norm]
  rw [← neg_smul]
  congr 1
  field_simp

-- adapted from `OMA.Morse.mem_eq` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private lemma mem_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ force q a x = 0 := by
  change (x ∉ Set.range a ∧ ∇ (potential q a) x = 0) ↔ _
  have haway : x ∉ Set.range a ↔ ∀ j, x ≠ a j := by simp [eq_comm]
  rw [haway]
  apply and_congr_right
  intro hx
  -- adapted from `OMA.Center.grad_zero` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
  have hg : ∇ (potential q a) x = 0 ↔ fderiv ℝ (potential q a) x = 0 := by
    rw [← toDual_gradient]
    exact (toDual ℝ E).map_eq_zero_iff.symm
  rw [hg, deriv_force q a hx]
  change (toDual ℝ E) (-force q a x) = 0 ↔ _
  simp

-- adapted from `OMA.Morse.hessian_iff_inj` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private lemma hessian_iff_inj {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential q a) x ↔ Function.Injective (fderiv ℝ (force q a) x) := by
  have hh : fderiv ℝ (potential q a) =ᶠ[𝓝 x] fun y => innerSL ℝ (-force q a y) := by
    filter_upwards [eventually_all.mpr (fun j => isOpen_compl_singleton.mem_nhds (hx j))] with y hy
    exact deriv_force q a hy
  have hd := (innerSL ℝ (E := E)).hasFDerivAt.comp x
    ((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt.neg
  let L := fderiv ℝ (force q a) x
  have hform (v w : E) : iteratedFDeriv ℝ 2 (potential q a) x ![v,w] =
      innerSL ℝ (-L v) w := by
    rw [iteratedFDeriv_two_apply, hh.fderiv_eq]
    change (fderiv ℝ (innerSL ℝ ∘ (-force q a)) x) v w = _
    rw [hd.fderiv]
    rfl
  simp only [HasNondegenerateHessianAt, hform]
  constructor
  · intro h
    apply (LinearMap.ker_eq_bot (f := L.toLinearMap)).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hn
    obtain ⟨w, hw⟩ := h v hn
    change L v = 0 at hv
    simp [hv] at hw
  · intro h v hv
    have hLv : L v ≠ 0 := fun he => hv (h (he.trans L.map_zero.symm))
    refine ⟨-L v, ?_⟩
    rw [innerSL_apply_apply]
    exact inner_self_ne_zero.mpr (neg_ne_zero.mpr hLv)

section SourceMap

variable {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)

-- adapted from `OMA.Morse.sourceMap` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private noncomputable def source (t : ℝ) (x : E) : E :=
  x + undo (t⁻¹ • force q a x)

private noncomputable def sourceMap (p : ℝ × E) : ℝ × E :=
  (p.1, source q a p.1 p.2)

private def domain : Set (ℝ × E) :=
  {p | p.1 ≠ 0 ∧ (∀ j, p.2 ≠ a j) ∧ force q a p.2 ≠ 0}

-- adapted from `OMA.Morse.domain_nhds` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private lemma domain_nhds {p : ℝ × E} (hp : p ∈ domain q a) :
    domain q a ∈ 𝓝 p := by
  have ht : ∀ᶠ r : ℝ × E in 𝓝 p, r.1 ≠ 0 :=
    continuous_fst.continuousAt.tendsto (isOpen_compl_singleton.mem_nhds hp.1)
  have ha : ∀ᶠ r : ℝ × E in 𝓝 p, ∀ j, r.2 ≠ a j :=
    continuous_snd.continuousAt.tendsto
      (eventually_all.mpr fun j => isOpen_compl_singleton.mem_nhds (hp.2.1 j))
  have hf : ∀ᶠ r : ℝ × E in 𝓝 p, force q a r.2 ≠ 0 :=
    ((force_smooth q a hp.2.1).continuousAt.comp continuous_snd.continuousAt).tendsto
      (isOpen_compl_singleton.mem_nhds hp.2.2)
  exact ht.and (ha.and hf)

-- adapted from `OMA.Morse.source_smooth` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private lemma source_smooth {t : ℝ} {x : E} (hp : (t,x) ∈ domain q a) :
    ContDiffAt ℝ 1 (source q a t) x := by
  have hf : ContDiffAt ℝ 1 (fun y : E => t⁻¹ • force q a y) x :=
    (contDiffAt_const (c := t⁻¹)).smul (force_smooth q a hp.2.1)
  exact contDiffAt_id.add ((undo_smooth (smul_ne_zero (inv_ne_zero hp.1) hp.2.2)).comp
    (g := undo) x hf)

private lemma sourceMap_smooth {p : ℝ × E} (hp : p ∈ domain q a) :
    ContDiffAt ℝ 1 (sourceMap q a) p := by
  have hf : ContDiffAt ℝ 1 (fun r : ℝ × E => r.1⁻¹ • force q a r.2) p :=
    (contDiffAt_fst.inv hp.1).smul ((force_smooth q a hp.2.1).comp p contDiffAt_snd)
  exact contDiffAt_fst.prodMk (contDiffAt_snd.add
    ((undo_smooth (smul_ne_zero (inv_ne_zero hp.1) hp.2.2)).comp (g := undo) p hf))

-- adapted from `OMA.Morse.source_force` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private lemma source_force {t : ℝ} (ht : t ≠ 0) (b x : E) :
    force (Fin.cons t q) (Fin.cons b a) x =
      t • (coulomb (source q a t x - x) - coulomb (b - x)) := by
  have htail : t • coulomb (source q a t x - x) = force q a x := by
    rw [source, add_sub_cancel_left, coulomb_undo, smul_smul, mul_inv_cancel₀ ht, one_smul]
  have hneg : coulomb (x - b) = -coulomb (b - x) := by
    rw [← neg_sub b x]
    simp only [coulomb, norm_neg, smul_neg]
  simp only [force, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  change t • coulomb (x - b) + force q a x = _
  rw [hneg, smul_neg, smul_sub, ← htail, add_comm]
  exact (sub_eq_add_neg _ _).symm

-- adapted from `OMA.Morse.equilibrium_param` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private lemma equilibrium_param {t : ℝ} (ht : t ≠ 0) (b x : E) :
    x ∈ equilibria (Fin.cons t q) (Fin.cons b a) ↔
      (t,x) ∈ domain q a ∧ sourceMap q a (t,x) = (t,b) := by
  have hf : force (Fin.cons t q) (Fin.cons b a) x = 0 ↔ source q a t x = b := by
    rw [source_force q a ht, smul_eq_zero, or_iff_right ht, sub_eq_zero,
      (Function.LeftInverse.injective undo_coulomb).eq_iff, sub_left_inj]
  rw [mem_eq, hf, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, sourceMap, Prod.mk.injEq, true_and]
  have h0 : undo (0 : E) = 0 := by simp [undo]
  constructor
  · rintro ⟨⟨hb, ha⟩, hm⟩
    refine ⟨⟨ht, ha, ?_⟩, hm⟩
    intro hz
    exact hb (by simpa [source, hz, h0] using hm)
  · rintro ⟨hd, rfl⟩
    refine ⟨⟨?_, hd.2.1⟩, rfl⟩
    intro he
    have hu : undo (t⁻¹ • force q a x) = 0 := by
      have hx := congrArg (fun y => y - x) he
      simpa [source] using hx.symm
    have hne := smul_ne_zero (inv_ne_zero ht) hd.2.2
    apply hne
    rw [← coulomb_undo (t⁻¹ • force q a x), hu]
    simp [coulomb]

-- adapted from `OMA.Morse.kernel_injective` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private lemma coulomb_fderiv_injective {v : E} (hv : v ≠ 0) :
    Function.Injective (fderiv ℝ coulomb v) := by
  have hw : coulomb v ≠ 0 := by
    intro h
    have := undo_coulomb v
    exact hv (by simpa [h, undo] using this.symm)
  have hd := ((undo_smooth hw).differentiableAt one_ne_zero).hasFDerivAt.comp v
    ((coulomb_smooth hv).differentiableAt one_ne_zero).hasFDerivAt
  rw [show undo ∘ coulomb = id from funext undo_coulomb] at hd
  have hid := hd.unique (hasFDerivAt_id v)
  have hleft : Function.LeftInverse (fderiv ℝ undo (coulomb v)) (fderiv ℝ coulomb v) := by
    intro z
    exact DFunLike.congr_fun hid z
  exact hleft.injective

-- adapted from `OMA.Morse.regular_iff` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private lemma spatial_regular_iff {t : ℝ} (ht : t ≠ 0) {b x : E}
    (he : x ∈ equilibria (Fin.cons t q) (Fin.cons b a)) :
    HasNondegenerateHessianAt (potential (Fin.cons t q) (Fin.cons b a)) x ↔
      Function.Injective (fderiv ℝ (source q a t) x) := by
  obtain ⟨hdom, hm⟩ := (equilibrium_param q a ht b x).mp he
  have hm' : source q a t x = b := congrArg Prod.snd hm
  obtain ⟨ha, _⟩ := (mem_eq _ _ _).mp he
  have hbx : b - x ≠ 0 := sub_ne_zero.mpr (ha 0).symm
  let K := fderiv ℝ coulomb (b - x)
  let L := fderiv ℝ (source q a t) x
  have hC : HasFDerivAt coulomb K (b - x) :=
    ((coulomb_smooth hbx).differentiableAt one_ne_zero).hasFDerivAt
  have hL : HasFDerivAt (source q a t) L x :=
    ((source_smooth q a hdom).differentiableAt one_ne_zero).hasFDerivAt
  have hC' : HasFDerivAt coulomb K (source q a t x - x) := hm' ▸ hC
  have h₁ := hC'.comp (f := source q a t - id) x (hL.sub (hasFDerivAt_id x))
  have h₂ := hC.comp (f := (fun _ : E => b) - id) x
    ((hasFDerivAt_const b x).sub (hasFDerivAt_id x))
  have hh : HasFDerivAt (force (Fin.cons t q) (Fin.cons b a)) (t • K.comp L) x := by
    convert! (h₁.sub h₂).const_smul t using 1
    · funext y
      exact source_force q a ht b y
    · ext v : 1
      simp
  rw [hessian_iff_inj _ _ ha, hh.fderiv]
  have hK : Function.Injective (t • K : E →L[ℝ] E) :=
    (smul_right_injective E ht).comp (coulomb_fderiv_injective hbx)
  exact ⟨fun h u v huv => h (congrArg (fun y => t • K y) huv), hK.comp⟩

private lemma sourceMap_fderiv_injective_iff {t : ℝ} {x : E} (hp : (t,x) ∈ domain q a) :
    Function.Injective (fderiv ℝ (sourceMap q a) (t,x)) ↔
      Function.Injective (fderiv ℝ (source q a t) x) := by
  let D := fderiv ℝ (sourceMap q a) (t,x)
  let L := fderiv ℝ (source q a t) x
  have hd : HasFDerivAt (sourceMap q a) D (t,x) :=
    ((sourceMap_smooth q a hp).differentiableAt one_ne_zero).hasFDerivAt
  have hfst := hd.fst.unique (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt
  have hfirst (u : ℝ × E) : (D u).1 = u.1 := DFunLike.congr_fun hfst u
  have hslice : HasFDerivAt (fun y : E => (t,y)) (ContinuousLinearMap.inr ℝ ℝ E) x := by
    exact (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hvertical (v : E) : (D (0,v)).2 = L v := by
    have hl := (hd.comp x hslice).snd.fderiv
    change L = _ at hl
    exact (DFunLike.congr_fun hl v).symm
  constructor
  · intro h v w hvw
    have he : D (0,v) = D (0,w) :=
      Prod.ext ((hfirst (0,v)).trans (hfirst (0,w)).symm)
        (by rw [hvertical, hvertical, hvw])
    exact congrArg Prod.snd (h he)
  · intro h
    apply (LinearMap.ker_eq_bot (f := D.toLinearMap)).mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨s,v⟩ hz
    change D (s,v) = 0 at hz
    have hs : s = 0 := (hfirst (s,v)).symm.trans (congrArg Prod.fst hz)
    subst s
    have hv : L v = 0 := (hvertical v).symm.trans (congrArg Prod.snd hz)
    exact Prod.ext rfl (h (hv.trans L.map_zero.symm))

private lemma regular_iff {t : ℝ} (ht : t ≠ 0) {b x : E}
    (he : x ∈ equilibria (Fin.cons t q) (Fin.cons b a)) :
    HasNondegenerateHessianAt (potential (Fin.cons t q) (Fin.cons b a)) x ↔
      Function.Injective (fderiv ℝ (sourceMap q a) (t,x)) :=
  (spatial_regular_iff q a ht he).trans
    (sourceMap_fderiv_injective_iff q a ((equilibrium_param q a ht b x).mp he).1).symm

-- adapted from `OMA.Morse.persistent_point` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private lemma persistent_point {t : ℝ} (ht : t ≠ 0) {b x : E}
    (he : x ∈ equilibria (Fin.cons t q) (Fin.cons b a))
    (hn : HasNondegenerateHessianAt (potential (Fin.cons t q) (Fin.cons b a)) x) :
    ∃ g : (ℝ × E) → E, Tendsto g (𝓝 (t,b)) (𝓝 x) ∧
      ∀ᶠ p in 𝓝 (t,b), g p ∈ equilibria (Fin.cons p.1 q) (Fin.cons p.2 a) := by
  obtain ⟨hdom, hmap⟩ := (equilibrium_param q a ht b x).mp he
  let D := fderiv ℝ (sourceMap q a) (t,x)
  have hi : Function.Injective D := (regular_iff q a ht he).mp hn
  -- adapted from `OMA.Morse.equivOfInj` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
  let L : (ℝ × E) ≃L[ℝ] (ℝ × E) :=
    ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr
        ((LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hi))
  have h : HasStrictFDerivAt (sourceMap q a) (L : (ℝ × E) →L[ℝ] (ℝ × E)) (t,x) :=
    (sourceMap_smooth q a hdom).hasStrictFDerivAt one_ne_zero
  let g := h.localInverse (sourceMap q a) L (t,x)
  have hg : Tendsto g (𝓝 (t,b)) (𝓝 (t,x)) := hmap ▸ h.localInverse_tendsto
  have hr : ∀ᶠ p in 𝓝 (t,b), sourceMap q a (g p) = p :=
    hmap ▸ h.eventually_right_inverse
  refine ⟨fun p => (g p).2, continuous_snd.continuousAt.tendsto.comp hg, ?_⟩
  filter_upwards [hg (domain_nhds q a hdom), hr] with p hp hright
  have hfirst : (g p).1 = p.1 := by
    have heq := congrArg Prod.fst hright
    exact heq
  have hpair : (p.1, (g p).2) = g p := Prod.ext hfirst.symm rfl
  have hp' : (p.1, (g p).2) ∈ domain q a := by
    rw [hpair]
    exact hp
  apply (equilibrium_param q a hp'.1 p.2 (g p).2).mpr
  exact ⟨hp', (congrArg (sourceMap q a) hpair).trans hright⟩

-- adapted from `OMA.Morse.regular_near` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
private lemma regular_near {p : ℝ × E} {U : Set (ℝ × E)} (hU : U ∈ 𝓝 p) :
    ∃ r ∈ U, r.1 + (∑ j, q j) ≠ 0 ∧
      (r.1 ≠ 0 → ∀ x ∈ equilibria (Fin.cons r.1 q) (Fin.cons r.2 a),
        HasNondegenerateHessianAt (potential (Fin.cons r.1 q) (Fin.cons r.2 a)) x) := by
  let G := sourceMap q a
  let bad := {x ∈ domain q a | ¬ Function.Injective (fderiv ℝ G x)}
  let μ := (Module.Free.chooseBasis ℝ (ℝ × E)).addHaar
  let _ : μ.IsAddHaarMeasure := isAddHaarMeasure_basis_addHaar _
  have hnull : μ (G '' bad) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (f' := fun x => fderiv ℝ G x)
    · exact fun x hx =>
        ((sourceMap_smooth q a hx.1).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr (fun hk => hx.2 (LinearMap.ker_eq_bot.mp hk))
  let W : Set (ℝ × E) := {r | r.1 + (∑ j, q j) ≠ 0}
  have hW : IsOpen W := isOpen_ne_fun (continuous_fst.add continuous_const) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hcenter : ∃ r ∈ Metric.ball p ε, r ∈ W := by
    by_cases hp : p ∈ W
    · exact ⟨p, Metric.mem_ball_self hε, hp⟩
    · refine ⟨(p.1 + ε / 2, p.2), ?_, ?_⟩
      · rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq,
          add_sub_cancel_left, abs_of_pos (half_pos hε)]
        exact ⟨half_lt_self hε, hε⟩
      · have hz : p.1 + (∑ j, q j) = 0 := not_ne_iff.mp hp
        change p.1 + ε / 2 + (∑ j, q j) ≠ 0
        intro h
        linarith
  obtain ⟨s, hs, hsW⟩ := hcenter
  have hV : U ∩ W ∈ 𝓝 s :=
    inter_mem (mem_of_superset (Metric.isOpen_ball.mem_nhds hs) hball) (hW.mem_nhds hsW)
  have hsub : ¬ U ∩ W ⊆ G '' bad := by
    intro h
    exact (Measure.measure_pos_of_mem_nhds μ hV).not_ge (hnull ▸ measure_mono h)
  obtain ⟨r, hr, hreg⟩ := Set.not_subset.mp hsub
  refine ⟨r, hr.1, hr.2, fun ht x hx => (regular_iff q a ht hx).mpr ?_⟩
  by_contra hn
  obtain ⟨hd, he⟩ := (equilibrium_param q a ht r.2 x).mp hx
  exact hreg ⟨(r.1,x), ⟨hd, hn⟩, he⟩

end SourceMap

/-- Full affine span persists when one site moves slightly. -/
private lemma span_near {n : ℕ} (a : Fin n → E) {b : E}
    (hb : affineSpan ℝ (Set.range (Fin.cons b a)) = ⊤) :
    ∀ᶠ c in 𝓝 b, affineSpan ℝ (Set.range (Fin.cons c a)) = ⊤ := by
  let S := affineSpan ℝ (Set.range a)
  have hle (c : E) : S ≤ affineSpan ℝ (Set.range (Fin.cons c a)) := by
    rw [Fin.range_cons]
    exact affineSpan_mono ℝ (Set.subset_insert _ _)
  by_cases hs : S = ⊤
  · exact Eventually.of_forall fun c => top_unique (by simpa only [hs] using hle c)
  have hb' : b ∉ S := by
    intro h
    apply hs
    apply top_unique
    rw [← hb, Fin.range_cons]
    exact affineSpan_le_of_subset_coe (Set.insert_subset h (subset_affineSpan ℝ _))
  have hdim : Module.finrank ℝ E ≤ Module.finrank ℝ S.direction + 1 := by
    have h := finrank_vectorSpan_insert_le_set ℝ (Set.range a) b
    rw [← Fin.range_cons, ← direction_affineSpan, hb, AffineSubspace.direction_top,
      finrank_top, ← direction_affineSpan] at h
    exact h
  have hS : (S : Set E).Nonempty := by
    rcases S.eq_bot_or_nonempty with hbot | hne
    · rw [hbot, AffineSubspace.direction_bot, finrank_bot, finrank_euclideanSpace_fin] at hdim
      omega
    · exact hne
  filter_upwards [S.closed_of_finiteDimensional.isOpen_compl.mem_nhds hb'] with c hc
  let A := affineSpan ℝ (Set.range (Fin.cons c a))
  have hmem : c ∈ A := mem_affineSpan ℝ (Set.mem_range_self (f := Fin.cons c a) 0)
  have hSA : S < A := lt_of_le_of_ne (hle c) (fun h => hc (h ▸ hmem))
  have hrank := Submodule.finrank_lt_finrank_of_lt
    (AffineSubspace.direction_lt_of_nonempty hSA hS)
  exact (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨c, hmem⟩).mp
    (Submodule.eq_top_of_finrank_eq (le_antisymm A.direction.finrank_le (by omega)))

private lemma perturb {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (t : ℝ) (b : E)
    (ha : Function.Injective (Fin.cons b a)) (hq : ∀ j, (Fin.cons t q : Fin (n + 1) → ℝ) j ≠ 0)
    (hnd : ∀ x ∈ equilibria (Fin.cons t q) (Fin.cons b a),
      HasNondegenerateHessianAt (potential (Fin.cons t q) (Fin.cons b a)) x)
    (hspan : affineSpan ℝ (Set.range (Fin.cons b a)) = ⊤)
    (T : Set E) (hT : T.Finite) (hTE : T ⊆ equilibria (Fin.cons t q) (Fin.cons b a))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Q : Fin (n + 1) → ℝ) (A : Fin (n + 1) → E),
      (∀ j, dist (Q j) ((Fin.cons t q : Fin (n + 1) → ℝ) j) < δ ∧
        dist (A j) ((Fin.cons b a : Fin (n + 1) → E) j) < δ) ∧
      Function.Injective A ∧ (∀ j, Q j ≠ 0) ∧
      (∀ x ∈ equilibria Q A, HasNondegenerateHessianAt (potential Q A) x) ∧
      affineSpan ℝ (Set.range A) = ⊤ ∧ (∑ j, Q j) ≠ 0 ∧
      ∃ f : T ↪ equilibria Q A, ∀ x : T, dist (f x).val x.val < δ := by
  classical
  let _ : Fintype T := hT.fintype
  have ht : t ≠ 0 := hq 0
  obtain ⟨hb, ha'⟩ := Fin.cons_injective_iff.mp ha
  choose g hg hp using fun x : T => persistent_point q a ht (hTE x.2) (hnd x (hTE x.2))
  have hclose : ∀ᶠ r : ℝ × E in 𝓝 (t,b), ∀ x : T, dist (g x r) x.val < δ :=
    eventually_all.mpr fun x => hg x (Metric.ball_mem_nhds x.val hδ)
  -- adapted from `OMA.Morse.persistent_count` in Arxiv.2607.27197.maxwell_conjecture.iterated.lean
  have hinj : ∀ᶠ r : ℝ × E in 𝓝 (t,b), Function.Injective (fun x : T => g x r) := by
    apply eventually_all.mpr
    intro x
    apply eventually_all.mpr
    intro y
    by_cases hxy : x = y
    · exact Eventually.of_forall fun _ _ => hxy
    · have hn : (x.val,y.val) ∈ (Set.diagonal E)ᶜ := fun he => hxy (Subtype.ext he)
      filter_upwards [(hg x).prodMk_nhds (hg y) (isClosed_diagonal.isOpen_compl.mem_nhds hn)]
        with r hr
      exact fun he => (hr he).elim
  have ht' : ∀ᶠ r : ℝ × E in 𝓝 (t,b), r.1 ≠ 0 :=
    continuous_fst.continuousAt.tendsto (isOpen_compl_singleton.mem_nhds ht)
  have hsnd : Tendsto (Prod.snd : ℝ × E → E) (𝓝 (t,b)) (𝓝 b) :=
    continuous_snd.continuousAt
  have hnb : (Set.range a)ᶜ ∈ 𝓝 b :=
    (Set.finite_range a).isClosed.isOpen_compl.mem_nhds hb
  have hb' : ∀ᶠ r : ℝ × E in 𝓝 (t,b), r.2 ∉ Set.range a :=
    hsnd hnb
  have hspan' : ∀ᶠ r : ℝ × E in 𝓝 (t,b), affineSpan ℝ (Set.range (Fin.cons r.2 a)) = ⊤ :=
    hsnd (span_near a hspan)
  have hdist : ∀ᶠ r : ℝ × E in 𝓝 (t,b), dist r.1 t < δ ∧ dist r.2 b < δ := by
    filter_upwards [Metric.ball_mem_nhds (t,b) hδ] with r hr
    simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using hr
  have hpoints := eventually_all.mpr hp
  have hU := hdist.and (ht'.and (hb'.and (hspan'.and (hpoints.and (hinj.and hclose)))))
  obtain ⟨r, ⟨hr, hrt, hrb, hrs, hrp, hri, hrc⟩, htotal, hreg⟩ := regular_near q a hU
  refine ⟨Fin.cons r.1 q, Fin.cons r.2 a, ?_, Fin.cons_injective_of_injective hrb ha', ?_,
    hreg hrt, hrs, ?_, ?_⟩
  · rw [Fin.forall_fin_succ]
    exact ⟨hr, fun j => by simpa only [Fin.cons_succ, dist_self] using And.intro hδ hδ⟩
  · rw [Fin.forall_fin_succ]
    exact ⟨hrt, fun j => hq j.succ⟩
  · simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using htotal
  · refine ⟨⟨fun x => ⟨g x r, hrp x⟩, ?_⟩, hrc⟩
    intro x y hxy
    exact hri (congrArg Subtype.val hxy)

end OMA.MaxwellPerturbation

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R2_H2_R1.H1 := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    intro q a ha hq hn hspan T hT hTE δ hδ
    simpa only [Fin.cons_self_tail] using
      OMA.MaxwellPerturbation.perturb (Fin.tail q) (Fin.tail a) (q 0) (a 0)
        (by simpa only [Fin.cons_self_tail] using ha)
        (by simpa only [Fin.cons_self_tail] using hq)
        (by simpa only [Fin.cons_self_tail] using hn)
        (by simpa only [Fin.cons_self_tail] using hspan)
        T hT (by simpa only [Fin.cons_self_tail] using hTE) δ hδ
