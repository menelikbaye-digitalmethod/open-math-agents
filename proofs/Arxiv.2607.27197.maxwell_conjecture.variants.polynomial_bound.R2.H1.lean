import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Extending the affine span while preserving finite equilibrium counts

Start with a finite sample of Morse equilibria. Choose a new site outside
both the sample and the old affine span. The implicit function theorem
continues the sample to small positive strengths at that site and preserves
its nonsingular Hessians. Normalize the new strength to one, then vary its
position to a regular value within the complement of the old span.

The source-position map, Hessian criterion and regular-value proof generalize
the five-charge argument in Pantelis Papageorgiou's merged Maxwell
counterexample_morse proof (project PR #1756) to arbitrary signed tails.
-/
namespace OMA.MaxwellTransfer

open Arxiv.«2607.27197» Filter InnerProductSpace MeasureTheory
open scoped Topology Gradient RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 3)

abbrev Dual := E →L[ℝ] ℝ

lemma grad_zero {V : E → ℝ} {x} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

lemma hessian_iff (V : E → ℝ) (x : E) :
    HasNondegenerateHessianAt V x ↔ (fderiv ℝ (fderiv ℝ V) x).IsInvertible := by
  let L := fderiv ℝ (fderiv ℝ V) x
  change (∀ v : E, v ≠ 0 → ∃ w, iteratedFDeriv ℝ 2 V x ![v,w] ≠ 0) ↔ L.IsInvertible
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∀ v : E, v ≠ 0 → ∃ w, L v w ≠ 0) ↔ L.IsInvertible
  constructor
  · intro h
    have hk : L.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra hn
      obtain ⟨w, hw⟩ := h v hn
      change L v = 0 at hv
      exact hw (by rw [hv]; rfl)
    have hdim : Module.finrank ℝ E = Module.finrank ℝ Dual :=
      (toDual ℝ E).toLinearEquiv.finrank_eq
    have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (LinearMap.ker_eq_bot.mp hk))
    exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, rfl⟩
  · rintro ⟨A,hA⟩ v hv
    by_contra! h
    apply hv
    apply A.injective
    rw [map_zero]
    change (A : E →L[ℝ] Dual) v = 0
    rw [hA]
    ext w
    exact h w
lemma dist_derivative (a x : E) (h : x ≠ a) :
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

noncomputable def dCharge (q : ℝ) (a x : E) : E →L[ℝ] ℝ :=
  (-q / dist x a ^ 3) • innerSL ℝ (x-a)

lemma charge_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) (dCharge q a x) x := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := dist_derivative a x h
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q using 1
  dsimp [dCharge]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp
lemma potential_derivative {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = ∑ j, dCharge (q j) (a j) x := by
  exact (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => charge_derivative (q j) (a j) x (hx j))).fderiv

noncomputable def coulomb (v : E) : E := (‖v‖ ^ 3)⁻¹ • v
noncomputable def undo (w : E) : E := (Real.sqrt ‖w‖ ^ 3)⁻¹ • w

lemma norm_coulomb (v : E) : ‖coulomb v‖ = (‖v‖⁻¹)^2 := by
  by_cases h : v = 0
  · simp [h, coulomb]
  rw [coulomb, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp [norm_ne_zero_iff.mpr h]

lemma undo_coulomb (v : E) : undo (coulomb v) = v := by
  by_cases h : v = 0
  · simp [h, coulomb, undo]
  rw [undo, norm_coulomb, Real.sqrt_sq (by positivity), coulomb, smul_smul]
  simp [norm_ne_zero_iff.mpr h]

lemma coulomb_undo (v : E) : coulomb (undo v) = v := by
  by_cases h : v = 0
  · simp [h, coulomb, undo]
  have hs := Real.sqrt_pos.mpr (norm_pos_iff.mpr h)
  have hn : ‖undo v‖ = (Real.sqrt ‖v‖)⁻¹ := by
    rw [undo, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
    nlinarith [Real.sq_sqrt (norm_nonneg v)]
  rw [coulomb, hn, undo, smul_smul]
  simp [hs.ne']

lemma coulomb_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 coulomb v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  exact ((hn.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr h))).smul contDiffAt_id

lemma undo_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 undo v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  have hp := norm_pos_iff.mpr h
  exact (((hn.sqrt hp.ne').pow 3).inv (pow_ne_zero 3 (Real.sqrt_pos.mpr hp).ne')).smul contDiffAt_id

noncomputable def force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :=
  ∑ j, q j • coulomb (x - a j)

lemma force_smooth {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) : ContDiffAt ℝ 1 (force q a) x := by
  unfold force
  apply ContDiffAt.sum
  intro j _
  have hs : ContDiffAt ℝ 1 (fun y : E => y - a j) x := contDiffAt_id.sub contDiffAt_const
  have hk := (coulomb_smooth (sub_ne_zero.mpr (hx j))).comp x hs
  exact (contDiffAt_const (c := q j)).smul hk

lemma deriv_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = (innerSL ℝ) (-force q a x) := by
  rw [potential_derivative _ _ _ hx, force, map_neg, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [dCharge, coulomb, map_smul, smul_smul, dist_eq_norm, div_eq_mul_inv]

lemma mem_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ force q a x = 0 := by
  change (x ∉ Set.range a ∧ _) ↔ _
  have haway : x ∉ Set.range a ↔ ∀ j, x ≠ a j := by simp [eq_comm]
  rw [haway]
  apply and_congr_right
  intro hx
  rw [grad_zero, deriv_force q a hx]
  change (toDual ℝ E) (-force q a x) = 0 ↔ _
  simp

lemma hessian_iff_inj {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential q a) x ↔ Function.Injective (fderiv ℝ (force q a) x) := by
  have hh : fderiv ℝ (potential q a) =ᶠ[𝓝 x] fun y => innerSL ℝ (-force q a y) := by
    filter_upwards [eventually_all.mpr (fun j => isOpen_compl_singleton.mem_nhds (hx j))] with y hy
    exact deriv_force q a hy
  have hd := (innerSL ℝ (E := E)).hasFDerivAt.comp x
    ((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt.neg
  rw [hessian_iff, hh.fderiv_eq]
  change (fderiv ℝ (innerSL ℝ (E := E) ∘ (-force q a)) x).IsInvertible ↔ _
  rw [hd.fderiv]
  let L := fderiv ℝ (force q a) x
  constructor
  · rintro ⟨A, hA⟩ v w h
    apply A.injective
    change (A : E →L[ℝ] (E →L[ℝ] ℝ)) v = (A : E →L[ℝ] (E →L[ℝ] ℝ)) w
    rw [hA]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, h]
  · intro h
    have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp h
    let B := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
      (LinearMap.range_eq_top.mpr hsur)
    refine ⟨(B.trans (ContinuousLinearEquiv.neg ℝ)).trans (toDual ℝ E).toContinuousLinearEquiv, ?_⟩
    rfl

section SourcePosition

variable {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)

noncomputable def sourceMap (x : E) := x + undo (force q a x)

def domain : Set E := {x | (∀ i, x ≠ a i) ∧ force q a x ≠ 0}

lemma domain_nhds {x : E} (h : x ∈ domain q a) : domain q a ∈ 𝓝 x := by
  exact Filter.inter_mem (eventually_all.mpr fun i => isOpen_compl_singleton.mem_nhds (h.1 i))
    ((force_smooth q a h.1).continuousAt.tendsto (isOpen_compl_singleton.mem_nhds h.2))

lemma source_smooth {x : E} (hx : x ∈ domain q a) : ContDiffAt ℝ 1 (sourceMap q a) x :=
  contDiffAt_id.add ((undo_smooth hx.2).comp x (force_smooth q a hx.1))

lemma coulomb_neg (v : E) : coulomb (-v) = -coulomb v := by simp [coulomb]

lemma source_force (b x : E) :
    force (Fin.cons 1 q) (Fin.cons b a) x =
      coulomb (sourceMap q a x - x) - coulomb (b-x) := by
  have ho : coulomb (x - b) = -coulomb (b - x) := by rw [← neg_sub b x, coulomb_neg]
  simp only [force, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_smul, sourceMap,
    add_sub_cancel_left, coulomb_undo, ho]
  abel

lemma equilibrium_param (b x : E) :
    x ∈ equilibria (Fin.cons 1 q) (Fin.cons b a) ↔ x ∈ domain q a ∧ sourceMap q a x = b := by
  rw [mem_eq, source_force, sub_eq_zero, (Function.LeftInverse.injective undo_coulomb).eq_iff]
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have h0 : undo (0 : E) = 0 := by simp [undo]
  constructor
  · rintro ⟨⟨hb, ha⟩, he⟩
    have hmap : sourceMap q a x = b := sub_left_injective he
    refine ⟨⟨ha, ?_⟩, hmap⟩
    intro hz
    simp [sourceMap, hz, h0, hb] at hmap
  · rintro ⟨h, rfl⟩
    refine ⟨⟨?_, h.1⟩, rfl⟩
    intro he
    have hu : undo (force q a x) = 0 := by
      have := congrArg (fun y => y - x) he
      simpa [sourceMap] using this.symm
    apply h.2
    rw [← coulomb_undo (force q a x), hu]
    simp [coulomb]

lemma kernel_injective {v : E} (hv : v ≠ 0) : Function.Injective (fderiv ℝ coulomb v) := by
  have hw : coulomb v ≠ 0 := by
    intro h
    have := undo_coulomb v
    exact hv (by simpa [h, undo] using this.symm)
  have hd := ((undo_smooth hw).differentiableAt one_ne_zero).hasFDerivAt.comp v
    ((coulomb_smooth hv).differentiableAt one_ne_zero).hasFDerivAt
  have he : undo ∘ coulomb = id := funext undo_coulomb
  rw [he] at hd
  have hid := hd.unique (hasFDerivAt_id v)
  intro x y h
  have hvv := congrArg (fun L : E →L[ℝ] E => L x) hid
  have hww := congrArg (fun L : E →L[ℝ] E => L y) hid
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h] using hvv.symm.trans
    (show ((fderiv ℝ undo (coulomb v)).comp (fderiv ℝ coulomb v)) x = y by
      simpa only [ContinuousLinearMap.comp_apply, h, ContinuousLinearMap.id_apply] using hww)

lemma regular_iff {b x : E} (he : x ∈ equilibria (Fin.cons 1 q) (Fin.cons b a)) :
    HasNondegenerateHessianAt (potential (Fin.cons 1 q) (Fin.cons b a)) x ↔
      Function.Injective (fderiv ℝ (sourceMap q a) x) := by
  obtain ⟨hdom, hm⟩ := (equilibrium_param q a b x).mp he
  obtain ⟨ha, _⟩ := (mem_eq _ _ _).mp he
  have hbx : b-x ≠ 0 := sub_ne_zero.mpr (ha 0).symm
  let K := fderiv ℝ coulomb (b-x)
  let T := fderiv ℝ (sourceMap q a) x
  have hC : HasFDerivAt coulomb K (b-x) := ((coulomb_smooth hbx).differentiableAt one_ne_zero).hasFDerivAt
  have hT : HasFDerivAt (sourceMap q a) T x := ((source_smooth q a hdom).differentiableAt one_ne_zero).hasFDerivAt
  have hC' : HasFDerivAt coulomb K (sourceMap q a x - x) := hm ▸ hC
  have h1 := hC'.comp (f := sourceMap q a - id) x (hT.sub (hasFDerivAt_id x))
  have h2 := hC.comp (f := (fun _ : E => b) - id) x ((hasFDerivAt_const b x).sub (hasFDerivAt_id x))
  have hh : HasFDerivAt (force (Fin.cons 1 q) (Fin.cons b a)) (K.comp T) x := by
    convert! h1.sub h2 using 1
    · funext y
      exact source_force q a b y
    · ext v : 1
      simp
  rw [hessian_iff_inj _ _ ha, hh.fderiv]
  exact ⟨fun h u v huv => h (congrArg K huv), (kernel_injective hbx).comp⟩
/-- Critical values of the source-position map have volume zero. -/
lemma regular_near {b : E} {U : Set E} (hU : U ∈ 𝓝 b) :
    ∃ c ∈ U, ∀ x ∈ equilibria (Fin.cons 1 q) (Fin.cons c a),
      HasNondegenerateHessianAt (potential (Fin.cons 1 q) (Fin.cons c a)) x := by
  let T := sourceMap q a
  let bad := {x ∈ domain q a | ¬ Function.Injective (fderiv ℝ T x)}
  have null : volume (T '' bad) = 0 := by
    apply MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun x => fderiv ℝ T x)
    · exact fun x hx => ((source_smooth q a hx.1).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr (fun hk => hx.2 (LinearMap.ker_eq_bot.mp hk))
  have hsub : ¬ U ⊆ T '' bad := by
    intro h
    exact (Measure.measure_pos_of_mem_nhds volume hU).not_ge (null ▸ measure_mono h)
  obtain ⟨c,hc,hreg⟩ := Set.not_subset.mp hsub
  refine ⟨c,hc,fun x hx => (regular_iff q a hx).mpr ?_⟩
  by_contra hn
  obtain ⟨hd,he⟩ := (equilibrium_param q a c x).mp hx
  exact hreg ⟨x,⟨hd,hn⟩,he⟩

noncomputable def equivOfInj (L : E →L[ℝ] E) (h : Function.Injective L) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp h))

lemma persistent_point {b x : E} (hx : x ∈ nondegenerateEquilibria (Fin.cons 1 q) (Fin.cons b a)) :
    ∃ g : E → E, Tendsto g (𝓝 b) (𝓝 x) ∧
      ∀ᶠ c in 𝓝 b, g c ∈ equilibria (Fin.cons 1 q) (Fin.cons c a) := by
  obtain ⟨hd, hm⟩ := (equilibrium_param q a b x).mp hx.1
  let L := equivOfInj _ ((regular_iff q a hx.1).mp hx.2)
  have h : HasStrictFDerivAt (sourceMap q a) (L : E →L[ℝ] E) x :=
    (source_smooth q a hd).hasStrictFDerivAt one_ne_zero
  let g := h.localInverse (sourceMap q a) L x
  have hg : Tendsto g (𝓝 b) (𝓝 x) := hm ▸ h.localInverse_tendsto
  have hr : ∀ᶠ c in 𝓝 b, sourceMap q a (g c) = c := hm ▸ h.eventually_right_inverse
  refine ⟨g,hg,?_⟩
  filter_upwards [hg (domain_nhds q a hd), hr] with c hc he
  exact (equilibrium_param q a c _).mpr ⟨hc,he⟩

lemma persistent_count {b : E} (k : ℕ) (h : (k : ℕ∞) ≤ (nondegenerateEquilibria (Fin.cons 1 q) (Fin.cons b a)).encard) :
    ∀ᶠ c in 𝓝 b, (k : ℕ∞) ≤ (equilibria (Fin.cons 1 q) (Fin.cons c a)).encard := by
  classical
  obtain ⟨s, hs, hcard⟩ := Set.exists_subset_encard_eq h
  have hf := Set.finite_of_encard_eq_coe (k := k) hcard
  let := hf.fintype
  choose g hg hm using fun i : s => persistent_point q a (hs i.2)
  have hinj : ∀ᶠ c in 𝓝 b, Function.Injective (fun i : s => g i c) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    · have hn : (i.val,j.val) ∈ (Set.diagonal E)ᶜ := fun he => hij (Subtype.ext he)
      filter_upwards [(hg i).prodMk_nhds (hg j) (isClosed_diagonal.isOpen_compl.mem_nhds hn)] with c hc
      exact fun he => (hc he).elim
  filter_upwards [hinj, eventually_all.mpr hm] with c hc hpoints
  have hsub : Set.range (fun i : s => g i c) ⊆ equilibria (Fin.cons 1 q) (Fin.cons c a) :=
    Set.range_subset_iff.mpr hpoints
  calc
    (k : ℕ∞) = s.encard := hcard.symm
    _ ≤ (Set.range (fun i : s => g i c)).encard := hc.encard_range
    _ ≤ _ := Set.encard_mono hsub

/-- Retain a finite number of nondegenerate equilibria while selecting an
all-nondegenerate configuration within any prescribed neighborhood of the moving site. -/
lemma perturb_regular {b : E} {U : Set E} (hU : U ∈ 𝓝 b) (k : ℕ)
    (hk : (k : ℕ∞) ≤ (nondegenerateEquilibria (Fin.cons 1 q) (Fin.cons b a)).encard) :
    ∃ c ∈ U,
      (∀ x ∈ equilibria (Fin.cons 1 q) (Fin.cons c a),
        HasNondegenerateHessianAt (potential (Fin.cons 1 q) (Fin.cons c a)) x) ∧
      (k : ℕ∞) ≤ (equilibria (Fin.cons 1 q) (Fin.cons c a)).encard := by
  obtain ⟨c, ⟨hc, hcount⟩, hreg⟩ := regular_near q a (Filter.inter_mem hU (persistent_count q a k hk))
  exact ⟨c, hc, hreg, hcount⟩

end SourcePosition

end OMA.MaxwellTransfer


/- Scaling all charge strengths preserves nondegenerate equilibria. -/

namespace OMA.MaxwellTransfer

open Arxiv.«2607.27197»

lemma force_scale {n : ℕ} (r : ℝ) (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    force (fun j => r * q j) a x = r • force q a x := by
  simp only [force, Finset.smul_sum, mul_smul]

lemma equilibria_scale {n : ℕ} (r : ℝ) (hr : r ≠ 0) (q : Fin n → ℝ) (a : Fin n → E) :
    equilibria (fun j => r * q j) a = equilibria q a := by
  ext x
  rw [mem_eq, mem_eq, force_scale]
  simp [hr]

lemma hessian_scale_iff {n : ℕ} (r : ℝ) (hr : r ≠ 0) (q : Fin n → ℝ)
    (a : Fin n → E) {x : E} (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential (fun j => r * q j) a) x ↔
      HasNondegenerateHessianAt (potential q a) x := by
  rw [hessian_iff_inj _ _ hx, hessian_iff_inj _ _ hx]
  have hfun : force (fun j => r * q j) a = r • force q a :=
    funext (force_scale r q a)
  rw [hfun, (((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt.const_smul r).fderiv]
  constructor
  · intro h y z he
    apply h
    change r • (fderiv ℝ (force q a) x) y = r • (fderiv ℝ (force q a) x) z
    rw [he]
  · intro h y z he
    apply h
    change r • (fderiv ℝ (force q a) x) y = r • (fderiv ℝ (force q a) x) z at he
    exact (smul_right_injective E hr) he

lemma nondegenerateEquilibria_scale {n : ℕ} (r : ℝ) (hr : r ≠ 0)
    (q : Fin n → ℝ) (a : Fin n → E) :
    nondegenerateEquilibria (fun j => r * q j) a = nondegenerateEquilibria q a := by
  ext x
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [equilibria_scale r hr]
  exact and_congr_right fun hx => hessian_scale_iff r hr q a ((mem_eq q a x).mp hx).1

lemma normalize_head {n : ℕ} (t : ℝ) (ht : t ≠ 0) (q : Fin n → ℝ) (a : Fin n → E) (b : E) :
    nondegenerateEquilibria (Fin.cons 1 (fun j => t⁻¹ * q j)) (Fin.cons b a) =
      nondegenerateEquilibria (Fin.cons t q) (Fin.cons b a) := by
  have he : (fun j : Fin (n + 1) => t⁻¹ * (Fin.cons t q : Fin (n + 1) → ℝ) j) = Fin.cons 1 (fun j => t⁻¹ * q j) := by
    ext j
    refine Fin.cases ?_ (fun _ => ?_) j
    · simp [ht]
    · simp
  rw [← he, nondegenerateEquilibria_scale _ (inv_ne_zero ht)]

end OMA.MaxwellTransfer


/- Persistence of a finite sample under insertion of a small point charge. -/

open Filter
open scoped Topology BigOperators

noncomputable section

namespace MaxwellPersistence

open Arxiv.«2607.27197» OMA.MaxwellTransfer

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The derivative of a parametrized field in the spatial variable. -/
private lemma spatialDeriv {F : ℝ × E → E} {p : ℝ × E} (h : DifferentiableAt ℝ F p) :
    fderiv ℝ (fun x => F (p.1, x)) p.2 = (fderiv ℝ F p).comp (.inr ℝ ℝ E) := by
  rcases p with ⟨t, x⟩
  exact (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv

/-- The implicit branch preserves both the field equation and spatial invertibility. -/
theorem fieldBranch {F : ℝ × E → E} {x : E}
    (hs : ContDiffAt ℝ 1 F (0,x)) (hzero : F (0,x) = 0)
    (hinv : (fderiv ℝ (fun y => F (0,y)) x).IsInvertible) :
    ∃ g : ℝ → E, Tendsto g (𝓝 0) (𝓝 x) ∧
      ∀ᶠ t in 𝓝 0, F (t, g t) = 0 ∧ (fderiv ℝ (fun y => F (t,y)) (g t)).IsInvertible := by
  let p : ℝ × E := (0,x)
  change (fderiv ℝ (fun y => F (p.1, y)) p.2).IsInvertible at hinv
  rw [spatialDeriv (hs.differentiableAt one_ne_zero)] at hinv
  let g := hs.implicitFunction one_ne_zero hinv
  have hg : Tendsto g (𝓝 0) (𝓝 x) :=
    (hs.hasStrictFDerivAt one_ne_zero).tendsto_implicitFunctionOfProdDomain hinv
  refine ⟨g, hg, ?_⟩
  have hc : ContinuousAt (fun q : ℝ × E =>
      (fderiv ℝ F q).comp (.inr ℝ ℝ E)) p := by
    have hf := (hs.fderiv_right (m := 0) (by simp)).continuousAt
    fun_prop
  have hopen : IsOpen {L : E →L[ℝ] E | L.IsInvertible} := ContinuousLinearEquiv.isOpen
  have hinv' := hc.tendsto (hopen.mem_nhds hinv)
  have hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q :=
    (hs.eventually (by norm_num)).mono fun q hq => hq.differentiableAt one_ne_zero
  have hp : Tendsto (fun t => (t,g t)) (𝓝 0) (𝓝 p) := tendsto_id.prodMk_nhds hg
  filter_upwards [hs.eventually_apply_implicitFunction one_ne_zero hinv, hp hinv', hp hd]
    with t he hi hed
  exact ⟨he.trans hzero, spatialDeriv hed ▸ hi⟩


theorem insertBranch {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (b : E)
    {x : E} (hx : x ∈ nondegenerateEquilibria q a) (hb : x ≠ b) :
    ∃ g : ℝ → E, Tendsto g (𝓝 0) (𝓝 x) ∧
      ∀ᶠ t in 𝓝 0, g t ∈ nondegenerateEquilibria (Fin.cons t q) (Fin.cons b a) := by
  obtain ⟨ha, hz⟩ := (mem_eq q a x).mp hx.1
  let F : ℝ × E → E := fun ty => ty.1 • coulomb (ty.2 - b) + force q a ty.2
  have hF (t : ℝ) (y : E) :
      F (t,y) = force (Fin.cons t q) (Fin.cons b a) y := by
    simp only [F, force, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hF0 : (fun y => F (0,y)) = force q a := by
    funext y
    simp [F]
  have hdiff : ContDiffAt ℝ 1 F (0,x) := by
    have hs : ContDiffAt ℝ 1 (fun ty : ℝ × E => ty.2 - b) (0,x) :=
      contDiffAt_snd.sub contDiffAt_const
    exact (contDiffAt_fst.smul ((coulomb_smooth (sub_ne_zero.mpr hb)).comp (0,x) hs)).add
      ((force_smooth q a ha).comp (0,x) contDiffAt_snd)
  have hinj := (hessian_iff_inj q a ha).mp hx.2
  let L := fderiv ℝ (force q a) x
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp hinj
  have hi : (fderiv ℝ (fun y => F (0,y)) x).IsInvertible := by
    rw [hF0]
    exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsur), rfl⟩
  obtain ⟨g, hg, he⟩ := fieldBranch hdiff (congrFun hF0 x |>.trans hz) hi
  refine ⟨g, hg, ?_⟩
  have hnew : ∀ i, x ≠ (Fin.cons b a : Fin (n + 1) → E) i := by
    simpa [Fin.forall_fin_succ] using And.intro hb ha
  have hav : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ (Fin.cons b a : Fin (n + 1) → E) i :=
    eventually_all.mpr fun i => isOpen_compl_singleton.mem_nhds (hnew i)
  filter_upwards [he, hg hav] with t ht haway
  have hforce : (fun y => F (t,y)) = force (Fin.cons t q) (Fin.cons b a) := funext (hF t)
  have heq := (mem_eq (Fin.cons t q) (Fin.cons b a) (g t)).mpr
    ⟨haway, (hF t (g t)).symm.trans ht.1⟩
  refine ⟨heq, (hessian_iff_inj (Fin.cons t q) (Fin.cons b a) haway).mpr ?_⟩
  obtain ⟨l, hl⟩ := ht.2
  rw [hforce] at hl
  rw [← hl]
  exact l.injective

theorem insertSample {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (b : E)
    (S : Set E) (hS : S.Finite) (hs : S ⊆ nondegenerateEquilibria q a)
    (hb : b ∉ S) :
    ∀ᶠ t in 𝓝 0, Nonempty (S ↪ nondegenerateEquilibria (Fin.cons t q) (Fin.cons b a)) := by
  classical
  let := hS.fintype
  choose g hg hm using fun i : S => insertBranch q a b (hs i.2) (ne_of_mem_of_not_mem i.2 hb)
  have hinj : ∀ᶠ t in 𝓝 0, Function.Injective (fun i : S => g i t) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    · have hn : (i.val,j.val) ∈ (Set.diagonal E)ᶜ := fun he => hij (Subtype.ext he)
      filter_upwards [(hg i).prodMk_nhds (hg j) (isClosed_diagonal.isOpen_compl.mem_nhds hn)] with t ht
      exact fun he => (ht he).elim
  filter_upwards [hinj, eventually_all.mpr hm] with t hinj hmem
  exact ⟨⟨fun i => ⟨g i t, hmem i⟩, fun _ _ h => hinj (congrArg Subtype.val h)⟩⟩


theorem exists_pos_insertSample {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (b : E)
    (S : Set E) (hS : S.Finite) (hs : S ⊆ nondegenerateEquilibria q a)
    (hb : b ∉ S) :
    ∃ t : ℝ, 0 < t ∧
      S.encard ≤ (nondegenerateEquilibria (Fin.cons t q) (Fin.cons b a)).encard := by
  obtain ⟨δ, hδ, ht⟩ := Metric.eventually_nhds_iff.mp (insertSample q a b S hS hs hb)
  have hp : 0 < δ / 2 := half_pos hδ
  have hd : dist (δ / 2) 0 < δ := by
    simpa [Real.dist_eq, abs_of_pos hδ] using half_lt_self hδ
  obtain ⟨e⟩ := ht hd
  exact ⟨δ / 2, hp, e.encard_le⟩

end MaxwellPersistence

namespace OMA.MaxwellTransfer
open MeasureTheory
open scoped Topology

lemma outside_sites_sample (A : AffineSubspace ℝ E) (hA : A ≠ ⊤) (s : Set E) (hs : s.Finite) :
    ∃ b : E, b ∉ A ∧ b ∉ s := by
  have hU : IsOpen (A : Set E)ᶜ := A.closed_of_finiteDimensional.isOpen_compl
  have hne : (A : Set E)ᶜ.Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro h
    have hu := Set.compl_empty_iff.mp h
    exact hA (top_unique (fun x _ => by change x ∈ (A : Set E); rw [hu]; trivial))
  have hm := hU.measure_pos volume hne
  by_contra! h
  have hsub : (A : Set E)ᶜ ⊆ s := fun x hx => h x hx
  exact hm.not_ge ((measure_mono hsub).trans_eq (hs.measure_zero volume))

end OMA.MaxwellTransfer

open Arxiv.«2607.27197» OMA.MaxwellTransfer

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2.H1 := by
  intro n hn q a ha hq hnd hproper k hk
  obtain ⟨S, hsub, hcard⟩ := Set.exists_subset_encard_eq hk
  have hfin := Set.finite_of_encard_eq_coe hcard
  obtain ⟨b, hb, hbS⟩ := outside_sites_sample _ hproper S hfin
  obtain ⟨t, ht, htcount⟩ := MaxwellPersistence.exists_pos_insertSample q a b S hfin
    (fun x hx => ⟨hsub hx, hnd x (hsub hx)⟩) hbS
  let q' := fun j => t⁻¹ * q j
  rw [← normalize_head t ht.ne' q a b, hcard] at htcount
  obtain ⟨c, hc, hreg, hcount⟩ := perturb_regular q' a
    ((affineSpan ℝ (Set.range a)).closed_of_finiteDimensional.isOpen_compl.mem_nhds hb)
    k htcount
  refine ⟨c, Fin.cons 1 q', hc, ?_, hreg, hcount⟩
  intro i
  refine Fin.cases one_ne_zero (fun j => ?_) i
  exact mul_ne_zero (inv_ne_zero ht.ne') (hq j)
