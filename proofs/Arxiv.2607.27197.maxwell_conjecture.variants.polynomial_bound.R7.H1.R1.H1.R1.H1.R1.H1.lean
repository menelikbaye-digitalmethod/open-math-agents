import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H1_R1_H1_R1
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.GDelta.Basic

/-! Following the source-position map from the Morse regularity argument,
non-Morse equilibria give critical values. Sard makes that value set null.
Its compact exhaustion upgrades nullity to meagreness. -/

namespace OMA.MaxwellMovingSite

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
end SourcePosition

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

open Set

lemma bad_sources_meagre {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) :
    IsMeagre {b : E | ∃ x ∈ equilibria (Fin.cons 1 q) (Fin.cons b a),
      ¬ HasNondegenerateHessianAt (potential (Fin.cons 1 q) (Fin.cons b a)) x} := by
  let T := sourceMap q a
  let D := domain q a
  let bad := {x ∈ D | ¬ Function.Injective (fderiv ℝ T x)}
  have hD : IsOpen D := isOpen_iff_mem_nhds.mpr fun _ hx => domain_nhds q a hx
  have hT : ContDiffOn ℝ 1 T D := fun _ hx => (source_smooth q a hx).contDiffWithinAt
  have null : volume (T '' bad) = 0 := by
    apply MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun x => fderiv ℝ T x)
    · exact fun x hx => ((source_smooth q a hx.1).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
        (fun hk => hx.2 (LinearMap.ker_eq_bot.mp hk))
  have hdet : ContinuousOn (fun x => (fderiv ℝ T x).det) D :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hT.continuousOn_fderiv_of_isOpen hD le_rfl)
  let C : Set D := {x | (fderiv ℝ T (x : E)).det = 0}
  have hC : IsClosed C :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hdet) continuous_const
  let : LocallyCompactSpace D := hD.locallyCompactSpace
  have hCcompact : IsSigmaCompact C :=
    isSigmaCompact_univ.of_isClosed_subset hC (subset_univ _)
  have hbad : IsSigmaCompact bad := by
    convert hCcompact.image continuous_subtype_val using 1
    ext x
    change (x ∈ D ∧ ¬ Function.Injective (fderiv ℝ T x)) ↔ x ∈ Subtype.val '' C
    constructor
    · rintro ⟨hx, hk⟩
      exact ⟨⟨x, hx⟩, LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
        (fun he => hk (LinearMap.ker_eq_bot.mp he)), rfl⟩
    · rintro ⟨⟨y, hy⟩, he, rfl⟩
      exact ⟨hy, fun hi => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp he)
        (LinearMap.ker_eq_bot.mpr hi)⟩
  have himage : IsMeagre (T '' bad) := by
    obtain ⟨K, hK, hcov⟩ :=
      hbad.image_of_continuousOn (hT.continuousOn.mono fun _ hx => hx.1)
    rw [← hcov]
    apply isMeagre_iUnion
    intro j
    apply IsNowhereDense.isMeagre
    apply ((hK j).isClosed.isNowhereDense_iff).mpr
    by_contra hn
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hn
    have hpos : 0 < volume (interior (K j)) := Measure.measure_pos_of_mem_nhds volume
      (isOpen_interior.mem_nhds hx)
    exact hpos.not_ge (null ▸ measure_mono
      (interior_subset.trans (hcov ▸ subset_iUnion K j)))
  apply himage.mono
  rintro b ⟨x, hx, hdeg⟩
  obtain ⟨hd, he⟩ := (equilibrium_param q a b x).mp hx
  exact ⟨x, ⟨hd, fun hi => hdeg ((regular_iff q a hx).mpr hi)⟩, he⟩

lemma bad_sources_meagre_scaled {n : ℕ} (t : ℝ) (q : Fin n → ℝ) (a : Fin n → E)
    (ht : t ≠ 0) :
    IsMeagre {b : E | Function.Injective (Fin.cons b a) ∧
      ∃ x ∈ equilibria (Fin.cons t q) (Fin.cons b a),
        ¬ HasNondegenerateHessianAt (potential (Fin.cons t q) (Fin.cons b a)) x} := by
  apply (bad_sources_meagre (fun j => t⁻¹ * q j) a).mono
  rintro b ⟨_, x, hx, hdeg⟩
  have he : (fun j : Fin (n + 1) => t⁻¹ * (Fin.cons t q : Fin (n + 1) → ℝ) j) =
      Fin.cons 1 (fun j => t⁻¹ * q j) := by
    ext j
    refine Fin.cases ?_ (fun _ => ?_) j
    · simp [ht]
    · simp
  refine ⟨x, ?_, ?_⟩
  · rwa [← he, equilibria_scale _ (inv_ne_zero ht)]
  · simpa only [← he, hessian_scale_iff _ (inv_ne_zero ht) _ _
      ((mem_eq _ _ _).mp hx).1] using hdeg

end OMA.MaxwellMovingSite

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H1_R1_H1_R1.H1 := by
  intro n t q a ht _ _ _
  exact OMA.MaxwellMovingSite.bad_sources_meagre_scaled t q a ht
