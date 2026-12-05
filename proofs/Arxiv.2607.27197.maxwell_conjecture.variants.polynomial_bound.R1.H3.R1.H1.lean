import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R1
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Eliminating balanced equilibria with one weak charge

For fixed original charges, a balanced equilibrium determines both the
strength and the position of the new charge. The exceptional parameter
pairs lie in a smooth image from three dimensions to four and have volume
zero. Finite samples of nondegenerate equilibria persist in an open
neighborhood of zero added strength, which contains positive strengths
outside this exceptional set.

The derivative and Hessian criteria for the Coulomb field are adapted from
the project's Morse counterexample proof (PR #1756).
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
lemma coulomb_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 coulomb v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  exact ((hn.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr h))).smul contDiffAt_id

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


end OMA.MaxwellTransfer


/- Persistence of a finite sample under joint perturbation of the inserted charge strength and position. -/

open Filter
open scoped Topology BigOperators

noncomputable section

namespace MaxwellMovingInsertion

open Arxiv.«2607.27197» OMA.MaxwellTransfer

abbrev E := EuclideanSpace ℝ (Fin 3)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The derivative of a parametrized field in the spatial variable. -/
private lemma spatialDeriv {F : P × E → E} {p : P × E} (h : DifferentiableAt ℝ F p) :
    fderiv ℝ (fun x => F (p.1, x)) p.2 = (fderiv ℝ F p).comp (.inr ℝ P E) := by
  rcases p with ⟨t, x⟩
  exact (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv

variable [CompleteSpace P]

/-- The implicit branch preserves both the field equation and spatial invertibility. -/
theorem fieldBranch {F : P × E → E} {p₀ : P} {x : E}
    (hs : ContDiffAt ℝ 1 F (p₀,x)) (hzero : F (p₀,x) = 0)
    (hinv : (fderiv ℝ (fun y => F (p₀,y)) x).IsInvertible) :
    ∃ g : P → E, Tendsto g (𝓝 p₀) (𝓝 x) ∧
      ∀ᶠ t in 𝓝 p₀, F (t, g t) = 0 ∧ (fderiv ℝ (fun y => F (t,y)) (g t)).IsInvertible := by
  let p : P × E := (p₀,x)
  change (fderiv ℝ (fun y => F (p.1, y)) p.2).IsInvertible at hinv
  rw [spatialDeriv (hs.differentiableAt one_ne_zero)] at hinv
  let g := hs.implicitFunction one_ne_zero hinv
  have hg : Tendsto g (𝓝 p₀) (𝓝 x) :=
    (hs.hasStrictFDerivAt one_ne_zero).tendsto_implicitFunctionOfProdDomain hinv
  refine ⟨g, hg, ?_⟩
  have hc : ContinuousAt (fun q : P × E =>
      (fderiv ℝ F q).comp (.inr ℝ P E)) p := by
    have hf := (hs.fderiv_right (m := 0) (by simp)).continuousAt
    exact hf.clm_comp continuousAt_const
  have hopen : IsOpen {L : E →L[ℝ] E | L.IsInvertible} := ContinuousLinearEquiv.isOpen
  have hinv' := hc.tendsto (hopen.mem_nhds hinv)
  have hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q :=
    (hs.eventually (by norm_num)).mono fun q hq => hq.differentiableAt one_ne_zero
  have hp : Tendsto (fun t => (t,g t)) (𝓝 p₀) (𝓝 p) := tendsto_id.prodMk_nhds hg
  filter_upwards [hs.eventually_apply_implicitFunction one_ne_zero hinv, hp hinv', hp hd]
    with t he hi hed
  exact ⟨he.trans hzero, spatialDeriv hed ▸ hi⟩


theorem insertBranch {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (b : E)
    {x : E} (hx : x ∈ nondegenerateEquilibria q a) (hb : x ≠ b) :
    ∃ g : (ℝ × E) → E, Tendsto g (𝓝 (0,b)) (𝓝 x) ∧
      ∀ᶠ t in 𝓝 (0,b), g t ∈ nondegenerateEquilibria (Fin.cons t.1 q) (Fin.cons t.2 a) := by
  obtain ⟨ha, hz⟩ := (mem_eq q a x).mp hx.1
  let F : (ℝ × E) × E → E := fun ty => ty.1.1 • coulomb (ty.2 - ty.1.2) + force q a ty.2
  have hF (t : ℝ × E) (y : E) :
      F (t,y) = force (Fin.cons t.1 q) (Fin.cons t.2 a) y := by
    simp only [F, force, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hF0 : (fun y => F ((0,b),y)) = force q a := by
    funext y
    simp [F]
  have hdiff : ContDiffAt ℝ 1 F ((0,b),x) := by
    have hs : ContDiffAt ℝ 1 (fun ty : (ℝ × E) × E => ty.2 - ty.1.2) ((0,b),x) :=
      contDiffAt_snd.sub (contDiffAt_snd.comp _ contDiffAt_fst)
    exact ((contDiffAt_fst.comp _ contDiffAt_fst).smul
      ((coulomb_smooth (sub_ne_zero.mpr hb)).comp ((0,b),x) hs)).add
      ((force_smooth q a ha).comp ((0,b),x) contDiffAt_snd)
  have hinj := (hessian_iff_inj q a ha).mp hx.2
  let L := fderiv ℝ (force q a) x
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp hinj
  have hi : (fderiv ℝ (fun y => F ((0,b),y)) x).IsInvertible := by
    rw [hF0]
    exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsur), rfl⟩
  obtain ⟨g, hg, he⟩ := fieldBranch hdiff (congrFun hF0 x |>.trans hz) hi
  refine ⟨g, hg, ?_⟩
  have ha' : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ a i :=
    eventually_all.mpr fun i => isOpen_compl_singleton.mem_nhds (ha i)
  have hb' : ∀ᶠ t in 𝓝 (0,b), g t ≠ t.2 := by
    have ht : Tendsto (fun t => (g t, t.2)) (𝓝 (0,b)) (𝓝 (x,b)) :=
      hg.prodMk_nhds continuous_snd.continuousAt
    exact ht (isClosed_diagonal.isOpen_compl.mem_nhds hb)
  filter_upwards [he, hg ha', hb'] with t ht htail hhead
  have haway : ∀ i, g t ≠ (Fin.cons t.2 a : Fin (n + 1) → E) i := by
    simpa [Fin.forall_fin_succ] using And.intro hhead htail
  have hforce : (fun y => F (t,y)) = force (Fin.cons t.1 q) (Fin.cons t.2 a) := funext (hF t)
  have heq := (mem_eq (Fin.cons t.1 q) (Fin.cons t.2 a) (g t)).mpr
    ⟨haway, (hF t (g t)).symm.trans ht.1⟩
  refine ⟨heq, (hessian_iff_inj (Fin.cons t.1 q) (Fin.cons t.2 a) haway).mpr ?_⟩
  obtain ⟨l, hl⟩ := ht.2
  rw [hforce] at hl
  rw [← hl]
  exact l.injective

theorem insertSample {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (b : E)
    (S : Set E) (hS : S.Finite) (hs : S ⊆ nondegenerateEquilibria q a)
    (hb : b ∉ S) :
    ∀ᶠ t in 𝓝 (0,b), Nonempty (S ↪ nondegenerateEquilibria (Fin.cons t.1 q) (Fin.cons t.2 a)) := by
  classical
  let := hS.fintype
  choose g hg hm using fun i : S => insertBranch q a b (hs i.2) (ne_of_mem_of_not_mem i.2 hb)
  have hinj : ∀ᶠ t in 𝓝 (0,b), Function.Injective (fun i : S => g i t) := by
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

end MaxwellMovingInsertion


/- The exceptional strengths and positions of one new charge have volume zero. -/

namespace OMA.MaxwellTransfer

open Arxiv.«2607.27197» Filter InnerProductSpace MeasureTheory
open scoped Topology

noncomputable def totalWeight {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) : ℝ :=
  ∑ j, q j / ‖x - a j‖ ^ 3

private lemma totalWeight_smooth {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) : ContDiffAt ℝ 1 (totalWeight q a) x := by
  unfold totalWeight
  apply ContDiffAt.sum
  intro j _
  have hsub : ContDiffAt ℝ 1 (fun y : E => y - a j) x := contDiffAt_id.sub contDiffAt_const
  exact contDiffAt_const.div ((hsub.norm ℝ (sub_ne_zero.mpr (hx j))).pow 3)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx j))))

private noncomputable def balancedSource {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    ℝ × E :=
  let v := (totalWeight q a x)⁻¹ • force q a x
  (-totalWeight q a x * ‖v‖ ^ 3, x - v)

private lemma balancedSource_smooth {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) (hS : totalWeight q a x ≠ 0) (hF : force q a x ≠ 0) :
    ContDiffAt ℝ 1 (balancedSource q a) x := by
  have hweight := totalWeight_smooth q a hx
  have hv := (hweight.inv hS).smul (force_smooth q a hx)
  exact (hweight.neg.mul ((hv.norm ℝ (smul_ne_zero (inv_ne_zero hS) hF)).pow 3)).prodMk
    (contDiffAt_id.sub hv)

private lemma eq_balancedSource {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x b : E} {t : ℝ}
    (ht : t ≠ 0) (he : x ∈ equilibria (Fin.cons t q) (Fin.cons b a))
    (hz : totalWeight (Fin.cons t q) (Fin.cons b a) x = 0) :
    (∀ j, x ≠ a j) ∧ totalWeight q a x ≠ 0 ∧ force q a x ≠ 0 ∧
      balancedSource q a x = (t, b) := by
  obtain ⟨haw, hf⟩ := (mem_eq _ _ _).mp he
  have hxb : x - b ≠ 0 := sub_ne_zero.mpr (haw 0)
  have hn : ‖x - b‖ ^ 3 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hxb)
  have ht' : t / ‖x - b‖ ^ 3 ≠ 0 := div_ne_zero ht hn
  have hS : totalWeight q a x = -(t / ‖x - b‖ ^ 3) := by
    unfold totalWeight at hz
    rw [Fin.sum_univ_succ] at hz
    simp only [Fin.cons_zero, Fin.cons_succ] at hz
    exact eq_neg_of_add_eq_zero_right hz
  have hs : totalWeight q a x ≠ 0 := by rw [hS]; exact neg_ne_zero.mpr ht'
  have hF : force q a x = totalWeight q a x • (x - b) := by
    unfold force at hf
    rw [Fin.sum_univ_succ] at hf
    simp only [Fin.cons_zero, Fin.cons_succ] at hf
    have hh : force q a x = -(t • coulomb (x - b)) := eq_neg_of_add_eq_zero_right hf
    rw [hh, hS, coulomb, smul_smul, ← div_eq_mul_inv, neg_smul]
  have hv : (totalWeight q a x)⁻¹ • force q a x = x - b := by
    rw [hF, smul_smul, inv_mul_cancel₀ hs, one_smul]
  refine ⟨fun j => haw j.succ, hs, fun h => smul_ne_zero hs hxb (hF.symm.trans h), ?_⟩
  simp only [balancedSource, hv]
  congr 1
  · rw [hS, neg_neg, div_mul_cancel₀ _ hn]
  · abel

/-- Balance at an equilibrium occurs for a null set of choices of the new site
and nonzero charge strength. -/
lemma balanced_parameters_null {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) :
    volume {p : ℝ × E | p.1 ≠ 0 ∧ ∃ x ∈ equilibria (Fin.cons p.1 q) (Fin.cons p.2 a),
      totalWeight (Fin.cons p.1 q) (Fin.cons p.2 a) x = 0} = 0 := by
  let T : ℝ × E → ℝ × E := fun y => balancedSource q a y.2
  let domain : Set (ℝ × E) := {y | (∀ j, y.2 ≠ a j) ∧
    totalWeight q a y.2 ≠ 0 ∧ force q a y.2 ≠ 0}
  let b₁ := stdOrthonormalBasis ℝ ℝ
  let b₂ := stdOrthonormalBasis ℝ E
  let : (volume : Measure (ℝ × E)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod, ← b₁.addHaar_eq_volume, ← b₂.addHaar_eq_volume,
      ← Module.Basis.prod_addHaar]
    infer_instance
  have hnull : volume (T '' domain) = 0 := by
    let D : ℝ × E → (ℝ × E) →L[ℝ] (ℝ × E) := fun y =>
      (fderiv ℝ (balancedSource q a) y.2).comp (ContinuousLinearMap.snd ℝ ℝ E)
    apply MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := D)
    · intro y hy
      have h := (balancedSource_smooth q a hy.1 hy.2.1 hy.2.2).differentiableAt one_ne_zero
      exact (h.hasFDerivAt.comp y (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt).hasFDerivWithinAt
    · intro y _
      apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
      intro h
      have hz : D y (1, 0) = 0 := by simp [D]
      have hv := (LinearMap.ker_eq_bot.mp h) (hz.trans (map_zero (D y)).symm)
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg Prod.fst hv)
  apply measure_mono_null _ hnull
  rintro ⟨t, b⟩ ⟨ht, x, he, hz⟩
  obtain ⟨ha, hS, hF, hp⟩ := eq_balancedSource q a ht he hz
  exact ⟨(0, x), ⟨ha, hS, hF⟩, hp⟩

end OMA.MaxwellTransfer


/- Finite-sample transfer to a configuration with no balanced equilibrium. -/

open Filter MeasureTheory
open scoped Topology BigOperators

namespace OMA.MaxwellTransfer
open Arxiv.«2607.27197»

theorem insertUnbalancedSample (n : ℕ) (_hn : 0 < n)
    (q : Fin n → ℝ) (a : Fin n → E) (_ha : Function.Injective a) (_hq : ∀ j, q j ≠ 0)
    (k : ℕ) (hk : k ≤ (nondegenerateEquilibria q a).encard) :
    ∃ (t : ℝ) (b : E),
      0 < t ∧ b ∉ Set.range a ∧
      (∀ x ∈ equilibria (Fin.cons t q) (Fin.cons b a),
        ∑ j, (Fin.cons t q : Fin (n + 1) → ℝ) j / ‖x - (Fin.cons b a : Fin (n + 1) → E) j‖ ^ 3 ≠ 0) ∧
      k ≤ (nondegenerateEquilibria (Fin.cons t q) (Fin.cons b a)).encard := by
  classical
  obtain ⟨S, hS, hcard⟩ := Set.exists_subset_encard_eq hk
  have hSfin : S.Finite := Set.finite_of_encard_le_coe hcard.le
  have hfin : (S ∪ Set.range a).Finite := hSfin.union (Set.finite_range a)
  obtain ⟨b₀, hb₀⟩ := hfin.exists_notMem
  have hbS : b₀ ∉ S := fun hb => hb₀ (Or.inl hb)
  have hbA : b₀ ∉ Set.range a := fun hb => hb₀ (Or.inr hb)
  have hbAN : (Set.range a)ᶜ ∈ 𝓝 b₀ := (Set.finite_range a).isClosed.isOpen_compl.mem_nhds hbA
  have havoid : ∀ᶠ p : ℝ × E in 𝓝 (0,b₀), p.2 ∉ Set.range a :=
    (continuous_snd.continuousAt : Tendsto (fun p : ℝ × E => p.2) (𝓝 (0,b₀)) (𝓝 b₀)) hbAN
  have hsamp := MaxwellMovingInsertion.insertSample q a b₀ S hSfin hS hbS
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (havoid.and hsamp)
  let U : Set (ℝ × E) := Metric.ball (0,b₀) r ∩ {p | 0 < p.1}
  have hUopen : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_fst)
  have hp₀ : (r / 2, b₀) ∈ U := by
    refine ⟨?_, half_pos hr⟩
    change max (dist (r / 2) 0) (dist b₀ b₀) < r
    exact max_lt (by simpa [Real.dist_eq, abs_of_pos hr] using half_lt_self hr)
      (by simpa using hr)
  let bad : Set (ℝ × E) :=
    {p | p.1 ≠ 0 ∧ ∃ x ∈ equilibria (Fin.cons p.1 q) (Fin.cons p.2 a),
      totalWeight (Fin.cons p.1 q) (Fin.cons p.2 a) x = 0}
  have hnull : volume bad = 0 := balanced_parameters_null q a
  have hsub : ¬ U ⊆ bad := by
    intro h
    exact (Measure.measure_pos_of_mem_nhds volume (hUopen.mem_nhds hp₀)).not_ge
      (hnull ▸ measure_mono h)
  obtain ⟨p, hpU, hpg⟩ := Set.not_subset.mp hsub
  obtain ⟨hpA, ⟨emb⟩⟩ := hball hpU.1
  have ht : 0 < p.1 := hpU.2
  refine ⟨p.1, p.2, ht, hpA, ?_, ?_⟩
  · intro x hx he
    exact hpg ⟨ht.ne', x, hx, he⟩
  · calc
      (k : ℕ∞) = S.encard := hcard.symm
      _ ≤ (nondegenerateEquilibria (Fin.cons p.1 q) (Fin.cons p.2 a)).encard := emb.encard_le

end OMA.MaxwellTransfer

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R1.H1 := OMA.MaxwellTransfer.insertUnbalancedSample
