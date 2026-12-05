import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3
import Mathlib

/-!
# Integer witnesses for finite nondegenerate Maxwell equilibrium counts

The force varies smoothly with the charge strengths, sites, and test point
away from collisions. The implicit function theorem gives a distinct branch
of nondegenerate equilibria for each point of a finite sample, on a common
neighborhood of the original parameters. Approximation by rational numbers
preserves distinctness of the sites and the signs of the charges. Independent
positive rescalings of strengths and lengths then clear the denominators and
preserve the equilibrium count.

The field and Hessian calculations adapt the project's Morse counterexample
proof (PR #1756).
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



end MaxwellMovingInsertion

/- A finite sample of Morse equilibria persists when strengths and sites vary together. -/

open Filter
open scoped Topology BigOperators

noncomputable section

namespace MaxwellRationalPersistence

open Arxiv.«2607.27197» OMA.MaxwellTransfer

abbrev Params (n : ℕ) := (Fin n → ℝ) × (Fin n → E)

private theorem force_smooth_joint {n : ℕ} (p : Params n) {x : E}
    (ha : ∀ i, x ≠ p.2 i) :
    ContDiffAt ℝ 1 (fun z : Params n × E => force z.1.1 z.1.2 z.2) (p,x) := by
  apply ContDiffAt.sum
  intro j _
  have hq : ContDiffAt ℝ 1 (fun z : Params n × E => z.1.1 j) (p,x) :=
    (contDiffAt_apply ℝ ℝ j p.1).comp (p,x)
      (contDiffAt_fst.comp (p,x) contDiffAt_fst)
  have hs : ContDiffAt ℝ 1 (fun z : Params n × E => z.1.2 j) (p,x) :=
    (contDiffAt_apply ℝ E j p.2).comp (p,x)
      (contDiffAt_snd.comp (p,x) contDiffAt_fst)
  have hc : ContDiffAt ℝ 1 (fun z : Params n × E => coulomb (z.2 - z.1.2 j)) (p,x) :=
    (coulomb_smooth (sub_ne_zero.mpr (ha j))).comp (g := coulomb)
      (f := fun z : Params n × E => z.2 - z.1.2 j) (p,x) (contDiffAt_snd.sub hs)
  exact hq.smul hc

private theorem pointBranch {n : ℕ} (p : Params n) {x : E}
    (hx : x ∈ nondegenerateEquilibria p.1 p.2) :
    ∃ g : Params n → E, Tendsto g (𝓝 p) (𝓝 x) ∧
      ∀ᶠ z in 𝓝 p, g z ∈ nondegenerateEquilibria z.1 z.2 := by
  obtain ⟨ha, hz⟩ := (mem_eq p.1 p.2 x).mp hx.1
  let F : Params n × E → E := fun z => force z.1.1 z.1.2 z.2
  let L := fderiv ℝ (force p.1 p.2) x
  have hi := (hessian_iff_inj p.1 p.2 ha).mp hx.2
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) rfl).mp hi
  have hinv : (fderiv ℝ (fun y => F (p,y)) x).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr hs), rfl⟩
  obtain ⟨g, hg, he⟩ := MaxwellMovingInsertion.fieldBranch (force_smooth_joint p ha) hz hinv
  refine ⟨g, hg, ?_⟩
  have haway : ∀ᶠ z in 𝓝 p, ∀ j, g z ≠ z.2 j := by
    apply eventually_all.mpr
    intro j
    have hv : Continuous (fun z : Params n => z.2 j) :=
      (continuous_apply j).comp continuous_snd
    have ht : Tendsto (fun z => (g z, z.2 j)) (𝓝 p) (𝓝 (x,p.2 j)) :=
      hg.prodMk_nhds hv.continuousAt
    exact ht (isClosed_diagonal.isOpen_compl.mem_nhds (ha j))
  filter_upwards [he, haway] with z hz hza
  have heq := (mem_eq z.1 z.2 (g z)).mpr ⟨hza, hz.1⟩
  refine ⟨heq, (hessian_iff_inj z.1 z.2 hza).mpr ?_⟩
  obtain ⟨D, hD⟩ := hz.2
  change (D : E →L[ℝ] E) = fderiv ℝ (force z.1 z.2) (g z) at hD
  rw [← hD]
  exact D.injective

theorem sampleEventually {n : ℕ} (p : Params n) (S : Set E) (hS : S.Finite)
    (hs : S ⊆ nondegenerateEquilibria p.1 p.2) :
    ∀ᶠ z in 𝓝 p, Nonempty (S ↪ nondegenerateEquilibria z.1 z.2) := by
  classical
  let := hS.fintype
  choose g hg hm using fun i : S => pointBranch p (hs i.2)
  have hinj : ∀ᶠ z in 𝓝 p, Function.Injective (fun i : S => g i z) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    · have hn : (i.val,j.val) ∈ (Set.diagonal E)ᶜ := fun he => hij (Subtype.ext he)
      filter_upwards [(hg i).prodMk_nhds (hg j) (isClosed_diagonal.isOpen_compl.mem_nhds hn)]
        with z hz
      exact fun he => (hz he).elim
  filter_upwards [hinj, eventually_all.mpr hm] with z hinj hmem
  exact ⟨⟨fun i => ⟨g i z, hmem i⟩, fun _ _ h => hinj (congrArg Subtype.val h)⟩⟩

theorem sampleOpenNeighborhood {n : ℕ} (p : Params n) (S : Set E) (hS : S.Finite)
    (hs : S ⊆ nondegenerateEquilibria p.1 p.2) :
    ∃ U : Set (Params n), IsOpen U ∧ p ∈ U ∧ U ∈ 𝓝 p ∧
      ∀ z ∈ U, S.encard ≤ (nondegenerateEquilibria z.1 z.2).encard := by
  have h : ∀ᶠ z in 𝓝 p, S.encard ≤ (nondegenerateEquilibria z.1 z.2).encard :=
    (sampleEventually p S hS hs).mono fun _ ⟨e⟩ => e.encard_le
  obtain ⟨U, hU, hUopen, hpU⟩ := mem_nhds_iff.mp h
  exact ⟨U, hUopen, hpU, hUopen.mem_nhds hpU, fun _ hz => hU hz⟩

end MaxwellRationalPersistence

/- Rational charge strengths and site coordinates are dense in parameter space. -/

namespace OMA.MaxwellRational

open Filter
open scoped Topology

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev P (n : ℕ) := (Fin n → ℝ) × (Fin n → E)

noncomputable def castCharges {n : ℕ} (q : Fin n → ℚ) : Fin n → ℝ :=
  fun j => q j

noncomputable def castSites {n : ℕ} (a : Fin n → Fin 3 → ℚ) : Fin n → E :=
  fun j => WithLp.toLp 2 (fun k => (a j k : ℝ))

noncomputable def castParameters {n : ℕ}
    (p : (Fin n → ℚ) × (Fin n → Fin 3 → ℚ)) : P n :=
  (castCharges p.1, castSites p.2)

theorem castParameters_dense (n : ℕ) : DenseRange (castParameters (n := n)) := by
  have hrat : DenseRange (fun x : ℚ => (x : ℝ)) := Rat.denseRange_cast
  have hq : DenseRange (castCharges (n := n)) :=
    DenseRange.piMap (fun _ : Fin n => hrat)
  have hcoord : DenseRange (fun a : Fin 3 → ℚ => WithLp.toLp 2
      (fun k => (a k : ℝ))) := by
    let e := (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm
    exact e.surjective.denseRange.comp (DenseRange.piMap (fun _ : Fin 3 => hrat)) e.continuous
  have ha : DenseRange (castSites (n := n)) :=
    DenseRange.piMap (fun _ : Fin n => hcoord)
  exact hq.prodMap ha

/-- The distinct-site and nonzero-strength constraints are open. -/
theorem admissible_isOpen (n : ℕ) :
    IsOpen {p : P n | Function.Injective p.2 ∧ (∀ j, p.1 j ≠ 0)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hsites : ∀ᶠ s : P n in 𝓝 p, Function.Injective s.2 := by
    apply Eventually.mono
      (eventually_all.mpr (fun i : Fin n =>
        eventually_all.mpr (fun j : Fin n => ?_)) :
        ∀ᶠ s : P n in 𝓝 p, ∀ i j : Fin n, i ≠ j → s.2 i ≠ s.2 j)
      (fun _ hs i j hij => by
        by_contra hn
        exact hs i j hn hij)
    by_cases h : i = j
    · exact Eventually.of_forall (fun _ hn => (hn h).elim)
    · have hi : Continuous (fun s : P n => s.2 i) :=
        (continuous_apply i).comp continuous_snd
      have hj : Continuous (fun s : P n => s.2 j) :=
        (continuous_apply j).comp continuous_snd
      exact ((hi.continuousAt.ne_iff_eventually_ne hj.continuousAt).mp (hp.1.ne h)).mono
        (fun _ hne _ => hne)
  have hcharges : ∀ᶠ s : P n in 𝓝 p, ∀ j, s.1 j ≠ 0 := by
    apply eventually_all.mpr
    intro j
    have hj : Continuous (fun s : P n => s.1 j) :=
      (continuous_apply j).comp continuous_fst
    exact hj.continuousAt.eventually_ne (hp.2 j)
  exact hsites.and hcharges

theorem admissible_mem_nhds {n : ℕ} {p : P n} (ha : Function.Injective p.2)
    (hq : ∀ j, p.1 j ≠ 0) :
    {s : P n | Function.Injective s.2 ∧ (∀ j, s.1 j ≠ 0)} ∈ 𝓝 p :=
  (admissible_isOpen n).mem_nhds ⟨ha, hq⟩

theorem exists_rat_mem_nhds {n : ℕ} {p : P n} {U : Set (P n)} (hU : U ∈ 𝓝 p) :
    ∃ (q : Fin n → ℚ) (a : Fin n → Fin 3 → ℚ), (castCharges q, castSites a) ∈ U := by
  obtain ⟨⟨q, a⟩, h⟩ := (castParameters_dense n).mem_nhds hU
  exact ⟨q, a, h⟩

theorem exists_admissible_rat_mem_nhds {n : ℕ} {p : P n} {U : Set (P n)}
    (hU : U ∈ 𝓝 p) (ha : Function.Injective p.2) (hq : ∀ j, p.1 j ≠ 0) :
    ∃ (q : Fin n → ℚ) (a : Fin n → Fin 3 → ℚ),
      (castCharges q, castSites a) ∈ U ∧ Function.Injective (castSites a) ∧
        (∀ j, castCharges q j ≠ 0) := by
  exact exists_rat_mem_nhds (Filter.inter_mem hU (admissible_mem_nhds ha hq))

theorem chargeSigns_mem_nhds {n : ℕ} {p : P n} (hq : ∀ j, p.1 j ≠ 0) :
    {s : P n | ∀ j, 0 < s.1 j ↔ 0 < p.1 j} ∈ 𝓝 p := by
  apply eventually_all.mpr
  intro j
  have hj : Continuous (fun s : P n => s.1 j) :=
    (continuous_apply j).comp continuous_fst
  rcases lt_or_gt_of_ne (hq j) with hn | hp
  · filter_upwards [hj.continuousAt.eventually_lt continuousAt_const hn] with s hs
    exact iff_of_false (not_lt_of_ge hs.le) (not_lt_of_ge hn.le)
  · filter_upwards [continuousAt_const.eventually_lt hj.continuousAt hp] with s hs
    exact iff_of_true hs hp

theorem exists_admissible_sign_preserving_rat_mem_nhds {n : ℕ} {p : P n} {U : Set (P n)}
    (hU : U ∈ 𝓝 p) (ha : Function.Injective p.2) (hq : ∀ j, p.1 j ≠ 0) :
    ∃ (q : Fin n → ℚ) (a : Fin n → Fin 3 → ℚ),
      (castCharges q, castSites a) ∈ U ∧ Function.Injective (castSites a) ∧
        (∀ j, castCharges q j ≠ 0) ∧ (∀ j, 0 < castCharges q j ↔ 0 < p.1 j) := by
  obtain ⟨q, a, ⟨hu, hs⟩, hinj, hne⟩ :=
    exists_admissible_rat_mem_nhds (Filter.inter_mem hU (chargeSigns_mem_nhds hq)) ha hq
  exact ⟨q, a, hu, hinj, hne, hs⟩

end OMA.MaxwellRational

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


end OMA.MaxwellTransfer

/- Scaling arguments for rational Maxwell configurations. -/
namespace OMA.MaxwellRational
open OMA.MaxwellTransfer Arxiv.«2607.27197»
open scoped BigOperators RealInnerProductSpace

lemma coulomb_positive_smul (r : ℝ) (hr : 0 < r) (x : E) :
    coulomb (r • x) = (r ^ 2)⁻¹ • coulomb x := by
  simp only [coulomb, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, mul_inv_rev, smul_smul]
  congr 1
  field_simp

lemma force_dilate {n : ℕ} (r : ℝ) (hr : 0 < r) (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    force q (fun j => r • a j) (r • x) = (r ^ 2)⁻¹ • force q a x := by
  simp only [force, ← smul_sub, coulomb_positive_smul r hr, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ring

lemma equilibrium_dilate {n : ℕ} (r : ℝ) (hr : 0 < r) (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    r • x ∈ equilibria q (fun j => r • a j) ↔ x ∈ equilibria q a := by
  rw [mem_eq, mem_eq, force_dilate r hr]
  have hs : Function.Injective (fun y : E => r • y) := smul_right_injective E (ne_of_gt hr)
  simp [hs.eq_iff, pow_ne_zero 2 (ne_of_gt hr)]

lemma hessian_dilate_iff {n : ℕ} (r : ℝ) (hr : 0 < r) (q : Fin n → ℝ)
    (a : Fin n → E) (x : E) (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential q (fun j => r • a j)) (r • x) ↔
    HasNondegenerateHessianAt (potential q a) x := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hr2 : (r ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hr0)
  have hs : Function.Injective (fun y : E => r • y) := smul_right_injective E hr0
  have hx' : ∀ j, r • x ≠ r • a j := fun j h => hx j (hs h)
  have hd1 := (((force_smooth q (fun j => r • a j) hx').differentiableAt one_ne_zero).hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul r)
  have hd2 := (((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt).const_smul ((r ^ 2)⁻¹)
  have hfun : (fun y : E => force q (fun j => r • a j) (r • y)) = fun y => (r ^ 2)⁻¹ • force q a y := funext (force_dilate r hr q a)
  change HasFDerivAt (fun y : E => force q (fun j => r • a j) (r • y)) _ x at hd1
  rw [hfun] at hd1
  have he := hd1.unique hd2
  have hder (v : E) : fderiv ℝ (force q (fun j => r • a j)) (r • x) (r • v) =
      (r ^ 2)⁻¹ • fderiv ℝ (force q a) x v := by
    have hv := congrArg (fun L : E →L[ℝ] E => L v) he
    simpa using hv
  rw [hessian_iff_inj q (fun j => r • a j) hx', hessian_iff_inj q a hx]
  constructor
  · intro h v w hvw
    apply hs
    apply h
    rw [hder v, hder w, hvw]
  · intro h v w hvw
    have hv : r • (r⁻¹ • v) = v := by simp [smul_smul, hr0]
    have hw : r • (r⁻¹ • w) = w := by simp [smul_smul, hr0]
    have h' : fderiv ℝ (force q a) x (r⁻¹ • v) = fderiv ℝ (force q a) x (r⁻¹ • w) := by
      apply (smul_right_injective E hr2)
      change (r ^ 2)⁻¹ • fderiv ℝ (force q a) x (r⁻¹ • v) = (r ^ 2)⁻¹ • fderiv ℝ (force q a) x (r⁻¹ • w)
      rw [← hder, ← hder, hv, hw, hvw]
    have heq := h h'
    have := congrArg (fun y : E => r • y) heq
    simpa [hv, hw] using this

/-- A finite family of rational numbers has one positive integer denominator. -/
lemma rational_common_multiple {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ z : ℤ, (D : ℚ) * q i = z := by
  classical
  let D := ∏ i, (q i).den
  have hD : 0 < D := Finset.prod_pos (fun i _ => (q i).den_pos)
  refine ⟨D, hD, ?_⟩
  intro i
  have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨(k : ℤ) * (q i).num, ?_⟩
  change (D : ℚ) * q i = _
  rw [hk]
  push_cast
  calc
    ((q i).den : ℚ) * k * q i = k * (q i * (q i).den) := by ring
    _ = k * (q i).num := by rw [Rat.mul_den_eq_num]

/-- Positive spatial and charge scaling injects the old nondegenerate equilibria into the new ones. -/
lemma nondegenerate_count_scaled {n : ℕ} (r c : ℝ) (hr : 0 < r) (hc : c ≠ 0)
    (q : Fin n → ℝ) (a : Fin n → E) :
    (nondegenerateEquilibria q a).encard ≤
      (nondegenerateEquilibria (fun j => c * q j) (fun j => r • a j)).encard := by
  have hs : Function.Injective (fun x : E => r • x) := smul_right_injective E (ne_of_gt hr)
  refine Set.encard_le_encard_of_injOn ?_ hs.injOn
  intro x hx
  rw [OMA.MaxwellTransfer.nondegenerateEquilibria_scale c hc]
  change (r • x ∈ equilibria q (fun j => r • a j)) ∧ _
  have heq := hx.1
  refine ⟨(equilibrium_dilate r hr q a x).mpr heq, ?_⟩
  exact (hessian_dilate_iff r hr q a x ((mem_eq q a x).mp heq).1).mpr hx.2

/-- Rational data admit integer representatives with at least as many nondegenerate equilibria. -/
lemma rational_to_integer {n : ℕ} (q : Fin n → ℚ) (a : Fin n → Fin 3 → ℚ)
    (ha : Function.Injective (castSites a)) (hq : ∀ j, castCharges q j ≠ 0) :
    ∃ (Q : Fin n → ℤ) (A : Fin n → Fin 3 → ℤ),
      Function.Injective A ∧ (∀ j, Q j ≠ 0) ∧ (∀ j, 0 < Q j ↔ 0 < q j) ∧
      (nondegenerateEquilibria (castCharges q) (castSites a)).encard ≤
        (nondegenerateEquilibria (fun j => (Q j : ℝ))
          (fun j => WithLp.toLp 2 (fun k => (A j k : ℝ)))).encard := by
  classical
  obtain ⟨Dq, hDq, hQ⟩ := rational_common_multiple q
  choose Q hQ using hQ
  obtain ⟨Da, hDa, hA⟩ := rational_common_multiple (fun jk : Fin n × Fin 3 => a jk.1 jk.2)
  choose A hA using hA
  let A' : Fin n → Fin 3 → ℤ := fun j k => A (j, k)
  have hq' : (fun j => (Q j : ℝ)) = fun j => (Dq : ℝ) * castCharges q j := by
    funext j
    have h := congrArg (fun v : ℚ => (v : ℝ)) (hQ j).symm
    simpa [castCharges] using h
  have ha' : (fun j => WithLp.toLp 2 (fun k => (A' j k : ℝ))) = fun j => (Da : ℝ) • castSites a j := by
    funext j
    ext k
    change (A' j k : ℝ) = (Da : ℝ) * (a j k : ℝ)
    have h := congrArg (fun v : ℚ => (v : ℝ)) (hA (j, k)).symm
    simpa [A'] using h
  have hq0 : (Dq : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hDq)
  have ha0 : (0 : ℝ) < Da := by exact_mod_cast hDa
  have hAinj : Function.Injective A' := by
    intro i j hij
    apply ha
    apply (smul_right_injective E (ne_of_gt ha0))
    change (Da : ℝ) • castSites a i = (Da : ℝ) • castSites a j
    rw [← congrFun ha' i, ← congrFun ha' j]
    exact congrArg (fun z : Fin 3 → ℤ => WithLp.toLp 2 (fun k => (z k : ℝ))) hij
  have hQnz (j : Fin n) : Q j ≠ 0 := by
    intro h
    have hs := congrFun hq' j
    have hz : (Dq : ℝ) * castCharges q j = 0 := by rw [← hs]; exact_mod_cast h
    exact (mul_ne_zero hq0 (hq j)) hz
  have hsign (j : Fin n) : 0 < Q j ↔ 0 < q j := by
    have hp : (0 : ℚ) < Dq := by exact_mod_cast hDq
    have he : (0 : ℚ) < (Q j : ℚ) ↔ 0 < q j := by rw [← hQ j, mul_pos_iff_of_pos_left hp]
    exact_mod_cast he
  refine ⟨Q, A', hAinj, hQnz, hsign, ?_⟩
  rw [hq', ha']
  exact nondegenerate_count_scaled _ _ ha0 hq0 (castCharges q) (castSites a)

end OMA.MaxwellRational


namespace OMA.MaxwellRational
open Arxiv.«2607.27197»

/-- Integer witnesses can retain the sign assigned to every labelled site. -/
theorem integer_sample_same_sign {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    (S : Set E) (hS : S.Finite) (hs : S ⊆ nondegenerateEquilibria q a) :
    ∃ (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
      Function.Injective b ∧ (∀ j, p j ≠ 0) ∧ (∀ j, 0 < p j ↔ 0 < q j) ∧
      S.encard ≤ (nondegenerateEquilibria (fun j => (p j : ℝ))
         (fun j => WithLp.toLp 2 (fun k => (b j k : ℝ)))).encard := by
  obtain ⟨U, _, _, hU, hcount⟩ :=
    MaxwellRationalPersistence.sampleOpenNeighborhood (q,a) S hS hs
  obtain ⟨s, v, hmem, hv, hs0, hsign⟩ :=
    exists_admissible_sign_preserving_rat_mem_nhds hU ha hq
  obtain ⟨p, b, hb, hp, hps, hscaled⟩ := rational_to_integer s v hv hs0
  refine ⟨p, b, hb, hp, ?_, (hcount _ hmem).trans hscaled⟩
  intro j
  have hc : (0 < s j) ↔ 0 < castCharges s j := by
    simp [castCharges]
  exact (hps j).trans (hc.trans (hsign j))

end OMA.MaxwellRational

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3.H1 := by
  intro n _ q a ha hq S hS hs
  obtain ⟨p, b, hb, hp, _, h⟩ := OMA.MaxwellRational.integer_sample_same_sign q a ha hq S hS hs
  exact ⟨p, b, hb, hp, h⟩
