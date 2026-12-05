import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R2
import Mathlib

/-!
# Cubic mean equilibrium count over independent charge signs

For fixed charge magnitudes and sites, lift the field for each sign choice
to signed distance coordinates. Off the sites, the coordinate signs recover
the charge signs. All sheets satisfy the same cleared polynomial equations.

The implicit function theorem continues any finite selection of Morse roots
when the cleared field is perturbed by small pure powers of the three spatial
coordinates. Give each distance variable weight two and each spatial variable
weight one. The distance equations then replace the squares of the distance
variables by polynomials of lower weight. The perturbed field equations
likewise replace the spatial powers of degree 6n by lower-weight polynomials.
On their common zeros the evaluations of at most 2^n (6n)^3 monomials span
the whole space of functions on any finite sample, by polynomial interpolation.
This bounds the sum of the nondegenerate equilibrium counts across all signs.

The field and Hessian calculations adapt the project's Morse counterexample
proof (PR #1756). The signed radius lift is related to the unsigned polynomial
system of Edelsbrunner, Fillmore and Oliveira (arXiv:2501.05315, Section 2).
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



end MaxwellPersistence


/- Signed distances encode the force equations on disjoint sheets. -/

namespace OMA.MaxwellTransfer

noncomputable def signedDistance {n : ℕ} (a : Fin n → E) (σ : Fin n → Bool)
    (x : E) (j : Fin n) : ℝ :=
  if σ j then ‖x - a j‖ else -‖x - a j‖

noncomputable def signedCharge {n : ℕ} (m : Fin n → ℝ) (σ : Fin n → Bool) (j : Fin n) : ℝ :=
  if σ j then m j else -m j

lemma signedDistance_ne_zero {n : ℕ} (a : Fin n → E) (σ : Fin n → Bool) {x : E}
    (hx : ∀ j, x ≠ a j) (j : Fin n) : signedDistance a σ x j ≠ 0 := by
  have h := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx j))
  simp only [signedDistance]
  split <;> simp [h]

lemma signedDistance_sq {n : ℕ} (a : Fin n → E) (σ : Fin n → Bool)
    (x : E) (j : Fin n) : signedDistance a σ x j ^ 2 = ‖x - a j‖ ^ 2 := by
  simp only [signedDistance]
  split <;> simp

lemma signedDistance_pos_iff {n : ℕ} (a : Fin n → E) (σ : Fin n → Bool) {x : E}
    (hx : ∀ j, x ≠ a j) (j : Fin n) : 0 < signedDistance a σ x j ↔ σ j = true := by
  have h := norm_pos_iff.mpr (sub_ne_zero.mpr (hx j))
  cases hs : σ j <;> simp [signedDistance, hs, h, h.not_gt]

lemma signedDistance_injOn {n : ℕ} (a : Fin n → E) :
    Set.InjOn (fun p : (Fin n → Bool) × E => (signedDistance a p.1 p.2, p.2))
      {p | ∀ j, p.2 ≠ a j} := by
  rintro ⟨σ, x⟩ hx ⟨τ, y⟩ hy h
  have he : x = y := congrArg Prod.snd h
  subst y
  refine Prod.ext ?_ rfl
  funext j
  have hj : signedDistance a σ x j = signedDistance a τ x j :=
    congrFun (congrArg Prod.fst h) j
  have ht := (signedDistance_pos_iff a σ hx j).symm.trans
    ((congrArg (0 < ·) hj).to_iff.trans (signedDistance_pos_iff a τ hy j))
  cases hσ : σ j <;> cases hτ : τ j <;> simp_all

private lemma signedDistance_smul {n : ℕ} (a : Fin n → E) (m : Fin n → ℝ)
    (σ : Fin n → Bool) (x : E) (j : Fin n) :
    (m j / signedDistance a σ x j ^ 3) • (x - a j) =
      signedCharge m σ j • coulomb (x - a j) := by
  have hneg (u : ℝ) : (-u) ^ 3 = -(u ^ 3) := by ring
  cases hs : σ j <;>
    simp [signedDistance, signedCharge, hs, coulomb, hneg, smul_smul, div_eq_mul_inv]

/-- Clearing the signed denominators expresses the numerator as the force
rescaled by their common product. -/
lemma cleared_signed_force {n : ℕ} (a : Fin n → E) (m : Fin n → ℝ)
    (σ : Fin n → Bool) (x : E) (hx : ∀ j, x ≠ a j) :
    (∑ j, (m j * ∏ i ∈ Finset.univ.erase j, signedDistance a σ x i ^ 3) • (x - a j)) =
      (∏ i, signedDistance a σ x i ^ 3) • force (signedCharge m σ) a x := by
  classical
  rw [force, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← signedDistance_smul, smul_smul]
  let r := signedDistance a σ x
  change (m j * ∏ i ∈ Finset.univ.erase j, r i ^ 3) • (x - a j) =
    ((∏ i, r i ^ 3) * (m j / r j ^ 3)) • (x - a j)
  have hprod : (∏ i ∈ Finset.univ.erase j, r i ^ 3) * r j ^ 3 = ∏ i, r i ^ 3 :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ j)
  have hr : r j ≠ 0 := signedDistance_ne_zero a σ hx j
  rw [← hprod]
  congr 1
  rw [mul_assoc, mul_comm (r j ^ 3), div_mul_cancel₀ _ (pow_ne_zero 3 hr), mul_comm]


end OMA.MaxwellTransfer


/- Simultaneous perturbation of finitely many Morse roots on labelled real sheets. -/
open Filter
open scoped Topology
namespace OMA.MaxwellTransfer
open Arxiv.«2607.27197»

def powerVector (d : ℕ) (x : E) : E := WithLp.toLp 2 (fun j => (x j)^d)

lemma powerVector_smooth (d : ℕ) : ContDiff ℝ 1 (powerVector d) :=
  (contDiff_piLp 2).2 (fun _ => (contDiff_piLp_apply 2).pow d)

lemma perturbSheet {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (D : E → ℝ) (d : ℕ)
    {x : E} (hx : x ∈ nondegenerateEquilibria q a)
    (hs : ContDiffAt ℝ 1 D x) (hD : D x ≠ 0) :
    ∃ g : ℝ → E, Tendsto g (𝓝 0) (𝓝 x) ∧
      ∀ᶠ t in 𝓝 0, (∀ j, g t ≠ a j) ∧
        D (g t) • force q a (g t) = t • powerVector d (g t) := by
  obtain ⟨ha, hz⟩ := (mem_eq q a x).mp hx.1
  let F : ℝ × E → E := fun p => force q a p.2 - p.1 • ((D p.2)⁻¹ • powerVector d p.2)
  have hF0 : (fun y => F (0,y)) = force q a := by funext y; simp [F]
  have hdiff : ContDiffAt ℝ 1 F (0,x) :=
    ((force_smooth q a ha).comp (0,x) contDiffAt_snd).sub
      (contDiffAt_fst.smul (((hs.inv hD).smul (powerVector_smooth d).contDiffAt).comp (0,x)
        contDiffAt_snd))
  have hinj := (hessian_iff_inj q a ha).mp hx.2
  let L := fderiv ℝ (force q a) x
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp hinj
  have hi : (fderiv ℝ (fun y => F (0,y)) x).IsInvertible := by
    rw [hF0]
    exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsur), rfl⟩
  obtain ⟨g, hg, he⟩ := MaxwellPersistence.fieldBranch hdiff (congrFun hF0 x |>.trans hz) hi
  refine ⟨g, hg, ?_⟩
  have hav : ∀ᶠ y in 𝓝 x, ∀ j, y ≠ a j :=
    eventually_all.mpr fun j => isOpen_compl_singleton.mem_nhds (ha j)
  have hn : ∀ᶠ y in 𝓝 x, D y ≠ 0 := hs.continuousAt.eventually_ne hD
  filter_upwards [he, hg hav, hg hn] with t ht haway hden
  refine ⟨haway, ?_⟩
  have heq : force q a (g t) = t • ((D (g t))⁻¹ • powerVector d (g t)) := sub_eq_zero.mp ht.1
  rw [heq, smul_comm (D (g t)) t]
  congr 1
  rw [smul_smul, mul_inv_cancel₀ hden, one_smul]

/-- Separate limits of finitely many labelled branches stay separate for one common parameter. -/
lemma finiteBranches {α Y : Type*} [Finite α] [TopologicalSpace Y] [T2Space Y]
    (g : α → ℝ → Y) (v : α → Y) (hv : Function.Injective v)
    (hg : ∀ i, Tendsto (g i) (𝓝 0) (𝓝 (v i))) :
    ∀ᶠ t in 𝓝 0, Function.Injective (fun i => g i t) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases h : i = j
  · exact Eventually.of_forall fun _ _ => h
  · have hn : (v i,v j) ∈ (Set.diagonal Y)ᶜ := fun e => h (hv e)
    filter_upwards [(hg i).prodMk_nhds (hg j) (isClosed_diagonal.isOpen_compl.mem_nhds hn)]
      with t ht
    exact fun e => (ht e).elim

end OMA.MaxwellTransfer


/- A single perturbation retains a finite sample across every selected sign sheet. -/
open Filter
open scoped Topology
namespace OMA.MaxwellTransfer
open Arxiv.«2607.27197»

lemma signedDenom_smooth {n : ℕ} (a : Fin n → E) (s : Fin n → Bool) {x : E}
    (hx : ∀ j, x ≠ a j) : ContDiffAt ℝ 1 (fun y => ∏ j, signedDistance a s y j ^ 3) x := by
  apply contDiffAt_prod
  intro j _
  have hdiff : ContDiffAt ℝ 1 (fun y : E => ‖y - a j‖) x :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr (hx j))
  cases hs : s j
  · simpa only [signedDistance, hs, Bool.false_eq_true, ↓reduceIte] using hdiff.neg.pow 3
  · simpa only [signedDistance, hs, ↓reduceIte] using hdiff.pow 3

def perturbedLifts {n : ℕ} (m : Fin n → ℝ) (a : Fin n → E) (d : ℕ) (t : ℝ) :
    Set ((Fin n → ℝ) × E) :=
  {p | (∀ j, p.1 j ^ 2 = ‖p.2 - a j‖ ^ 2) ∧
    (∑ j, (m j * ∏ i ∈ Finset.univ.erase j, p.1 i ^ 3) • (p.2 - a j)) =
      t • powerVector d p.2}

lemma sampleToLift {n : ℕ} (m : Fin n → ℝ) (a : Fin n → E) (d : ℕ)
    (S : Set ((Fin n → Bool) × E)) (hS : S.Finite)
    (hs : ∀ p ∈ S, p.2 ∈ nondegenerateEquilibria (signedCharge m p.1) a) :
    ∃ t : ℝ, 0 < t ∧ Nonempty (S ↪ perturbedLifts m a d t) := by
  classical
  let := hS.fintype
  let D (s : Fin n → Bool) (y : E) := ∏ j, signedDistance a s y j ^ 3
  have hbr (i : S) :=
    let q := signedCharge m i.val.1
    let h := hs i.val i.property
    let ha := ((mem_eq q a _).mp h.1).1
    perturbSheet q a (D i.val.1) d h (signedDenom_smooth a i.val.1 ha)
      (Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (signedDistance_ne_zero a _ ha j)))
  choose g hg he using hbr
  let tag (i : S) (t : ℝ) := (i.val.1, g i t)
  have htend (i : S) : Tendsto (tag i) (𝓝 0) (𝓝 i.val) :=
    tendsto_const_nhds.prodMk_nhds (hg i)
  have hall := (finiteBranches tag Subtype.val Subtype.val_injective htend).and (eventually_all.mpr he)
  obtain ⟨r, hr, hrall⟩ := Metric.eventually_nhds_iff.mp hall
  let t := r/2
  have ht : 0 < t := half_pos hr
  have hball : dist t 0 < r := by simpa [t, Real.dist_eq, abs_of_pos hr] using half_lt_self hr
  obtain ⟨hinj, hmem⟩ := hrall hball
  let lift (i : S) := (signedDistance a i.val.1 (g i t), g i t)
  have hl (i : S) : lift i ∈ perturbedLifts m a d t := by
    refine ⟨signedDistance_sq a i.val.1 _ , ?_⟩
    exact (cleared_signed_force a m i.val.1 (g i t) (hmem i).1).trans (hmem i).2
  refine ⟨t, ht, ⟨⟨fun i => ⟨lift i, hl i⟩, ?_⟩⟩⟩
  intro i j hij
  apply hinj
  exact @signedDistance_injOn n a (tag i t) (hmem i).1 (tag j t) (hmem j).1
    (congrArg Subtype.val hij)

end OMA.MaxwellTransfer


/- Polynomial equations for signed distances and the perturbed coordinate force. -/

namespace OMA.MaxwellTransfer

open MvPolynomial
open scoped Pointwise

abbrev ChartVars (n : ℕ) := Fin n ⊕ Fin 3

def chartWeight {n : ℕ} : ChartVars n → ℕ :=
  Sum.elim (fun _ => 2) (fun _ => 1)

def chartPower (n : ℕ) : ChartVars n → ℕ :=
  Sum.elim (fun _ => 2) (fun _ => 6 * n)

noncomputable def chartRHS {n : ℕ} (a : Fin n → Fin 3 → ℝ) (m : Fin n → ℝ) (t : ℝ) :
    ChartVars n → MvPolynomial (ChartVars n) ℝ
  | .inl j => ∑ k : Fin 3, (X (.inr k) - C (a j k)) ^ 2
  | .inr k => C (t⁻¹) * ∑ j, C (m j) * (X (.inr k) - C (a j k)) *
      ∏ i ∈ Finset.univ.erase j, X (.inl i) ^ 3

private def EWeightLE {ι : Type*} (w : ι → ℕ) (p : MvPolynomial ι ℝ) (N : ℕ) : Prop :=
  ∀ d ∈ p.support, Finsupp.weight w d ≤ N

private lemma weightLE_C {ι : Type*} (w : ι → ℕ) (c : ℝ) :
    EWeightLE w (C c) 0 := by
  classical
  intro d hd
  have he : d = 0 := Finset.mem_singleton.mp (support_monomial_subset hd)
  simp [he]

private lemma weightLE_X {ι : Type*} (w : ι → ℕ) (i : ι) :
    EWeightLE w (X i) (w i) := by
  intro d hd
  rw [support_X, Finset.mem_singleton] at hd
  simp [hd, Finsupp.weight_single]

private lemma weightLE_sub {ι : Type*} (w : ι → ℕ) {p q : MvPolynomial ι ℝ} {N : ℕ}
    (hp : EWeightLE w p N) (hq : EWeightLE w q N) : EWeightLE w (p - q) N := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (support_sub ι p q hd) with h | h
  · exact hp _ h
  · exact hq _ h

private lemma weightLE_mul {ι : Type*} (w : ι → ℕ) {p q : MvPolynomial ι ℝ} {M N : ℕ}
    (hp : EWeightLE w p M) (hq : EWeightLE w q N) : EWeightLE w (p * q) (M + N) := by
  classical
  intro d hd
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul p q hd)
  rw [map_add]
  exact Nat.add_le_add (hp _ hu) (hq _ hv)

private lemma weightLE_pow {ι : Type*} (w : ι → ℕ) {p : MvPolynomial ι ℝ} {N : ℕ}
    (hp : EWeightLE w p N) (k : ℕ) : EWeightLE w (p ^ k) (k * N) := by
  induction k with
  | zero => simpa using weightLE_C w 1
  | succ k ih => simpa [pow_succ, Nat.succ_mul] using weightLE_mul w ih hp

private lemma weightLE_sum {ι α : Type*} (w : ι → ℕ) {s : Finset α}
    {f : α → MvPolynomial ι ℝ} {N : ℕ} (hf : ∀ j ∈ s, EWeightLE w (f j) N) :
    EWeightLE w (∑ j ∈ s, f j) N := by
  classical
  intro d hd
  obtain ⟨j, hj, hdj⟩ := Finset.mem_biUnion.mp (support_sum hd)
  exact hf j hj d hdj

private lemma weightLE_prod {ι α : Type*} (w : ι → ℕ) {s : Finset α}
    {f : α → MvPolynomial ι ℝ} {N : ℕ} (hf : ∀ j ∈ s, EWeightLE w (f j) N) :
    EWeightLE w (∏ j ∈ s, f j) (s.card * N) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightLE_C w 1
  | @insert j s hj ih =>
    have h1 := hf j (Finset.mem_insert_self j s)
    have hs := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    simpa [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.succ_mul, Nat.add_comm] using
      weightLE_mul w h1 hs

private lemma chartOffset_weight {n : ℕ} (a : Fin n → Fin 3 → ℝ) (j : Fin n) (k : Fin 3) :
    EWeightLE (chartWeight (n := n)) (X (.inr k) - C (a j k)) 1 := by
  apply weightLE_sub
  · exact weightLE_X chartWeight (.inr k)
  · intro d hd
    exact (weightLE_C chartWeight (a j k) d hd).trans (by decide)

lemma chartRHS_weight_lt {n : ℕ} (hn : 0 < n) (a : Fin n → Fin 3 → ℝ)
    (m : Fin n → ℝ) (t : ℝ) (j : ChartVars n) {d : ChartVars n →₀ ℕ}
    (hd : d ∈ (chartRHS a m t j).support) :
    Finsupp.weight chartWeight d < chartWeight j * chartPower n j := by
  classical
  cases j with
  | inl j =>
    have hb : EWeightLE chartWeight (chartRHS a m t (.inl j)) 2 := by
      apply weightLE_sum
      intro k _
      simpa using weightLE_pow chartWeight (chartOffset_weight a j k) 2
    exact (hb d hd).trans_lt (by change 2 < 4; decide)
  | inr k =>
    have hp (j : Fin n) :
        EWeightLE chartWeight
          (∏ i ∈ Finset.univ.erase j, X (Sum.inl i : ChartVars n) ^ 3) ((n - 1) * 6) := by
      have hh :
          EWeightLE chartWeight
            (∏ i ∈ Finset.univ.erase j, X (Sum.inl i : ChartVars n) ^ 3)
            ((Finset.univ.erase j).card * 6) := by
        apply weightLE_prod
        intro i _
        exact weightLE_pow chartWeight (weightLE_X chartWeight (.inl i)) 3
      simpa using hh
    have hs :
        EWeightLE chartWeight
          (∑ j, C (m j) * (X (.inr k) - C (a j k)) *
            ∏ i ∈ Finset.univ.erase j, X (.inl i) ^ 3) (1 + (n - 1) * 6) := by
      apply weightLE_sum
      intro j _
      exact weightLE_mul chartWeight
        (weightLE_mul chartWeight (weightLE_C chartWeight (m j)) (chartOffset_weight a j k))
        (hp j)
    have hb : EWeightLE chartWeight (chartRHS a m t (.inr k)) (1 + (n - 1) * 6) :=
      by simpa only [chartRHS, Nat.zero_add] using
        weightLE_mul chartWeight (weightLE_C chartWeight (t⁻¹)) hs
    refine (hb d hd).trans_lt ?_
    change 1 + (n - 1) * 6 < 1 * (6 * n)
    omega

lemma eval_chartRHS_inl {n : ℕ} (a : Fin n → Fin 3 → ℝ) (m : Fin n → ℝ)
    (t : ℝ) (r : Fin n → ℝ) (x : Fin 3 → ℝ) (j : Fin n) :
    eval (Sum.elim r x) (chartRHS a m t (.inl j)) = ∑ k, (x k - a j k) ^ 2 := by
  simp [chartRHS, eval_pow, eval_sub]

lemma eval_chartRHS_inr {n : ℕ} (a : Fin n → Fin 3 → ℝ) (m : Fin n → ℝ)
    (t : ℝ) (r : Fin n → ℝ) (x : Fin 3 → ℝ) (k : Fin 3) :
    eval (Sum.elim r x) (chartRHS a m t (.inr k)) =
      t⁻¹ * ∑ j, m j * (x k - a j k) * ∏ i ∈ Finset.univ.erase j, r i ^ 3 := by
  simp [chartRHS, eval_pow, eval_mul, eval_sub]

lemma chart_root_of_equations {n : ℕ} (a : Fin n → Fin 3 → ℝ) (m : Fin n → ℝ)
    (t : ℝ) (ht : t ≠ 0) (r : Fin n → ℝ) (x : Fin 3 → ℝ)
    (hDistance : ∀ j, r j ^ 2 = ∑ k, (x k - a j k) ^ 2)
    (hForce : ∀ k, (∑ j, m j * (x k - a j k) *
      ∏ i ∈ Finset.univ.erase j, r i ^ 3) = t * (x k) ^ (6 * n))
    (i : ChartVars n) :
    (Sum.elim r x i) ^ chartPower n i = eval (Sum.elim r x) (chartRHS a m t i) := by
  cases i with
  | inl j =>
    rw [eval_chartRHS_inl]
    exact hDistance j
  | inr k =>
    rw [eval_chartRHS_inr, hForce, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
    rfl

end OMA.MaxwellTransfer


/- Aggregating finite bounds across a family indexed by sign choices. -/

open scoped BigOperators

namespace MaxwellSignAggregate

theorem sum_encard_le_of_finite_samples {σ E : Type*} [Fintype σ]
    (f : σ → Set E) (B : ℕ)
    (h : ∀ S : Set (σ × E), S.Finite → S ⊆ {p | p.2 ∈ f p.1} → S.encard ≤ (B : ℕ∞)) :
    (∑ s, (f s).encard) ≤ (B : ℕ∞) := by
  classical
  let U : Set (σ × E) := {p | p.2 ∈ f p.1}
  have hU : U.encard ≤ (B : ℕ∞) := by
    by_contra! hlarge
    have hB : ((B + 1 : ℕ) : ℕ∞) ≤ U.encard := by
      exact_mod_cast ENat.natCast_add_one_le_iff.mpr hlarge
    obtain ⟨S, hSU, hScard⟩ := Set.exists_subset_encard_eq hB
    have hSfin : S.Finite := Set.finite_of_encard_le_coe hScard.le
    have hSB := h S hSfin hSU
    rw [hScard] at hSB
    exact (Nat.not_succ_le_self B) (by exact_mod_cast hSB)
  have hUfin := Set.finite_of_encard_le_coe hU
  have hF (s : σ) : (f s).Finite := by
    let e : f s ↪ U :=
      ⟨fun x => ⟨(s, x.val), x.property⟩, fun _ _ hxy =>
        Subtype.ext (congrArg (fun p : U => p.val.2) hxy)⟩
    exact Set.finite_of_encard_le_coe (e.encard_le.trans hU)
  let _ : Fintype U := hUfin.fintype
  let _ : ∀ s, Fintype (f s) := fun s => (hF s).fintype
  have hcard : U.encard = ∑ s, (f s).encard := by
    let e : U ≃ Σ s, f s := Equiv.subtypeProdEquivSigmaSubtype (fun s x => x ∈ f s)
    simp only [Set.encard, ENat.card_eq_coe_fintype_card, Fintype.card_congr e, Fintype.card_sigma,
      Nat.cast_sum]
  exact hcard ▸ hU

end MaxwellSignAggregate


/- Interpolation on an arbitrary finite set of distinct vectors over a field. -/
namespace MaxwellInterpolation

open MvPolynomial

lemma eval_surjective {K ι : Type*} [Field K] (s : Finset (ι → K)) :
    Function.Surjective (fun p : MvPolynomial ι K => fun x : s => eval x.val p) := by
  classical
  have factor (v u : s) (h : v ≠ u) : ∃ p : MvPolynomial ι K,
      eval v.val p = 1 ∧ eval u.val p = 0 := by
    have hh : ∃ i, v.val i ≠ u.val i := by
      by_contra! hh
      exact h (Subtype.ext (funext hh))
    obtain ⟨i, hi⟩ := hh
    refine ⟨C ((v.val i - u.val i)⁻¹) * (X i - C (u.val i)), ?_, ?_⟩
    · simp [sub_ne_zero.mpr hi]
    · simp
  have delta (v : s) : ∃ p : MvPolynomial ι K, ∀ u : s, eval u.val p = if u = v then 1 else 0 := by
    let f (u : s) := if h : v = u then (1 : MvPolynomial ι K) else (factor v u h).choose
    refine ⟨∏ u : s, f u, ?_⟩
    intro u
    rw [map_prod]
    by_cases hu : u = v
    · subst u
      rw [if_pos rfl]
      apply Finset.prod_eq_one
      intro w _
      by_cases hw : v = w
      · simp [f, hw]
      · simpa only [f, dif_neg hw] using (factor v w hw).choose_spec.1
    · rw [if_neg hu]
      apply Finset.prod_eq_zero (Finset.mem_univ u)
      simpa only [f, dif_neg (Ne.symm hu)] using (factor v u (Ne.symm hu)).choose_spec.2
  choose p hp using delta
  intro y
  refine ⟨∑ v : s, C (y v) * p v, ?_⟩
  funext u
  simp [hp]

lemma eq_top_of_contains_monomials {K ι : Type*} [Field K] (s : Finset (ι → K))
    (V : Submodule K (s → K))
    (hm : ∀ e : ι →₀ ℕ, (fun x : s => eval x.val (monomial e (1 : K))) ∈ V) :
    V = ⊤ := by
  classical
  apply top_unique
  intro y _
  obtain ⟨p, rfl⟩ := eval_surjective s y
  have expand : (fun x : s => eval x.val p) =
      ∑ e ∈ p.support, p.coeff e • (fun x : s => eval x.val (monomial e (1 : K))) := by
    funext x
    conv_lhs => rw [p.as_sum]
    simp only [map_sum, eval_monomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  change (fun x : s => eval x.val p) ∈ V
  rw [expand]
  exact V.sum_mem (fun e _ => V.smul_mem _ (hm e))

end MaxwellInterpolation


/- Linear-algebraic counting principle for finite sets of common polynomial zeros. -/

noncomputable section

open scoped BigOperators

/-- A finite-dimensional function space spanned by `m` functions has at most `m` points. -/
lemma cardinal_le_of_spanning_functions {K A B : Type*} [Field K]
    [Fintype A] [Fintype B] (f : B → A → K)
    (hspan : Submodule.span K (Set.range f) = ⊤) :
    Fintype.card A ≤ Fintype.card B := by
  have h := finrank_range_le_card (R := K) f
  change Module.finrank K (Submodule.span K (Set.range f)) ≤ _ at h
  rw [hspan, finrank_top, Module.finrank_pi] at h
  simpa using h

/-- A rewriting rule that strictly decreases a natural-number measure puts every
    generator into the span of the irreducible generators. -/
lemma span_of_decreasing_rewrites {K I V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (w : I → ℕ) (f : I → V) (base : Set I)
    (step : ∀ i, i ∉ base → ∃ s : Finset I,
      (∀ j ∈ s, w j < w i) ∧ f i ∈ Submodule.span K (f '' (s : Set I))) :
    ∀ i, f i ∈ Submodule.span K (f '' base) := by
  intro i
  induction h : w i using Nat.strong_induction_on generalizing i with
  | h k ih =>
    by_cases hi : i ∈ base
    · exact Submodule.subset_span ⟨i, hi, rfl⟩
    · obtain ⟨s, hs, hf⟩ := step i hi
      apply (Submodule.span_le.mpr ?_) hf
      rintro _ ⟨j, hj, rfl⟩
      apply ih (w j) (by simpa [h] using hs j hj) j rfl

/-- Replacing a full coordinate power by a lower weighted-degree monomial
    strictly decreases the weight. -/
lemma weight_rewrite_decreases {ι : Type*} [DecidableEq ι]
    (w d : ι → ℕ) (e u : ι →₀ ℕ) (i : ι)
    (he : d i ≤ e i) (hu : Finsupp.weight w u < w i * d i) :
    Finsupp.weight w (e - Finsupp.single i (d i) + u) < Finsupp.weight w e := by
  have hle : Finsupp.single i (d i) ≤ e := Finsupp.single_le_iff.mpr he
  have heq : e - Finsupp.single i (d i) + Finsupp.single i (d i) = e := tsub_add_cancel_of_le hle
  have hw := congrArg (Finsupp.weight w) heq
  simp only [map_add, Finsupp.weight_single, nsmul_eq_mul] at hw ⊢
  change Finsupp.weight w (e - Finsupp.single i (d i)) + d i * w i = Finsupp.weight w e at hw
  rw [Nat.mul_comm (d i) (w i)] at hw
  omega

/-- Strictly weighted triangular rewrites span all monomials by the bounded ones.
    The rewrite membership is the algebraic consequence of the equations
    `x i ^ d i = eval x (p i)`. -/
lemma span_of_weighted_monomial_rewrites {K ι V : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module K V]
    (w d : ι → ℕ) (p : ι → MvPolynomial ι K) (f : (ι →₀ ℕ) → V)
    (hdeg : ∀ i u, u ∈ (p i).support → Finsupp.weight w u < w i * d i)
    (hrewrite : ∀ e i, d i ≤ e i → f e ∈ Submodule.span K
      (f '' (((p i).support.image (fun u => e - Finsupp.single i (d i) + u)) : Set (ι →₀ ℕ)))) :
    ∀ e, f e ∈ Submodule.span K (f '' {e | ∀ i, e i < d i}) := by
  apply span_of_decreasing_rewrites (Finsupp.weight w) f
  intro e he
  simp only [Set.mem_setOf_eq, not_forall, not_lt] at he
  obtain ⟨i, hi⟩ := he
  refine ⟨(p i).support.image (fun u => e - Finsupp.single i (d i) + u), ?_, hrewrite e i hi⟩
  intro j hj
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
  exact weight_rewrite_decreases w d e u i hi (hdeg i u hu)

/-- A polynomial equation rewrites each divisible monomial as a linear combination
    of the monomials obtained by replacing that coordinate power. -/
lemma evaluation_rewrite {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (s : Finset (ι → K)) (p : MvPolynomial ι K) (i : ι) (d : ℕ)
    (hroot : ∀ x ∈ s, x i ^ d = MvPolynomial.eval x p)
    (e : ι →₀ ℕ) (he : d ≤ e i) :
    (fun x : s => MvPolynomial.eval x.val (MvPolynomial.monomial e (1 : K))) ∈
      Submodule.span K ((fun e : ι →₀ ℕ => fun x : s =>
        MvPolynomial.eval x.val (MvPolynomial.monomial e (1 : K))) ''
        ((p.support.image (fun u => e - Finsupp.single i d + u)) : Set (ι →₀ ℕ))) := by
  classical
  let m : (ι →₀ ℕ) → (s → K) := fun e x => MvPolynomial.eval x.val (MvPolynomial.monomial e (1 : K))
  have hdecomp : e - Finsupp.single i d + Finsupp.single i d = e :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr he)
  have hm : m e = ∑ u ∈ p.support, (MvPolynomial.coeff u p) • m (e - Finsupp.single i d + u) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, m]
    conv_lhs => rw [← hdecomp, MvPolynomial.monomial_add_single]
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X, hroot x.val x.property]
    conv_lhs => rw [p.as_sum]
    simp only [MvPolynomial.eval_sum, Finset.mul_sum, MvPolynomial.eval_monomial, one_mul]
    apply Finset.sum_congr rfl
    intro u hu
    have hp : ((e - Finsupp.single i d) + u).prod (fun j k => x.val j ^ k) =
        (e - Finsupp.single i d).prod (fun j k => x.val j ^ k) * u.prod (fun j k => x.val j ^ k) := by
      have hm : (MvPolynomial.monomial ((e - Finsupp.single i d) + u) (1 : K)) =
          MvPolynomial.monomial (e - Finsupp.single i d) 1 * MvPolynomial.monomial u 1 := by
        rw [MvPolynomial.monomial_mul, one_mul]
      have hv := congrArg (MvPolynomial.eval x.val) hm
      simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_monomial, one_mul] using hv
    rw [hp]
    ring
  change m e ∈ _
  rw [hm]
  apply Submodule.sum_mem
  intro u hu
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨_, Finset.mem_image.mpr ⟨u, hu, rfl⟩, rfl⟩

/-- Conditional final counting step: interpolation plus weighted monomial reduction. -/
lemma weighted_root_count_of_interpolation {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] (w d : ι → ℕ)
    (p : ι → MvPolynomial ι K) (s : Finset (ι → K))
    (hdeg : ∀ i u, u ∈ (p i).support → Finsupp.weight w u < w i * d i)
    (hroot : ∀ x ∈ s, ∀ i, x i ^ d i = MvPolynomial.eval x (p i))
    (hinterp : ∀ V : Submodule K (s → K),
      (∀ e : ι →₀ ℕ, (fun x : s => MvPolynomial.eval x.val (MvPolynomial.monomial e (1 : K))) ∈ V) → V = ⊤) :
    s.card ≤ ∏ i, d i := by
  classical
  let f : (ι →₀ ℕ) → (s → K) := fun e x => MvPolynomial.eval x.val (MvPolynomial.monomial e (1 : K))
  let E : ((i : ι) → Fin (d i)) → (ι →₀ ℕ) := fun b =>
    Finsupp.equivFunOnFinite.symm (fun i => (b i).val)
  let V : Submodule K (s → K) := Submodule.span K (Set.range (f ∘ E))
  have hall := span_of_weighted_monomial_rewrites w d p f hdeg (fun e i hi =>
    evaluation_rewrite s (p i) i (d i) (fun x hx => hroot x hx i) e hi)
  have hbounded : ∀ e ∈ {e : ι →₀ ℕ | ∀ i, e i < d i}, f e ∈ V := by
    intro e he
    let b : (i : ι) → Fin (d i) := fun i => ⟨e i, he i⟩
    have hE : E b = e := by
      apply Finsupp.ext
      intro i
      rfl
    apply Submodule.subset_span
    exact ⟨b, by simp only [Function.comp_apply, hE]⟩
  have htop : V = ⊤ := by
    apply hinterp
    intro e
    apply (Submodule.span_le.mpr ?_) (hall e)
    rintro _ ⟨e, he, rfl⟩
    exact hbounded e he
  have hcard := cardinal_le_of_spanning_functions (f ∘ E) htop
  simpa [Fintype.card_pi] using hcard


/- Apply a weighted polynomial root count to the joint perturbation of all sheets. -/
namespace OMA.MaxwellTransfer
open Arxiv.«2607.27197» MvPolynomial

private def flatten {n : ℕ} (z : (Fin n → ℝ) × E) : ChartVars n → ℝ :=
  Sum.elim z.1 (fun k => z.2 k)

private lemma flatten_injective {n : ℕ} : Function.Injective (flatten (n := n)) := by
  intro u v h
  apply Prod.ext
  · exact funext fun i => congrFun h (.inl i)
  · ext k
    exact congrFun h (.inr k)

lemma eqs_of_mem {n : ℕ} (m : Fin n → ℝ) (a : Fin n → E) (t : ℝ) (ht : t ≠ 0)
    {p : (Fin n → ℝ) × E} (hp : p ∈ perturbedLifts m a (6*n) t) (i : ChartVars n) :
    flatten p i ^ chartPower n i = eval (flatten p) (chartRHS (fun j k => a j k) m t i) := by
  refine chart_root_of_equations (fun j k => a j k) m t ht p.1 (fun k => p.2 k) ?_ ?_ i
  · intro j
    simpa [EuclideanSpace.real_norm_sq_eq] using hp.1 j
  · intro k
    have he := congrArg (fun v : E => v k) hp.2
    change (WithLp.ofLp (∑ j, (m j * ∏ i ∈ Finset.univ.erase j, p.1 i ^ 3) • (p.2 - a j))) k =
      (WithLp.ofLp (t • powerVector (6*n) p.2)) k at he
    simpa [WithLp.ofLp_sum, powerVector, Finset.sum_apply, mul_comm, mul_left_comm, mul_assoc] using he

lemma average_of_root_count {n : ℕ} (m : Fin n → ℝ) (a : Fin n → E)
    (hroot : ∀ (t : ℝ), 0 < t → ∀ s : Finset (ChartVars n → ℝ),
      (∀ x ∈ s, ∀ i, x i ^ chartPower n i = eval x (chartRHS (fun j k => a j k) m t i)) →
      s.card ≤ 2 ^ n * (6*n)^3) :
    (∑ σ : Fin n → Bool, (nondegenerateEquilibria (signedCharge m σ) a).encard) ≤
      ((2 ^ n * (6*n)^3 : ℕ) : ℕ∞) := by
  classical
  apply MaxwellSignAggregate.sum_encard_le_of_finite_samples
  intro S hS hsub
  let := hS.fintype
  obtain ⟨t, ht, ⟨e⟩⟩ := sampleToLift m a (6*n) S hS (fun p hp => hsub hp)
  let f (i : S) := flatten (e i).val
  have hfi : Function.Injective f := flatten_injective.comp (Subtype.val_injective.comp e.injective)
  let s : Finset (ChartVars n → ℝ) := Finset.univ.image f
  have hs : s.card ≤ 2 ^ n * (6*n)^3 := by
    apply hroot t ht
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact eqs_of_mem m a t ht.ne' (e i).property
  have hcard : s.card = Fintype.card S := by
    simp [s, Finset.card_image_of_injective _ hfi]
  rw [hcard] at hs
  rw [← Set.coe_fintypeCard]
  exact_mod_cast hs

end OMA.MaxwellTransfer

open OMA.MaxwellTransfer

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R2.H1 := by
  intro n hn q a _ _
  let m := fun j => |q j|
  have h := average_of_root_count m a (fun t ht s hs => by
    have hb := weighted_root_count_of_interpolation chartWeight (chartPower n)
      (chartRHS (fun j k => a j k) m t) s
      (fun j u hu => chartRHS_weight_lt hn _ _ _ j hu) hs
      (MaxwellInterpolation.eq_top_of_contains_monomials s)
    simpa [chartPower, Fintype.prod_sum_type] using hb)
  have hsign (σ : Fin n → Bool) : signedCharge m σ =
      (fun j => if σ j then |q j| else -|q j|) := by
    funext j
    rfl
  simpa only [hsign, Nat.cast_mul] using h
