import OMAStatements.S_mo_373545
import Mathlib

namespace OMA.S_mo_373545.Proof

open MeasureTheory Metric Set

private noncomputable def phi0 (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ 2

private noncomputable def potR (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if x = 0 then 0 else (2 * (n : ℝ)) / ‖x‖ ^ 2 - ‖x‖ ^ ((8 : ℝ) / ((n : ℝ) - 2))

private lemma hasFDerivAt_phi0 (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (phi0 n) ((2 : ℝ) • innerSL ℝ x) x := by
  have h : HasFDerivAt (phi0 n)
      ((2 : ℕ) • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x :=
    (hasFDerivAt_id x).norm_sq
  have heq : (2 : ℕ) • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) =
      (2 : ℝ) • innerSL ℝ x := by
    ext y
    simp
  rwa [heq] at h

private lemma gradient_phi0 (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (phi0 n) x = (2 : ℝ) • x := by
  have hg : HasGradientAt (phi0 n) ((2 : ℝ) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have heq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) ((2 : ℝ) • x) =
        (2 : ℝ) • innerSL ℝ x := by
      ext y
      simp [InnerProductSpace.toDual_apply_apply]
    rw [heq]
    exact hasFDerivAt_phi0 n x
  exact hg.gradient

private lemma contDiff_phi0 (n : ℕ) : ContDiff ℝ ⊤ (phi0 n) := by
  unfold phi0
  exact (contDiff_id (E := EuclideanSpace ℝ (Fin n))).norm_sq ℝ

private lemma potR_nonneg_of_mem_ball {n : ℕ} (hn : 3 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 ≤ potR n x := by
  unfold potR
  split_ifs with h0
  · exact le_rfl
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr h0
    have hnorm_lt : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hx
    have hnorm_le : ‖x‖ ≤ 1 := hnorm_lt.le
    have hsq_pos : 0 < ‖x‖ ^ 2 := by positivity
    have hsq_le : ‖x‖ ^ 2 ≤ 1 := by nlinarith
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdiv_ge : (2 * (n : ℝ)) ≤ (2 * (n : ℝ)) / ‖x‖ ^ 2 := by
      rw [le_div_iff₀ hsq_pos]
      nlinarith
    have hexp : 0 ≤ (8 : ℝ) / ((n : ℝ) - 2) := div_nonneg (by norm_num) (by linarith)
    have hrpow_le : ‖x‖ ^ ((8 : ℝ) / ((n : ℝ) - 2)) ≤ 1 :=
      Real.rpow_le_one (norm_nonneg x) hnorm_le hexp
    linarith

private lemma potR_le_div {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    potR n x ≤ (2 * (n : ℝ)) / ‖x‖ ^ 2 := by
  simp only [potR, hx, ↓reduceIte]
  have : 0 ≤ ‖x‖ ^ ((8 : ℝ) / ((n : ℝ) - 2)) := Real.rpow_nonneg (norm_nonneg x) _
  linarith

private lemma measurable_potR (n : ℕ) : Measurable (potR n) := by
  unfold potR
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (measurable_const.div (continuous_norm.measurable.pow_const 2)).sub
    (continuous_norm.measurable.pow_const _)

private lemma integrableOn_potR {n : ℕ} (hn : 3 ≤ n) :
    IntegrableOn (potR n) (ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hd1 : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by omega
  have hα : (2 : ℝ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [hdim]
    exact_mod_cast (by omega : 2 < n)
  refine integrableOn_ball_of_norm_le_rpow (C := 2 * (n : ℝ)) hd1 hα ?_
    (measurable_potR n).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have hnn : 0 ≤ potR n x := potR_nonneg_of_mem_ball hn hx
  rw [Real.norm_of_nonneg hnn]
  by_cases h0 : x = 0
  · subst h0
    simp [potR]
  · calc potR n x ≤ (2 * (n : ℝ)) / ‖x‖ ^ 2 := potR_le_div h0
      _ = (2 * (n : ℝ)) * ‖x‖ ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg (norm_nonneg x), Real.rpow_two, div_eq_mul_inv]

private lemma potR_mul_phi0_add_rpow {n : ℕ} (hn : 3 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    potR n x * phi0 n x + (phi0 n x) ^ ((2 * (n : ℝ)) / ((n : ℝ) - 2) - 1) = 2 * (n : ℝ) := by
  simp only [potR, hx, ↓reduceIte, phi0]
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnm2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq_ne : ‖x‖ ^ 2 ≠ 0 := by positivity
  have hrpow1 : (‖x‖ ^ 2) ^ ((2 * (n : ℝ)) / ((n : ℝ) - 2) - 1) =
      ‖x‖ ^ ((8 : ℝ) / ((n : ℝ) - 2) + 2) := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
    congr 1
    push_cast
    field_simp [hnm2]
    ring
  have hrpow2 : ‖x‖ ^ ((8 : ℝ) / ((n : ℝ) - 2)) * ‖x‖ ^ 2 =
      ‖x‖ ^ ((8 : ℝ) / ((n : ℝ) - 2) + 2) := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hnorm_pos]
    norm_cast
  rw [sub_mul, div_mul_cancel₀ _ hsq_ne, hrpow1, hrpow2]
  ring

private lemma young_convex_rpow {a b p : ℝ} (ha : 0 ≤ a) (hp : 1 < p) :
    a ^ (p - 1) * b ≤ (1 / p) * |a + b| ^ p - (1 / p) * |a| ^ p := by
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    dsimp only [q]
    field_simp [hp0.ne', hpm1.ne']
    ring
  have hy := Real.young_inequality_of_nonneg (abs_nonneg (a + b)) (Real.rpow_nonneg ha (p - 1)) hpq
  have hpow : (a ^ (p - 1)) ^ q = a ^ p := by
    rw [← Real.rpow_mul ha]
    congr 1
    dsimp only [q]
    field_simp [hpm1.ne']
  rw [hpow] at hy
  have hqinv : (1 : ℝ) / q = 1 - 1 / p := by
    dsimp only [q]
    field_simp [hp0.ne', hpm1.ne']
  have habs_a : |a| = a := abs_of_nonneg ha
  have hab : a + b ≤ |a + b| := le_abs_self (a + b)
  have hprod : a ^ (p - 1) * a = a ^ p := by
    by_cases ha0 : a = 0
    · subst ha0
      rw [Real.zero_rpow hpm1.ne', zero_mul, Real.zero_rpow hp0.ne']
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      conv_lhs => rhs; rw [← Real.rpow_one a]
      rw [← Real.rpow_add hapos]
      congr 1
      ring
  have hstep1 : a ^ (p - 1) * b ≤ |a + b| * a ^ (p - 1) - a ^ p := by
    have hmul : (a + b) * a ^ (p - 1) ≤ |a + b| * a ^ (p - 1) :=
      mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg ha (p - 1))
    linarith [hprod]
  have hstep2 : |a + b| ^ p / p + a ^ p / q - a ^ p = (1 / p) * |a + b| ^ p - (1 / p) * a ^ p := by
    have : a ^ p / q = a ^ p * (1 / q) := by ring
    rw [this, hqinv]
    ring
  rw [habs_a]
  linarith

private lemma gradient_eq_zero_of_notMem_tsupport {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ tsupport ψ) :
    gradient ψ x = 0 := by
  have hnhds : ψ =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hf : HasFDerivAt ψ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hnhds
  have hg : HasGradientAt ψ 0 x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa using hf
  exact hg.gradient

private lemma weak_pde {n : ℕ} (hn : 3 ≤ n)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hcomp : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      (inner ℝ (gradient (phi0 n) x) (gradient ψ x) +
        potR n x * phi0 n x * ψ x +
        (phi0 n x) ^ ((2 * (n : ℝ)) / ((n : ℝ) - 2) - 1) * ψ x) = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let U : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1
  have hmeas0 : (volume : Measure (EuclideanSpace ℝ (Fin n))) ({0} : Set (EuclideanSpace ℝ (Fin n))) = 0 :=
    measure_singleton (0 : EuclideanSpace ℝ (Fin n))
  have hne0_ae : ∀ᵐ (x : EuclideanSpace ℝ (Fin n)) ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp [hmeas0]
  have hcongr :
      ∫ x in U,
        (inner ℝ (gradient (phi0 n) x) (gradient ψ x) +
          potR n x * phi0 n x * ψ x +
          (phi0 n x) ^ ((2 * (n : ℝ)) / ((n : ℝ) - 2) - 1) * ψ x) =
      ∫ x in U,
        (inner ℝ ((2 : ℝ) • x) (gradient ψ x) + (2 * (n : ℝ)) * ψ x) := by
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [hne0_ae] with x hx _
    rw [gradient_phi0, add_assoc, ← add_mul, potR_mul_phi0_add_rpow hn hx]
  rw [hcongr]
  have hcompl0 : ∀ x ∉ U, inner ℝ ((2 : ℝ) • x) (gradient ψ x) + (2 * (n : ℝ)) * ψ x = 0 := by
    intro x hx
    have hnt : x ∉ tsupport ψ := fun h => hx (hsupp h)
    have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hnt
    have hg0 : gradient ψ x = 0 := gradient_eq_zero_of_notMem_tsupport hnt
    simp [hψ0, hg0]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl0]
  have hcont_ψ : Continuous ψ := hψ.continuous
  have hcont_fderiv : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  have hcont_grad : Continuous (gradient ψ) := by
    have h1 : gradient ψ = fun x =>
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ ψ x) := rfl
    rw [h1]
    exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp hcont_fderiv
  have hcomp_grad : HasCompactSupport (gradient ψ) := by
    refine HasCompactSupport.of_support_subset_isCompact hcomp.isCompact ?_
    intro x hx
    by_contra hnt
    exact hx (gradient_eq_zero_of_notMem_tsupport hnt)
  have hψ_int : Integrable ψ volume := hcont_ψ.integrable_of_hasCompactSupport hcomp
  have hinner_int : Integrable (fun x => inner ℝ ((2 : ℝ) • x) (gradient ψ x)) volume := by
    have hcont : Continuous (fun x => inner ℝ ((2 : ℝ) • x) (gradient ψ x)) :=
      ((continuous_const (y := (2 : ℝ))).smul continuous_id).inner hcont_grad
    have hcs : HasCompactSupport (fun x => inner ℝ ((2 : ℝ) • x) (gradient ψ x)) := by
      refine HasCompactSupport.of_support_subset_isCompact hcomp_grad.isCompact ?_
      intro x hx
      by_contra hnt
      have hg0 : gradient ψ x = 0 := image_eq_zero_of_notMem_tsupport hnt
      rw [Function.mem_support, hg0, inner_zero_right] at hx
      exact hx rfl
    exact hcont.integrable_of_hasCompactSupport hcs
  rw [integral_add hinner_int (hψ_int.const_mul _)]
  have hinner_sum : ∀ x : EuclideanSpace ℝ (Fin n),
      inner ℝ ((2 : ℝ) • x) (gradient ψ x) =
        ∑ i : Fin n, (2 * x i) * fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
    intro x
    rw [inner_smul_left, PiLp.inner_apply]
    simp only [conj_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hfd : fderiv ℝ ψ x (EuclideanSpace.single i 1) = (gradient ψ x) i := by
      have h1 : inner ℝ (gradient ψ x) (EuclideanSpace.single i 1) =
          fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
        rw [gradient, InnerProductSpace.toDual_symm_apply]
      rw [← h1, EuclideanSpace.inner_single_right]
      simp
    rw [hfd]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  simp_rw [hinner_sum]
  have hterm_int : ∀ i : Fin n,
      Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
        (2 * x i) * fderiv ℝ ψ x (EuclideanSpace.single i 1)) volume := by
    intro i
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        (2 * x i) * fderiv ℝ ψ x (EuclideanSpace.single i 1)) := by
      refine (continuous_const.mul (EuclideanSpace.proj i).continuous).mul ?_
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp hcont_fderiv
    have hcs : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) =>
        (2 * x i) * fderiv ℝ ψ x (EuclideanSpace.single i 1)) := by
      refine HasCompactSupport.of_support_subset_isCompact hcomp.isCompact ?_
      intro x hx
      by_contra hnt
      have hnhds : ψ =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnt
      have hfd0 : fderiv ℝ ψ x = 0 :=
        ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hnhds).fderiv
      simp [hfd0] at hx
    exact hcont.integrable_of_hasCompactSupport hcs
  rw [integral_finsetSum _ (fun i _ => hterm_int i)]
  have hibp : ∀ i : Fin n,
      ∫ x : EuclideanSpace ℝ (Fin n),
        (2 * x i) * fderiv ℝ ψ x (EuclideanSpace.single i 1) = - ∫ x, 2 * ψ x := by
    intro i
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x => 2 * x i
    have hf_fderiv : ∀ x, HasFDerivAt f ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
      intro x
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).const_mul 2
    have hfv : ∀ x, fderiv ℝ f x (EuclideanSpace.single i 1) = 2 := by
      intro x
      rw [(hf_fderiv x).fderiv]
      simp [EuclideanSpace.proj]
    have hf'g : Integrable (fun x => fderiv ℝ f x (EuclideanSpace.single i 1) * ψ x) volume := by
      simp_rw [hfv]
      exact hψ_int.const_mul 2
    have hfg : Integrable (fun x => f x * ψ x) volume := by
      have hcont : Continuous (fun x => f x * ψ x) :=
        (continuous_const.mul (EuclideanSpace.proj i).continuous).mul hcont_ψ
      have hcs : HasCompactSupport (fun x => f x * ψ x) := hcomp.mul_left
      exact hcont.integrable_of_hasCompactSupport hcs
    have hres := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (v := EuclideanSpace.single i 1) hf'g (hterm_int i) hfg
      (fun x _ => (hf_fderiv x).differentiableAt)
      (fun x _ => hψ.differentiable (by simp) x)
    simp_rw [hfv] at hres
    exact hres
  simp_rw [hibp]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const_mul,
    integral_const_mul]
  ring

end OMA.S_mo_373545.Proof

theorem OMA.solution : type_of% @OMA.S_mo_373545.main := by
  intro n hn
  dsimp only
  let U : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
  let N : ℝ := (2 * (n : ℝ)) / ((n : ℝ) - 2)
  refine ⟨OMA.S_mo_373545.Proof.potR n, OMA.S_mo_373545.Proof.phi0 n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_373545.Proof.integrableOn_potR hn
  · intro x hx
    linarith [OMA.S_mo_373545.Proof.potR_nonneg_of_mem_ball hn hx]
  · exact OMA.S_mo_373545.Proof.contDiff_phi0 n
  · intro x hx
    have hle : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx
    refine ⟨sq_nonneg ‖x‖, ?_⟩
    simpa [OMA.S_mo_373545.Proof.phi0] using (by nlinarith [norm_nonneg x] : ‖x‖ ^ 2 ≤ 1)
  · intro x hx
    have heq : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
    simp [OMA.S_mo_373545.Proof.phi0, heq]
  · intro ψ hψ hcomp hsupp
    exact OMA.S_mo_373545.Proof.weak_pde hn hψ hcomp hsupp
  · intro ψ hψ hcomp hsupp
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hNgt1 : 1 < N := by
      dsimp only [N]
      rw [one_lt_div (by linarith)]
      linarith
    have hNinv : ((n : ℝ) - 2) / (2 * (n : ℝ)) = 1 / N := by
      dsimp only [N]
      field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 2 ≠ 0 by linarith]
    have hR_int : MeasureTheory.IntegrableOn (OMA.S_mo_373545.Proof.potR n) U MeasureTheory.volume :=
      OMA.S_mo_373545.Proof.integrableOn_potR hn
    have hcont_phi0 : Continuous (OMA.S_mo_373545.Proof.phi0 n) :=
      (OMA.S_mo_373545.Proof.contDiff_phi0 n).continuous
    have hcont_ψ : Continuous ψ := hψ.continuous
    have hcont_g0 : Continuous (gradient (OMA.S_mo_373545.Proof.phi0 n)) := by
      have : gradient (OMA.S_mo_373545.Proof.phi0 n) = fun x => (2 : ℝ) • x :=
        funext (OMA.S_mo_373545.Proof.gradient_phi0 n)
      rw [this]
      exact (continuous_const (y := (2 : ℝ))).smul continuous_id
    have hcont_gψ : Continuous (gradient ψ) := by
      have h1 : gradient ψ = fun x =>
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ ψ x) := rfl
      rw [h1]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        (hψ.continuous_fderiv (by simp))
    have hgrad_add : ∀ x, gradient (OMA.S_mo_373545.Proof.phi0 n + ψ) x =
        gradient (OMA.S_mo_373545.Proof.phi0 n) x + gradient ψ x := by
      intro x
      have h1 := ((OMA.S_mo_373545.Proof.contDiff_phi0 n).differentiable (by simp) x).hasFDerivAt
      have h2 := (hψ.differentiable (by simp) x).hasFDerivAt
      rw [gradient, (h1.add h2).fderiv, map_add, gradient, gradient]
    have hcont_intOn : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, Continuous f →
        MeasureTheory.IntegrableOn f U MeasureTheory.volume := by
      intro f hf
      exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        Metric.ball_subset_closedBall
    have hRmul_int : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, Continuous f →
        MeasureTheory.IntegrableOn (fun x => OMA.S_mo_373545.Proof.potR n x * f x) U MeasureTheory.volume := by
      intro f hf
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_bound_of_continuousOn
        hf.continuousOn
      have hC0 : 0 ≤ C := le_trans (norm_nonneg (f 0)) (hC 0 (Metric.mem_closedBall_self zero_le_one))
      refine MeasureTheory.Integrable.mono' (hR_int.norm.const_mul C)
        ((OMA.S_mo_373545.Proof.measurable_potR n).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_ball] with x hx
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC x (Metric.ball_subset_closedBall hx)) (norm_nonneg _)
    have hint_phi0 : MeasureTheory.IntegrableOn
        (fun x => (1 / 2 : ℝ) * (‖gradient (OMA.S_mo_373545.Proof.phi0 n) x‖ ^ 2 +
          OMA.S_mo_373545.Proof.potR n x * (OMA.S_mo_373545.Proof.phi0 n x) ^ 2) +
          ((n : ℝ) - 2) / (2 * (n : ℝ)) * |OMA.S_mo_373545.Proof.phi0 n x| ^ N)
        U MeasureTheory.volume := by
      have h1 : MeasureTheory.IntegrableOn
          (fun x => ‖gradient (OMA.S_mo_373545.Proof.phi0 n) x‖ ^ 2) U MeasureTheory.volume :=
        hcont_intOn (hcont_g0.norm.pow 2)
      have h2 : MeasureTheory.IntegrableOn
          (fun x => OMA.S_mo_373545.Proof.potR n x * (OMA.S_mo_373545.Proof.phi0 n x) ^ 2)
          U MeasureTheory.volume :=
        hRmul_int (hcont_phi0.pow 2)
      have h3 : MeasureTheory.IntegrableOn
          (fun x => ((n : ℝ) - 2) / (2 * (n : ℝ)) * |OMA.S_mo_373545.Proof.phi0 n x| ^ N)
          U MeasureTheory.volume :=
        hcont_intOn (continuous_const.mul (hcont_phi0.abs.rpow_const (fun _ => Or.inr (by linarith [hNgt1]))))
      exact ((h1.add h2).const_mul (1 / 2)).add h3
    have hint_add : MeasureTheory.IntegrableOn
        (fun x => (1 / 2 : ℝ) * (‖gradient (OMA.S_mo_373545.Proof.phi0 n + ψ) x‖ ^ 2 +
          OMA.S_mo_373545.Proof.potR n x * ((OMA.S_mo_373545.Proof.phi0 n + ψ) x) ^ 2) +
          ((n : ℝ) - 2) / (2 * (n : ℝ)) * |(OMA.S_mo_373545.Proof.phi0 n + ψ) x| ^ N)
        U MeasureTheory.volume := by
      have h1 : MeasureTheory.IntegrableOn
          (fun x => ‖gradient (OMA.S_mo_373545.Proof.phi0 n + ψ) x‖ ^ 2) U MeasureTheory.volume := by
        have hcont : Continuous (fun x => ‖gradient (OMA.S_mo_373545.Proof.phi0 n + ψ) x‖ ^ 2) := by
          simp_rw [hgrad_add]
          exact (hcont_g0.add hcont_gψ).norm.pow 2
        exact hcont_intOn hcont
      have h2 : MeasureTheory.IntegrableOn
          (fun x => OMA.S_mo_373545.Proof.potR n x * ((OMA.S_mo_373545.Proof.phi0 n + ψ) x) ^ 2)
          U MeasureTheory.volume :=
        hRmul_int ((hcont_phi0.add hcont_ψ).pow 2)
      have h3 : MeasureTheory.IntegrableOn
          (fun x => ((n : ℝ) - 2) / (2 * (n : ℝ)) * |(OMA.S_mo_373545.Proof.phi0 n + ψ) x| ^ N)
          U MeasureTheory.volume :=
        hcont_intOn (continuous_const.mul
          ((hcont_phi0.add hcont_ψ).abs.rpow_const (fun _ => Or.inr (by linarith [hNgt1]))))
      exact ((h1.add h2).const_mul (1 / 2)).add h3
    have hint_pde : MeasureTheory.IntegrableOn
        (fun x => inner ℝ (gradient (OMA.S_mo_373545.Proof.phi0 n) x) (gradient ψ x) +
          OMA.S_mo_373545.Proof.potR n x * OMA.S_mo_373545.Proof.phi0 n x * ψ x +
          (OMA.S_mo_373545.Proof.phi0 n x) ^ (N - 1) * ψ x)
        U MeasureTheory.volume := by
      have h1 := hcont_intOn (hcont_g0.inner hcont_gψ)
      have h2 : MeasureTheory.IntegrableOn
          (fun x => OMA.S_mo_373545.Proof.potR n x * (OMA.S_mo_373545.Proof.phi0 n x * ψ x))
          U MeasureTheory.volume :=
        hRmul_int (hcont_phi0.mul hcont_ψ)
      have h2' : MeasureTheory.IntegrableOn
          (fun x => OMA.S_mo_373545.Proof.potR n x * OMA.S_mo_373545.Proof.phi0 n x * ψ x)
          U MeasureTheory.volume := by
        simpa [mul_assoc] using h2
      have h3 := hcont_intOn ((hcont_phi0.rpow_const (p := N - 1) (fun _ => Or.inr (by linarith [hNgt1]))).mul hcont_ψ)
      exact (h1.add h2').add h3
    have hpt : ∀ x ∈ U,
        (inner ℝ (gradient (OMA.S_mo_373545.Proof.phi0 n) x) (gradient ψ x) +
          OMA.S_mo_373545.Proof.potR n x * OMA.S_mo_373545.Proof.phi0 n x * ψ x +
          (OMA.S_mo_373545.Proof.phi0 n x) ^ (N - 1) * ψ x) ≤
        ((1 / 2 : ℝ) * (‖gradient (OMA.S_mo_373545.Proof.phi0 n + ψ) x‖ ^ 2 +
          OMA.S_mo_373545.Proof.potR n x * ((OMA.S_mo_373545.Proof.phi0 n + ψ) x) ^ 2) +
          ((n : ℝ) - 2) / (2 * (n : ℝ)) * |(OMA.S_mo_373545.Proof.phi0 n + ψ) x| ^ N) -
        ((1 / 2 : ℝ) * (‖gradient (OMA.S_mo_373545.Proof.phi0 n) x‖ ^ 2 +
          OMA.S_mo_373545.Proof.potR n x * (OMA.S_mo_373545.Proof.phi0 n x) ^ 2) +
          ((n : ℝ) - 2) / (2 * (n : ℝ)) * |OMA.S_mo_373545.Proof.phi0 n x| ^ N) := by
      intro x hx
      rw [hgrad_add x, norm_add_sq_real, hNinv]
      have hRnn : 0 ≤ OMA.S_mo_373545.Proof.potR n x :=
        OMA.S_mo_373545.Proof.potR_nonneg_of_mem_ball hn hx
      have hφnn : 0 ≤ OMA.S_mo_373545.Proof.phi0 n x := sq_nonneg ‖x‖
      have hy := OMA.S_mo_373545.Proof.young_convex_rpow (b := ψ x) hφnn hNgt1
      have hsq1 : 0 ≤ ‖gradient ψ x‖ ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ OMA.S_mo_373545.Proof.potR n x * (ψ x) ^ 2 := mul_nonneg hRnn (sq_nonneg _)
      simp only [Pi.add_apply]
      linarith
    have hmono := MeasureTheory.setIntegral_mono_on hint_pde (hint_add.sub hint_phi0)
      measurableSet_ball hpt
    simp only [Pi.sub_apply] at hmono
    rw [OMA.S_mo_373545.Proof.weak_pde hn hψ hcomp hsupp,
      MeasureTheory.integral_sub hint_add hint_phi0] at hmono
    unfold OMA.S_mo_373545.energy
    linarith
  · rintro ⟨c, hc, hce⟩
    set r : ℝ := min 1 (Real.sqrt (c / 2))
    have hrpos : 0 < r := lt_min zero_lt_one (Real.sqrt_pos.mpr (by linarith))
    have hrle1 : r ≤ 1 := min_le_left _ _
    have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ U :=
      Metric.ball_subset_ball hrle1
    have hball_lt : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        OMA.S_mo_373545.Proof.phi0 n x < c := by
      intro x hx
      have hxn : ‖x‖ < r := by simpa [Metric.mem_ball] using hx
      have hxsq : ‖x‖ < Real.sqrt (c / 2) := lt_of_lt_of_le hxn (min_le_right _ _)
      have hsq : ‖x‖ ^ 2 < c / 2 := by
        have := sq_lt_sq' (by linarith [norm_nonneg x, Real.sqrt_nonneg (c / 2)]) hxsq
        rwa [Real.sq_sqrt (by linarith)] at this
      dsimp only [OMA.S_mo_373545.Proof.phi0]
      linarith
    have hae_ball : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)),
        c ≤ OMA.S_mo_373545.Proof.phi0 n x :=
      MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono hball_sub le_rfl) hce
    have hae_false : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)),
        False := by
      filter_upwards [hae_ball, MeasureTheory.ae_restrict_mem measurableSet_ball] with x hx1 hx2
      linarith [hball_lt x hx2]
    have hvol0 : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) = 0 := by
      have := MeasureTheory.ae_iff.mp hae_false
      simpa [MeasureTheory.Measure.restrict_apply_univ] using this
    exact (Metric.measure_ball_pos MeasureTheory.volume 0 hrpos).ne' hvol0
