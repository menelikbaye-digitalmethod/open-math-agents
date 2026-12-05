import OMAStatements.S_mo_457282

-- Problem: finite dimensionality of a subspace of a Banach space
-- Upstream: formal-conjectures statements/mo-457282.lean:0 (declaration OMA.S_mo_457282.main)
-- Credit: @ogaarden (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace MO457282

def posSq (t : ℝ) : ℝ := (max 0 t) ^ 2

def posSqDeriv (t : ℝ) : ℝ := 2 * max 0 t

lemma posSq_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : posSq t = 0 := by
  simp [posSq, max_eq_left ht]

lemma posSqDeriv_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : posSqDeriv t = 0 := by
  simp [posSqDeriv, max_eq_left ht]

lemma continuous_posSq : Continuous posSq := by
  unfold posSq
  fun_prop

lemma continuous_posSqDeriv : Continuous posSqDeriv := by
  unfold posSqDeriv
  fun_prop

lemma hasDerivAt_posSq (t : ℝ) : HasDerivAt posSq (posSqDeriv t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hEq : posSq =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact posSq_eq_zero_of_nonpos hs.le
    rw [posSqDeriv_eq_zero_of_nonpos ht.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq
  · rw [posSqDeriv_eq_zero_of_nonpos le_rfl, hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm' (a := fun s : ℝ => |s|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
      rw [slope_def_field, posSq_eq_zero_of_nonpos le_rfl, sub_zero, sub_zero]
      rcases le_or_gt s 0 with hs0 | hs0
      · simp [posSq_eq_zero_of_nonpos hs0]
      · have hpos : posSq s = s ^ 2 := by simp [posSq, max_eq_right hs0.le]
        rw [hpos, sq, mul_div_cancel_right₀ s hs, Real.norm_eq_abs]
    · have hcont : Tendsto (fun s : ℝ => |s|) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto
      exact hcont.mono_left nhdsWithin_le_nhds
  · have hEq : posSq =ᶠ[𝓝 t] fun s => s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hs0 : (0 : ℝ) ≤ s := le_of_lt (Set.mem_Ioi.mp hs)
      simp [posSq, max_eq_right hs0]
    have hd : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have hval : posSqDeriv t = 2 * t := by simp [posSqDeriv, max_eq_right ht.le]
    rw [hval]
    exact hd.congr_of_eventuallyEq hEq

def bump (a b x : ℝ) : ℝ := posSq (x - a) * posSq (b - x)

def bumpDeriv (a b x : ℝ) : ℝ :=
  posSqDeriv (x - a) * posSq (b - x) - posSq (x - a) * posSqDeriv (b - x)

lemma continuous_bump (a b : ℝ) : Continuous (bump a b) := by
  unfold bump posSq
  fun_prop

lemma continuous_bumpDeriv (a b : ℝ) : Continuous (bumpDeriv a b) := by
  unfold bumpDeriv posSq posSqDeriv
  fun_prop

lemma hasDerivAt_bump (a b x : ℝ) : HasDerivAt (bump a b) (bumpDeriv a b x) x := by
  have h1 := (hasDerivAt_posSq (x - a)).comp x ((hasDerivAt_id' x).sub_const a)
  have h2 := (hasDerivAt_posSq (b - x)).comp x ((hasDerivAt_const x b).sub (hasDerivAt_id' x))
  have hmul : HasDerivAt (bump a b)
      ((posSqDeriv (x - a) * 1) * posSq (b - x) +
        posSq (x - a) * (posSqDeriv (b - x) * (0 - 1))) x :=
    h1.mul h2
  have hring : (posSqDeriv (x - a) * 1) * posSq (b - x) +
      posSq (x - a) * (posSqDeriv (b - x) * (0 - 1)) = bumpDeriv a b x := by
    unfold bumpDeriv
    ring
  rwa [hring] at hmul

lemma bump_nonneg (a b x : ℝ) : 0 ≤ bump a b x := by
  unfold bump posSq
  positivity

lemma bump_eq_zero_of_not_mem {a b x : ℝ} (hx : x ∉ Ioo a b) : bump a b x = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
  rcases hx with hxa | hbx
  · simp [bump, posSq_eq_zero_of_nonpos (sub_nonpos.mpr hxa)]
  · simp [bump, posSq_eq_zero_of_nonpos (sub_nonpos.mpr hbx)]

lemma bumpDeriv_eq_zero_of_not_mem {a b x : ℝ} (hx : x ∉ Ioo a b) : bumpDeriv a b x = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
  rcases hx with hxa | hbx
  · simp [bumpDeriv, posSq_eq_zero_of_nonpos (sub_nonpos.mpr hxa),
      posSqDeriv_eq_zero_of_nonpos (sub_nonpos.mpr hxa)]
  · simp [bumpDeriv, posSq_eq_zero_of_nonpos (sub_nonpos.mpr hbx),
      posSqDeriv_eq_zero_of_nonpos (sub_nonpos.mpr hbx)]

lemma bump_pos_of_mem {a b x : ℝ} (hx : x ∈ Ioo a b) : 0 < bump a b x := by
  have h1 : 0 < x - a := sub_pos.mpr hx.1
  have h2 : 0 < b - x := sub_pos.mpr hx.2
  simp only [bump, posSq, max_eq_right h1.le, max_eq_right h2.le]
  positivity

lemma isWeakDeriv_of_hasDerivAt {u v : ℝ → ℝ}
    (huv : ∀ x, HasDerivAt u (v x) x) (hv : Continuous v) :
    OMA.S_mo_457282.IsWeakDeriv u v := by
  intro φ hφ_cd hφ_cs hφ_sub
  have hφ_diff : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    (hφ_cd.differentiable (by simp) x).hasDerivAt
  have hφ_dcont : Continuous (deriv φ) :=
    hφ_cd.continuous_deriv (by simp)
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => huv x) (fun x _ => hφ_diff x)
    (hv.intervalIntegrable 0 1) (hφ_dcont.intervalIntegrable 0 1)
  have hφ0 : φ 0 = 0 := by
    by_contra h
    have hmem := hφ_sub (subset_tsupport φ h)
    linarith [hmem.1]
  have hφ1 : φ 1 = 0 := by
    by_contra h
    have hmem := hφ_sub (subset_tsupport φ h)
    linarith [hmem.2]
  rw [hibp, hφ0, hφ1]
  ring

lemma inH_of_hasDerivAt {u v : ℝ → ℝ}
    (huv : ∀ x, HasDerivAt u (v x) x) (hv : Continuous v) :
    OMA.S_mo_457282.InH u v := by
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun x => (huv x).continuousAt
  refine ⟨hu.locallyIntegrable.locallyIntegrableOn _, hv.locallyIntegrable.locallyIntegrableOn _,
    isWeakDeriv_of_hasDerivAt huv hv, ?_, ?_⟩
  · have hcont : Continuous (fun x : ℝ => x ^ 2 * v x ^ 2) := by fun_prop
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · have hcont : Continuous (fun x : ℝ => u x ^ 2) := by fun_prop
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma bump_scale_lower {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : 2 * ρ ≤ 1) :
    ρ ^ 9 / 131072 ≤ ∫ x in Ioo (0 : ℝ) 1, bump ρ (2 * ρ) x ^ 2 := by
  have hsub : Ioo (5 / 4 * ρ) (7 / 4 * ρ) ⊆ Ioo (0 : ℝ) 1 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint_full : IntegrableOn (fun x => bump ρ (2 * ρ) x ^ 2) (Ioo (0 : ℝ) 1) := by
    have hc : Continuous (fun x => bump ρ (2 * ρ) x ^ 2) := (continuous_bump ρ (2 * ρ)).pow 2
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hstep1 :
      ∫ x in Ioo (5 / 4 * ρ) (7 / 4 * ρ), bump ρ (2 * ρ) x ^ 2 ≤
      ∫ x in Ioo (0 : ℝ) 1, bump ρ (2 * ρ) x ^ 2 := by
    refine setIntegral_mono_set hint_full ?_ hsub.eventuallyLE
    exact Eventually.of_forall fun x => sq_nonneg _
  have hconst_int : IntegrableOn (fun _ : ℝ => ρ ^ 8 / 65536) (Ioo (5 / 4 * ρ) (7 / 4 * ρ)) := by
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have hstep2 :
      ∫ _ in Ioo (5 / 4 * ρ) (7 / 4 * ρ), (ρ ^ 8 / 65536) ≤
      ∫ x in Ioo (5 / 4 * ρ) (7 / 4 * ρ), bump ρ (2 * ρ) x ^ 2 := by
    refine setIntegral_mono_on hconst_int (hint_full.mono_set hsub) measurableSet_Ioo fun x hx => ?_
    have hxa : ρ / 4 ≤ x - ρ := by linarith [hx.1]
    have hbx : ρ / 4 ≤ 2 * ρ - x := by linarith [hx.2]
    have hxa0 : 0 ≤ x - ρ := by linarith
    have hbx0 : 0 ≤ 2 * ρ - x := by linarith
    have hb : ρ ^ 4 / 256 ≤ bump ρ (2 * ρ) x := by
      simp only [bump, posSq, max_eq_right hxa0, max_eq_right hbx0]
      have h1 : (ρ / 4) ^ 2 ≤ (x - ρ) ^ 2 := by nlinarith
      have h2 : (ρ / 4) ^ 2 ≤ (2 * ρ - x) ^ 2 := by nlinarith
      have h3 : (ρ / 4) ^ 2 * (ρ / 4) ^ 2 ≤ (x - ρ) ^ 2 * (2 * ρ - x) ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith [h3]
    have hρ4 : 0 ≤ ρ ^ 4 / 256 := by positivity
    have hsq : (ρ ^ 4 / 256) ^ 2 ≤ bump ρ (2 * ρ) x ^ 2 := by
      nlinarith [bump_nonneg ρ (2 * ρ) x]
    linarith [hsq]
  have heval : ∫ _ in Ioo (5 / 4 * ρ) (7 / 4 * ρ), (ρ ^ 8 / 65536) = ρ ^ 9 / 131072 := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, smul_eq_mul,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  linarith

lemma bump_scale_upper {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : 2 * ρ ≤ 1) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * bumpDeriv ρ (2 * ρ) x ^ 2 ≤ 16 * ρ ^ 9 := by
  have hsub : Ioo ρ (2 * ρ) ⊆ Ioo (0 : ℝ) 1 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hEq :
      ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * bumpDeriv ρ (2 * ρ) x ^ 2 =
      ∫ x in Ioo ρ (2 * ρ), x ^ 2 * bumpDeriv ρ (2 * ρ) x ^ 2 := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1
    ext x
    by_cases hx : x ∈ Ioo ρ (2 * ρ)
    · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub hx)]
    · by_cases hx01 : x ∈ Ioo (0 : ℝ) 1
      · simp [Set.indicator_of_notMem hx, Set.indicator_of_mem hx01, bumpDeriv_eq_zero_of_not_mem hx]
      · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx01]
  rw [hEq]
  have hint : IntegrableOn (fun x => x ^ 2 * bumpDeriv ρ (2 * ρ) x ^ 2) (Ioo ρ (2 * ρ)) := by
    have hc : Continuous (fun x : ℝ => x ^ 2 * bumpDeriv ρ (2 * ρ) x ^ 2) := by
      have := continuous_bumpDeriv ρ (2 * ρ)
      fun_prop
    exact (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mono_set hsub
  have hconst_int : IntegrableOn (fun _ : ℝ => 16 * ρ ^ 8) (Ioo ρ (2 * ρ)) := by
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have hle :
      ∫ x in Ioo ρ (2 * ρ), x ^ 2 * bumpDeriv ρ (2 * ρ) x ^ 2 ≤
      ∫ _ in Ioo ρ (2 * ρ), (16 * ρ ^ 8) := by
    refine setIntegral_mono_on hint hconst_int measurableSet_Ioo fun x hx => ?_
    have hxa0 : 0 ≤ x - ρ := by linarith [hx.1]
    have hbx0 : 0 ≤ 2 * ρ - x := by linarith [hx.2]
    have hxa1 : x - ρ ≤ ρ := by linarith [hx.2]
    have hbx1 : 2 * ρ - x ≤ ρ := by linarith [hx.1]
    have hd : bumpDeriv ρ (2 * ρ) x =
        2 * (x - ρ) * (2 * ρ - x) * ((2 * ρ - x) - (x - ρ)) := by
      simp only [bumpDeriv, posSq, posSqDeriv, max_eq_right hxa0, max_eq_right hbx0]
      ring
    have habs_diff : |(2 * ρ - x) - (x - ρ)| ≤ ρ := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have hprod_le : (x - ρ) * (2 * ρ - x) ≤ ρ ^ 2 := by nlinarith
    have hd_sq : bumpDeriv ρ (2 * ρ) x ^ 2 ≤ 4 * ρ ^ 6 := by
      rw [hd]
      have h1 : ((2 * ρ - x) - (x - ρ)) ^ 2 ≤ ρ ^ 2 := by
        nlinarith [sq_abs ((2 * ρ - x) - (x - ρ)), habs_diff]
      have h2 : (2 * (x - ρ) * (2 * ρ - x)) ^ 2 ≤ (2 * ρ ^ 2) ^ 2 := by
        nlinarith [mul_nonneg hxa0 hbx0]
      nlinarith
    have hx_sq : x ^ 2 ≤ 4 * ρ ^ 2 := by nlinarith [hx.1, hx.2]
    nlinarith [sq_nonneg (bumpDeriv ρ (2 * ρ) x)]
  have heval : ∫ _ in Ioo ρ (2 * ρ), (16 * ρ ^ 8) = 16 * ρ ^ 9 := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, smul_eq_mul,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  linarith

lemma bump_scale_ratio {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : 2 * ρ ≤ 1) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * bumpDeriv ρ (2 * ρ) x ^ 2 ≤
      2097152 * ∫ x in Ioo (0 : ℝ) 1, bump ρ (2 * ρ) x ^ 2 := by
  have h1 := bump_scale_lower hρ0 hρ1
  have h2 := bump_scale_upper hρ0 hρ1
  linarith

noncomputable def rho (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 3)

noncomputable def rA (k : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ (k + 1)

noncomputable def rB (k : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ (k + 2)

lemma rho_pos (k : ℕ) : 0 < rho k := by
  unfold rho
  positivity

lemma two_rho_le_half (k : ℕ) : 2 * rho k ≤ 1 / 2 := by
  unfold rho
  have h1 : (1 / 2 : ℝ) ^ (k + 3) ≤ (1 / 2 : ℝ) ^ 3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

lemma rA_lt_rB (k : ℕ) : rA k < rB k := by
  unfold rA rB
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
  have hpow : (1 / 2 : ℝ) ^ (k + 1) = 2 * (1 / 2 : ℝ) ^ (k + 2) := by
    rw [pow_succ]
    ring
  linarith

lemma half_le_rA (k : ℕ) : 1 / 2 ≤ rA k := by
  unfold rA
  have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

lemma rB_lt_one (k : ℕ) : rB k < 1 := by
  unfold rB
  have : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
  linarith

lemma disjoint_L_R (k m : ℕ) : Disjoint (Ioo (rho k) (2 * rho k)) (Ioo (rA m) (rB m)) := by
  rw [Set.disjoint_left]
  intro x hxk hxm
  linarith [hxk.2, two_rho_le_half k, half_le_rA m, hxm.1]

lemma disjoint_L_L {k m : ℕ} (hkm : k ≠ m) :
    Disjoint (Ioo (rho k) (2 * rho k)) (Ioo (rho m) (2 * rho m)) := by
  wlog hlt : k < m generalizing k m
  · exact (this hkm.symm (lt_of_le_of_ne (not_lt.mp hlt) hkm.symm)).symm
  rw [Set.disjoint_left]
  intro x hxk hxm
  have hpow : (1 / 2 : ℝ) ^ (m + 3) ≤ (1 / 2 : ℝ) ^ (k + 4) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hk4 : (1 / 2 : ℝ) ^ (k + 4) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 3) := by
    rw [pow_succ]
    ring
  have h2 : 2 * rho m ≤ rho k := by
    unfold rho
    linarith
  linarith [hxk.1, hxm.2]

lemma disjoint_R_R {k m : ℕ} (hkm : k ≠ m) :
    Disjoint (Ioo (rA k) (rB k)) (Ioo (rA m) (rB m)) := by
  wlog hlt : k < m generalizing k m
  · exact (this hkm.symm (lt_of_le_of_ne (not_lt.mp hlt) hkm.symm)).symm
  rw [Set.disjoint_left]
  intro x hxk hxm
  have hpow : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (k + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : rB k ≤ rA m := by
    unfold rA rB
    linarith
  linarith [hxk.2, hxm.1]

noncomputable def eta (k : ℕ) : ℝ → ℝ := bump (rho k) (2 * rho k)

noncomputable def etaDeriv (k : ℕ) : ℝ → ℝ := bumpDeriv (rho k) (2 * rho k)

noncomputable def psi (k : ℕ) : ℝ → ℝ := bump (rA k) (rB k)

noncomputable def psiDeriv (k : ℕ) : ℝ → ℝ := bumpDeriv (rA k) (rB k)

noncomputable def rightEnergy (k : ℕ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * psiDeriv k x ^ 2

noncomputable def leftMass (k : ℕ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, eta k x ^ 2

lemma leftMass_pos (k : ℕ) : 0 < leftMass k := by
  have h1 := bump_scale_lower (rho_pos k) (by linarith [two_rho_le_half k])
  have h2 : 0 < rho k ^ 9 / 131072 := by
    have := rho_pos k
    positivity
  exact lt_of_lt_of_le h2 h1

lemma rightEnergy_nonneg (k : ℕ) : 0 ≤ rightEnergy k := by
  unfold rightEnergy
  exact setIntegral_nonneg measurableSet_Ioo fun x _ => by positivity

noncomputable def scaleM (k : ℕ) : ℝ := rightEnergy k / leftMass k + 1

lemma scaleM_ge_one (k : ℕ) : 1 ≤ scaleM k := by
  unfold scaleM
  have h1 : 0 ≤ rightEnergy k / leftMass k :=
    div_nonneg (rightEnergy_nonneg k) (leftMass_pos k).le
  linarith

noncomputable def basisU (k : ℕ) (x : ℝ) : ℝ := psi k x + scaleM k * eta k x

noncomputable def basisV (k : ℕ) (x : ℝ) : ℝ := psiDeriv k x + scaleM k * etaDeriv k x

lemma hasDerivAt_basisU (k : ℕ) (x : ℝ) : HasDerivAt (basisU k) (basisV k x) x := by
  unfold basisU basisV psi eta psiDeriv etaDeriv
  exact (hasDerivAt_bump (rA k) (rB k) x).add
    ((hasDerivAt_bump (rho k) (2 * rho k) x).const_mul (scaleM k))

lemma continuous_basisV (k : ℕ) : Continuous (basisV k) := by
  unfold basisV psiDeriv etaDeriv
  exact (continuous_bumpDeriv _ _).add (continuous_const.mul (continuous_bumpDeriv _ _))

lemma psi_mul_eta (k m : ℕ) (x : ℝ) : psi k x * eta m x = 0 := by
  by_cases h : x ∈ Ioo (rA k) (rB k)
  · have hnot : x ∉ Ioo (rho m) (2 * rho m) :=
      Set.disjoint_right.mp (disjoint_L_R m k) h
    simp [eta, bump_eq_zero_of_not_mem hnot]
  · simp [psi, bump_eq_zero_of_not_mem h]

lemma psiDeriv_mul_etaDeriv (k m : ℕ) (x : ℝ) : psiDeriv k x * etaDeriv m x = 0 := by
  by_cases h : x ∈ Ioo (rA k) (rB k)
  · have hnot : x ∉ Ioo (rho m) (2 * rho m) :=
      Set.disjoint_right.mp (disjoint_L_R m k) h
    simp [etaDeriv, bumpDeriv_eq_zero_of_not_mem hnot]
  · simp [psiDeriv, bumpDeriv_eq_zero_of_not_mem h]

lemma basisU_mul_eq_zero {k m : ℕ} (hkm : k ≠ m) (x : ℝ) :
    basisU k x * basisU m x = 0 := by
  have hpp : psi k x * psi m x = 0 := by
    by_cases h : x ∈ Ioo (rA k) (rB k)
    · have hnot : x ∉ Ioo (rA m) (rB m) := Set.disjoint_left.mp (disjoint_R_R hkm) h
      simp [psi, bump_eq_zero_of_not_mem hnot]
    · simp [psi, bump_eq_zero_of_not_mem h]
  have hee : eta k x * eta m x = 0 := by
    by_cases h : x ∈ Ioo (rho k) (2 * rho k)
    · have hnot : x ∉ Ioo (rho m) (2 * rho m) := Set.disjoint_left.mp (disjoint_L_L hkm) h
      simp [eta, bump_eq_zero_of_not_mem hnot]
    · simp [eta, bump_eq_zero_of_not_mem h]
  have hpe1 := psi_mul_eta k m x
  have hpe2 := psi_mul_eta m k x
  unfold basisU
  calc
    (psi k x + scaleM k * eta k x) * (psi m x + scaleM m * eta m x)
      = psi k x * psi m x + scaleM m * (psi k x * eta m x) +
        scaleM k * (psi m x * eta k x) + scaleM k * scaleM m * (eta k x * eta m x) := by ring
    _ = 0 := by rw [hpp, hpe1, hpe2, hee]; ring

lemma basisV_mul_eq_zero {k m : ℕ} (hkm : k ≠ m) (x : ℝ) :
    basisV k x * basisV m x = 0 := by
  have hpp : psiDeriv k x * psiDeriv m x = 0 := by
    by_cases h : x ∈ Ioo (rA k) (rB k)
    · have hnot : x ∉ Ioo (rA m) (rB m) := Set.disjoint_left.mp (disjoint_R_R hkm) h
      simp [psiDeriv, bumpDeriv_eq_zero_of_not_mem hnot]
    · simp [psiDeriv, bumpDeriv_eq_zero_of_not_mem h]
  have hee : etaDeriv k x * etaDeriv m x = 0 := by
    by_cases h : x ∈ Ioo (rho k) (2 * rho k)
    · have hnot : x ∉ Ioo (rho m) (2 * rho m) := Set.disjoint_left.mp (disjoint_L_L hkm) h
      simp [etaDeriv, bumpDeriv_eq_zero_of_not_mem hnot]
    · simp [etaDeriv, bumpDeriv_eq_zero_of_not_mem h]
  have hpe1 := psiDeriv_mul_etaDeriv k m x
  have hpe2 := psiDeriv_mul_etaDeriv m k x
  unfold basisV
  calc
    (psiDeriv k x + scaleM k * etaDeriv k x) * (psiDeriv m x + scaleM m * etaDeriv m x)
      = psiDeriv k x * psiDeriv m x + scaleM m * (psiDeriv k x * etaDeriv m x) +
        scaleM k * (psiDeriv m x * etaDeriv k x) +
        scaleM k * scaleM m * (etaDeriv k x * etaDeriv m x) := by ring
    _ = 0 := by rw [hpp, hpe1, hpe2, hee]; ring

lemma basis_energy_bound (k : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * basisV k x ^ 2 ≤
      3000000 * ∫ x in Ioo (0 : ℝ) 1, basisU k x ^ 2 := by
  have hVsq : ∀ x, x ^ 2 * basisV k x ^ 2 =
      x ^ 2 * psiDeriv k x ^ 2 + scaleM k ^ 2 * (x ^ 2 * etaDeriv k x ^ 2) := by
    intro x
    have hpe := psiDeriv_mul_etaDeriv k k x
    unfold basisV
    calc
      x ^ 2 * (psiDeriv k x + scaleM k * etaDeriv k x) ^ 2
        = x ^ 2 * psiDeriv k x ^ 2 + scaleM k ^ 2 * (x ^ 2 * etaDeriv k x ^ 2) +
          2 * x ^ 2 * scaleM k * (psiDeriv k x * etaDeriv k x) := by ring
      _ = x ^ 2 * psiDeriv k x ^ 2 + scaleM k ^ 2 * (x ^ 2 * etaDeriv k x ^ 2) := by
        rw [hpe]; ring
  have hUsq : ∀ x, basisU k x ^ 2 = psi k x ^ 2 + scaleM k ^ 2 * eta k x ^ 2 := by
    intro x
    have hpe := psi_mul_eta k k x
    unfold basisU
    calc
      (psi k x + scaleM k * eta k x) ^ 2
        = psi k x ^ 2 + scaleM k ^ 2 * eta k x ^ 2 + 2 * scaleM k * (psi k x * eta k x) := by ring
      _ = psi k x ^ 2 + scaleM k ^ 2 * eta k x ^ 2 := by rw [hpe]; ring
  have hint1 : IntegrableOn (fun x => x ^ 2 * psiDeriv k x ^ 2) (Ioo (0 : ℝ) 1) := by
    have hc : Continuous (fun x : ℝ => x ^ 2 * psiDeriv k x ^ 2) := by
      have := continuous_bumpDeriv (rA k) (rB k)
      unfold psiDeriv; fun_prop
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint2 : IntegrableOn (fun x => scaleM k ^ 2 * (x ^ 2 * etaDeriv k x ^ 2)) (Ioo (0 : ℝ) 1) := by
    have hc : Continuous (fun x : ℝ => scaleM k ^ 2 * (x ^ 2 * etaDeriv k x ^ 2)) := by
      have := continuous_bumpDeriv (rho k) (2 * rho k)
      unfold etaDeriv; fun_prop
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint3 : IntegrableOn (fun x => psi k x ^ 2) (Ioo (0 : ℝ) 1) := by
    have hc : Continuous (fun x : ℝ => psi k x ^ 2) := by
      have := continuous_bump (rA k) (rB k)
      unfold psi; fun_prop
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint4 : IntegrableOn (fun x => scaleM k ^ 2 * eta k x ^ 2) (Ioo (0 : ℝ) 1) := by
    have hc : Continuous (fun x : ℝ => scaleM k ^ 2 * eta k x ^ 2) := by
      have := continuous_bump (rho k) (2 * rho k)
      unfold eta; fun_prop
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hLHS :
      ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * basisV k x ^ 2 =
      rightEnergy k + scaleM k ^ 2 * ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * etaDeriv k x ^ 2 := by
    simp_rw [hVsq]
    rw [integral_add hint1 hint2, integral_const_mul]
    rfl
  have hRHS :
      ∫ x in Ioo (0 : ℝ) 1, basisU k x ^ 2 =
      (∫ x in Ioo (0 : ℝ) 1, psi k x ^ 2) + scaleM k ^ 2 * leftMass k := by
    simp_rw [hUsq]
    rw [integral_add hint3 hint4, integral_const_mul]
    rfl
  rw [hLHS, hRHS]
  have hpsi_nonneg : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, psi k x ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun x _ => sq_nonneg _
  have hratio : ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * etaDeriv k x ^ 2 ≤ 2097152 * leftMass k :=
    bump_scale_ratio (rho_pos k) (by linarith [two_rho_le_half k])
  have hM1 : 1 ≤ scaleM k := scaleM_ge_one k
  have hMsq : scaleM k ≤ scaleM k ^ 2 := by nlinarith
  have hright : rightEnergy k ≤ scaleM k ^ 2 * leftMass k := by
    have hpos := leftMass_pos k
    have hdiv : rightEnergy k / leftMass k ≤ scaleM k := by unfold scaleM; linarith
    have hmul : rightEnergy k ≤ scaleM k * leftMass k := (div_le_iff₀ hpos).mp hdiv
    nlinarith
  have hscale_bound :
      scaleM k ^ 2 * ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * etaDeriv k x ^ 2 ≤
      scaleM k ^ 2 * (2097152 * leftMass k) :=
    mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
  have hmass_nonneg : 0 ≤ scaleM k ^ 2 * leftMass k :=
    mul_nonneg (sq_nonneg _) (leftMass_pos k).le
  linarith

lemma sq_sum_of_pairwise_mul_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j = 0) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i]
  · ring
  · intro j hj hji
    exact h i hi j hj hji.symm
  · intro hi'
    exact absurd hi hi'

noncomputable def W : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range basisU)

lemma W_spec :
    ∀ u ∈ W, ∃ v, OMA.S_mo_457282.InH u v ∧
      ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * v x ^ 2 ≤ 3000000 * ∫ x in Ioo (0 : ℝ) 1, u x ^ 2 := by
  intro u hu
  rw [W, Finsupp.mem_span_range_iff_exists_finsupp] at hu
  rcases hu with ⟨c, rfl⟩
  let v : ℝ → ℝ := fun x => ∑ k ∈ c.support, c k * basisV k x
  have hufun : (c.sum fun k a => a • basisU k) = fun x => ∑ k ∈ c.support, c k * basisU k x := by
    ext x
    simp [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hufun]
  refine ⟨v, ?_, ?_⟩
  · refine inH_of_hasDerivAt ?_ ?_
    · intro x
      have hd : HasDerivAt (fun t => ∑ k ∈ c.support, c k * basisU k t)
          (∑ k ∈ c.support, c k * basisV k x) x := by
        simpa using HasDerivAt.fun_sum (u := c.support) fun k _ =>
          (hasDerivAt_basisU k x).const_mul (c k)
      exact hd
    · unfold v
      exact continuous_finsetSum c.support fun k _ =>
        continuous_const.mul (continuous_basisV k)
  · have hVsq : ∀ x, x ^ 2 * v x ^ 2 = ∑ k ∈ c.support, c k ^ 2 * (x ^ 2 * basisV k x ^ 2) := by
      intro x
      unfold v
      rw [sq_sum_of_pairwise_mul_zero c.support (fun k => c k * basisV k x)]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      · intro i _ j _ hij
        calc
          (c i * basisV i x) * (c j * basisV j x)
            = c i * c j * (basisV i x * basisV j x) := by ring
          _ = 0 := by rw [basisV_mul_eq_zero hij x]; ring
    have hUsq : ∀ x, (∑ k ∈ c.support, c k * basisU k x) ^ 2 =
        ∑ k ∈ c.support, c k ^ 2 * basisU k x ^ 2 := by
      intro x
      rw [sq_sum_of_pairwise_mul_zero c.support (fun k => c k * basisU k x)]
      · refine Finset.sum_congr rfl fun k _ => ?_
        ring
      · intro i _ j _ hij
        calc
          (c i * basisU i x) * (c j * basisU j x)
            = c i * c j * (basisU i x * basisU j x) := by ring
          _ = 0 := by rw [basisU_mul_eq_zero hij x]; ring
    simp_rw [hVsq, hUsq]
    rw [integral_finsetSum c.support, integral_finsetSum c.support, Finset.mul_sum]
    · refine Finset.sum_le_sum fun k _ => ?_
      rw [integral_const_mul, integral_const_mul]
      have hb := basis_energy_bound k
      nlinarith [sq_nonneg (c k)]
    · intro k _
      have hc : Continuous (fun x : ℝ => c k ^ 2 * basisU k x ^ 2) := by
        have hbu : Continuous (basisU k) :=
          continuous_iff_continuousAt.mpr fun x => (hasDerivAt_basisU k x).continuousAt
        fun_prop
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · intro k _
      have hc : Continuous (fun x : ℝ => c k ^ 2 * (x ^ 2 * basisV k x ^ 2)) := by
        have hbv : Continuous (basisV k) := continuous_basisV k
        fun_prop
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma basisU_on_R (k m : ℕ) {x : ℝ} (hx : x ∈ Ioo (rA m) (rB m)) :
    basisU k x = if k = m then psi m x else 0 := by
  have heta : eta k x = 0 := by
    have hnot : x ∉ Ioo (rho k) (2 * rho k) := Set.disjoint_right.mp (disjoint_L_R k m) hx
    exact bump_eq_zero_of_not_mem hnot
  unfold basisU
  rw [heta, mul_zero, add_zero]
  by_cases hkm : k = m
  · subst hkm
    simp
  · simp only [hkm, ↓reduceIte]
    have hnot : x ∉ Ioo (rA k) (rB k) := Set.disjoint_right.mp (disjoint_R_R hkm) hx
    exact bump_eq_zero_of_not_mem hnot

end MO457282

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457282.main) := by
  intro hmain
  have hN := hmain (3000000 : ℝ) (by norm_num) MO457282.W MO457282.W_spec
    (1 / 2 : ℝ) (by norm_num)
  rcases hN with ⟨N, hfin⟩
  let f : Fin (N + 1) → ℝ → ℝ := fun i => MO457282.basisU i.val
  have hfW : ∀ i, f i ∈ MO457282.W := fun i =>
    Submodule.subset_span ⟨i.val, rfl⟩
  rcases hfin f hfW with ⟨c, hc0, hae⟩
  have hex : ∃ j : Fin (N + 1), c j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc0 (funext hall)
  rcases hex with ⟨j, hcj⟩
  have hRsub : Ioo (MO457282.rA j.val) (MO457282.rB j.val) ⊆ Ioo (1 / 2 : ℝ) 1 := by
    intro x hx
    exact ⟨lt_of_le_of_lt (MO457282.half_le_rA j.val) hx.1,
      lt_trans hx.2 (MO457282.rB_lt_one j.val)⟩
  have hvol_pos : (0 : ENNReal) < volume (Ioo (MO457282.rA j.val) (MO457282.rB j.val)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (MO457282.rA_lt_rB j.val))
  have hae_R : ∀ᵐ x ∂(volume.restrict (Ioo (MO457282.rA j.val) (MO457282.rB j.val))),
      ∑ i : Fin (N + 1), c i * f i x = 0 :=
    ae_mono (Measure.restrict_mono hRsub le_rfl) hae
  have hae_ne : ∀ᵐ x ∂(volume.restrict (Ioo (MO457282.rA j.val) (MO457282.rB j.val))),
      ∑ i : Fin (N + 1), c i * f i x ≠ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hsum : ∑ i : Fin (N + 1), c i * f i x = c j * MO457282.psi j.val x := by
      rw [Finset.sum_eq_single j]
      · simp only [f, MO457282.basisU_on_R j.val j.val hx, ↓reduceIte]
      · intro i _ hij
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp only [f, MO457282.basisU_on_R i.val j.val hx, hne, ↓reduceIte, mul_zero]
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'
    rw [hsum]
    exact mul_ne_zero hcj (MO457282.bump_pos_of_mem hx).ne'
  have hfalse : ∀ᵐ _ ∂(volume.restrict (Ioo (MO457282.rA j.val) (MO457282.rB j.val))), False := by
    filter_upwards [hae_R, hae_ne] with x h1 h2
    exact h2 h1
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
  exact hvol_pos.ne' hfalse
