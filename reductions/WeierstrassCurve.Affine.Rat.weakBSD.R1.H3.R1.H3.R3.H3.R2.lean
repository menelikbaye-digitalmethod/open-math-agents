import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3
import Mathlib

/-!
Sample the Hecke L-function at 1 + 2^(-n). If its first nonzero derivative
at 1 has index a, multiplying its sampled norm by 2^(an) gives a positive
finite limit. The coefficient at one of the elliptic L-series proves that
such an index exists for every matched form.

The hypotheses compare these sampled values to finite arithmetic counts.
An upper bound eventually holds, and a positive lower bound occurs on an
unbounded subsequence. The proof transfers both bounds to a single natural
constant for the size comparison in the parent. The hypotheses contain no
unknown Taylor order, derivative or rank.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2


-- Euler-factor multiplicativity argument from reduction PR 116964.
lemma localEulerFactor_isMultiplicative (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  have hconst : (W.localPowerSeries R).constantCoeff = 1 := by
    simp [WeierstrassCurve.localPowerSeries]
  by_cases hfin : Finite (IsLocalRing.ResidueField R)
  · have : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card (IsLocalRing.ResidueField R)
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _ hconst
  · have hinf : Infinite (IsLocalRing.ResidueField R) := not_finite_iff_infinite.mp hfin
    have hzero : Nat.card (IsLocalRing.ResidueField R) = 0 := Nat.card_eq_zero_of_infinite
    rw [hzero]
    have h1 : ArithmeticFunction.ofPowerSeries 0 (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, hconst]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

/-- The formal L-function of any Weierstrass curve over a number field is multiplicative,
and in particular has leading coefficient `W.LFunction 1 = 1`. -/
lemma LFunction_apply_one {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction 1 = 1 := by
  have hmul : W.LFunction.IsMultiplicative := by
    unfold WeierstrassCurve.LFunction
    exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun p ↦
      localEulerFactor_isMultiplicative (p.adicCompletionIntegers K)
        (W.baseChange (p.adicCompletion K))
  exact hmul.1

open Filter in
theorem cuspL_nonzero_of_first (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (h₁ : (UpperHalfPlane.qExpansion 1 f).coeff 1 ≠ 0) :
    ModularForm.L (two_pos : (0 : ℤ) < 2) f ≠ 0 := by
  let c : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
  have hs (s : ℂ) (hs : 2 < s.re) :
      HasSum (LSeries.term c s) (ModularForm.L (two_pos : (0 : ℤ) < 2) f s) := by
    have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := s) (by push_cast; linarith)
    rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at h
    simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    convert h using 1
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0]
    · rw [LSeries.term_of_ne_zero hn.ne']
  intro hzero
  have hs3 : LSeriesSummable c (3 : ℂ) := (hs 3 (by norm_num)).summable
  have hlt : LSeries.abscissaOfAbsConv c < ⊤ :=
    lt_of_le_of_lt hs3.abscissaOfAbsConv_le (EReal.coe_lt_top _)
  have hev : (fun x : ℝ ↦ LSeries c x) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    change LSeries c x = 0
    rw [show LSeries c x = ModularForm.L (two_pos : (0 : ℤ) < 2) f x from
      (hs x (by simpa using hx)).tsum_eq, hzero]
    rfl
  exact h₁ (((LSeries_eventually_eq_zero_iff'.mp hev).resolve_right hlt.ne) 1 one_ne_zero)

private theorem first_nonzero_derivative {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) :
    ∃ a : ℕ, (∀ j : ℕ, j < a → iteratedDeriv j f 1 = 0) ∧ iteratedDeriv a f 1 ≠ 0 := by
  have hfin : analyticOrderAt f 1 ≠ ⊤ :=
    fun h ↦ hne ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 1 hf.analyticAt).mp h)
  exact ⟨analyticOrderNatAt f 1,
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf.analyticAt 1)).mp
      (Nat.cast_analyticOrderNatAt hfin).symm⟩




open Filter
open scoped Topology

private theorem dyadic_leading_value {L : ℂ → ℂ} (hL : AnalyticAt ℂ L 1) {a : ℕ}
    (hvan : ∀ j : ℕ, j < a → iteratedDeriv j L 1 = 0) (hne : iteratedDeriv a L 1 ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ Tendsto (fun n : ℕ ↦
      (2 : ℝ) ^ (a * n) * ‖L (1 + (((1/2 : ℝ)^n : ℝ) : ℂ))‖) atTop (𝓝 k) := by
  have hord := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hL).mpr ⟨hvan, hne⟩
  obtain ⟨g, hg, hg0, hfac⟩ := hL.analyticOrderAt_eq_natCast.mp hord
  refine ⟨‖g 1‖, norm_pos_iff.mpr hg0, ?_⟩
  have ht : Tendsto (fun n : ℕ ↦ (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hz : Tendsto (fun n : ℕ ↦ 1 + (((1/2 : ℝ)^n : ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp ht).const_add (1 : ℂ)
  apply (hg.continuousAt.tendsto.comp hz).norm.congr'
  filter_upwards [hz.eventually hfac] with n hn
  change ‖g _‖ = _
  rw [hn]
  simp only [add_sub_cancel_left, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs]
  rw [← mul_assoc, ← pow_mul, Nat.mul_comm n a, ← mul_pow]
  norm_num



theorem window_pointwise {X Y T C : ℕ} {v k U δ : ℝ}
    (hk : 0 < k) (hδ : 0 < δ)
    (hCU : U ≤ (C : ℝ) * (k / 2)) (hCδ : 2 * k ≤ (C : ℝ) * δ)
    (hlo : k / 2 ≤ (T : ℝ) * v) (hhi : (T : ℝ) * v ≤ 2 * k)
    (hU : (X : ℝ) * v ≤ U * (Y : ℝ)) (hd : δ * (Y : ℝ) ≤ (X : ℝ) * v) :
    X ≤ C * (T * Y) ∧ T * Y ≤ C * X := by
  have hv : 0 < v := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) T) h
    linarith
  have h₁ : (X : ℝ) ≤ (C : ℝ) * ((T : ℝ) * Y) := by
    apply le_of_mul_le_mul_right _ hv
    calc
      (X : ℝ) * v ≤ U * (Y : ℝ) := hU
      _ ≤ ((C : ℝ) * (k/2)) * Y := mul_le_mul_of_nonneg_right hCU (by positivity)
      _ ≤ ((C : ℝ) * ((T : ℝ) * v)) * Y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo (by positivity)) (by positivity)
      _ = ((C : ℝ) * ((T : ℝ) * Y)) * v := by ring
  have h₂ : (T : ℝ) * Y ≤ (C : ℝ) * X := by
    apply le_of_mul_le_mul_left _ hδ
    calc
      δ * ((T : ℝ) * Y) = (T : ℝ) * (δ * Y) := by ring
      _ ≤ (T : ℝ) * ((X : ℝ) * v) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = ((T : ℝ) * v) * X := by ring
      _ ≤ (2*k) * (X : ℝ) := mul_le_mul_of_nonneg_right hhi (by positivity)
      _ ≤ ((C : ℝ) * δ) * X := mul_le_mul_of_nonneg_right hCδ (by positivity)
      _ = δ * ((C : ℝ) * X) := by ring
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩


theorem dyadic_window_from_analytic_comparison
    {X Y : ℕ → ℕ} {v : ℕ → ℝ} {a : ℕ} {k U δ : ℝ}
    (hk : 0 < k) (hδ : 0 < δ)
    (hv : Tendsto (fun n ↦ (2 : ℝ)^(a*n) * v n) atTop (𝓝 k))
    (hu : ∀ᶠ n in atTop, (X n : ℝ)*v n ≤ U*(Y n : ℝ))
    (hd : ∃ᶠ n in atTop, δ*(Y n : ℝ) ≤ (X n : ℝ)*v n) :
    ∃ C : ℕ, ∀ K : ℕ, ∃ n ≥ K,
      X n ≤ C*(2^(a*n)*Y n) ∧ 2^(a*n)*Y n ≤ C*X n := by
  obtain ⟨C, hC⟩ := exists_nat_ge (max (U / (k/2)) (2*k / δ))
  have hCU : U ≤ (C : ℝ) * (k/2) :=
    (div_le_iff₀ (by positivity)).1 ((le_max_left _ _).trans hC)
  have hCd : 2*k ≤ (C : ℝ)*δ :=
    (div_le_iff₀ hδ).1 ((le_max_right _ _).trans hC)
  have hlo := hv.eventually (eventually_gt_nhds (show k/2 < k by linarith))
  have hhi := hv.eventually (eventually_lt_nhds (show k < 2*k by linarith))
  refine ⟨C, frequently_atTop.1 ?_⟩
  apply (hd.and_eventually (hu.and (hlo.and hhi))).mono
  rintro n ⟨hδn, hun, hln, hhn⟩
  have hlo' : k/2 ≤ ((2^(a*n) : ℕ) : ℝ) * v n := by
    push_cast
    exact hln.le
  have hhi' : ((2^(a*n) : ℕ) : ℝ) * v n ≤ 2*k := by
    push_cast
    exact hhn.le
  exact window_pointwise hk hδ hCU hCd hlo' hhi' hun hδn


/-- Eventual upper bound on the sampled product. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
  (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
  let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
  let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
  let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
  let L := ModularForm.L (two_pos : (0:ℤ)<2) f
  let v (n : ℕ) := ‖L (1 + (((1/2 : ℝ)^n : ℝ) : ℂ))‖
  ∃ U : ℝ, ∀ᶠ n in atTop, ((D^n * s n : ℕ) : ℝ) * v n ≤ U * ((T^n : ℕ) : ℝ)

/-- A positive lower bound on an unbounded sequence of levels. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
  (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
  let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
  let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
  let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
  let L := ModularForm.L (two_pos : (0:ℤ)<2) f
  let v (n : ℕ) := ‖L (1 + (((1/2 : ℝ)^n : ℝ) : ℂ))‖
  ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ n in atTop, δ * ((T^n : ℕ) : ℝ) ≤ ((D^n * s n : ℕ) : ℝ) * v n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3.H3 := by
  intro upper lower E hE N hN f hc
  let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
  let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
  let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
  let L := ModularForm.L (two_pos : (0:ℤ)<2) f
  let v (n : ℕ) := ‖L (1 + (((1/2 : ℝ)^n : ℝ) : ℂ))‖
  have hdiff : Differentiable ℂ L := CuspForm.differentiable_L _ f
  have hnonzero : L ≠ 0 := by
    apply cuspL_nonzero_of_first N f
    rw [hc 1 (by decide), LFunction_apply_one]
    norm_num
  obtain ⟨a, hvan, hne⟩ := first_nonzero_derivative hdiff hnonzero
  obtain ⟨k, hk, hlimit⟩ := dyadic_leading_value (hdiff.analyticAt 1) hvan hne
  obtain ⟨U, hU⟩ := upper E N f hc
  obtain ⟨δ, hδ, hlower⟩ := lower E N f hc
  obtain ⟨C, hC⟩ := dyadic_window_from_analytic_comparison
    (X := fun n ↦ D^n * s n) (Y := fun n ↦ T^n) (v := v) hk hδ hlimit hU hlower
  refine ⟨a, hvan, hne, C, fun K ↦ ?_⟩
  obtain ⟨n, hn, hup, hlo⟩ := hC K
  refine ⟨n, hn, ?_, ?_⟩
  · simpa only [mul_pow, ← pow_mul] using hup
  · simpa only [mul_pow, ← pow_mul] using hlo

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2
