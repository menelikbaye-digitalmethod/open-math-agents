import OMAStatements.S_mo_328719
import Mathlib

/-
Disproof of the statement for https://mathoverflow.net/questions/328719 (Question 2: is
`L^p_0(μ)` reflexive for `1 < p < ∞`?).

Idea. The seminorm `|||x||| = (∫_K ⟨x*, |x|⟩^p dμ(x*))^(1/p)` is built from the functions
`x ↦ ⟨x*, |x|⟩`, each of which is an `L¹`-type (additive on the positive cone) seminorm. If `μ` is a
point mass, the exponent `p` plays no role and `L^p_0(μ)` is an abstract `L¹`-space, which is not
reflexive when it is infinite dimensional. Concretely:

1. `X = ℓ¹`, realised as `L¹` of the counting measure on `ℕ` (`X0`). It is a Banach lattice;
   the only instance not already available is the compatibility of the order with multiplication
   by non-negative scalars (`instOrderedModuleX0`).
2. `x0` is the summation functional `f ↦ ∑ f n` (the integral for the counting measure). It is
   positive and has norm at most one, so it is a point of `K = posBall X0` (`x0w_mem`), and
   `⟨x0, |f|⟩ = ‖f‖` for every `f`.
3. `μ` is the Dirac measure at `x0`. It is a probability measure, and it is regular because
   points of the Hausdorff space `K` are closed and compact (`instRegularDirac`).
4. For this `μ` the integral is the value of the integrand at `x0`, so
   `|||f||| = (‖f‖^p)^(1/p) = ‖f‖` (`tripleNorm_eq`). Hence `X0` itself, with the identity map, is
   a completion of `(i_X(X)/R, |||·|||)`: the identity realises the seminorm and has dense range.
5. `ℓ¹` is not reflexive (`not_reflexive_X0`). In a reflexive space every continuous linear
   functional `φ` attains its norm on the unit ball: by the Hahn-Banach theorem there is `g` in
   the bidual with `‖g‖ = 1` and `g φ = ‖φ‖`, and `g` is evaluation at some `f` with `‖f‖ = 1`
   (`attains_of_reflexive`). But the functional `φ0 f = ∑ c n f n` with `c n = 1 - 1/(n+2)` has
   norm at least `sup c n = 1` (test it on the unit vectors `e n`), while
   `‖f‖ - φ0 f = ∑ (|f n| - c n f n) ≥ ∑ (1 - c n) |f n| > 0` for `f ≠ 0`. So `φ0 f = ‖φ0‖ ≥ 1`
   with `‖f‖ ≤ 1` forces `f = 0`, which gives `0 = ‖φ0‖ ≥ 1`, a contradiction.

The statement is applied with `p = 2`, `E = X0` and `j` the identity; it would give that `ℓ¹` is
reflexive.
-/
namespace OMA.P_mo_328719

open MeasureTheory OMA.S_mo_328719

/-- The Banach lattice of the counterexample: `ℓ¹`, as `L¹` of the counting measure on `ℕ`. -/
abbrev X0 : Type := Lp ℝ 1 (Measure.count : Measure ℕ)

/-- Multiplication by non-negative scalars is monotone on `L¹`. -/
instance instOrderedModuleX0 : IsOrderedModule ℝ X0 where
  smul_le_smul_of_nonneg_left := by
    intro a ha f g hfg
    rw [← Lp.coeFn_le] at hfg ⊢
    filter_upwards [hfg, Lp.coeFn_smul a f, Lp.coeFn_smul a g] with n h1 h2 h3
    rw [h2, h3]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left h1 ha
  smul_le_smul_of_nonneg_right := by
    intro f hf a b hab
    rw [← Lp.coeFn_le]
    have hf' := (Lp.coeFn_nonneg f).2 hf
    filter_upwards [hf', Lp.coeFn_smul a f, Lp.coeFn_smul b f] with n h1 h2 h3
    rw [h2, h3]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hab (by simpa using h1)

/-- The summation functional `f ↦ ∑ f n`, as an element of the weak-* dual. -/
noncomputable def x0w : WeakDual ℝ X0 :=
  WeakDual.toStrongDual.symm (L1.integralCLM : X0 →L[ℝ] ℝ)

theorem x0w_apply (f : X0) : x0w f = ∫ n, f n ∂(Measure.count : Measure ℕ) := by
  have h1 : x0w f = (L1.integralCLM : X0 →L[ℝ] ℝ) f := rfl
  rw [h1, ← L1.integral_eq_integral f, L1.integral_def]

theorem x0w_mem : x0w ∈ posBall X0 := by
  refine ⟨?_, ?_⟩
  · have h : WeakDual.toStrongDual x0w = (L1.integralCLM : X0 →L[ℝ] ℝ) :=
      LinearEquiv.apply_symm_apply _ _
    rw [h]
    exact L1.norm_Integral_le_one
  · intro f hf
    rw [x0w_apply]
    exact integral_nonneg_of_ae ((Lp.coeFn_nonneg f).2 hf)

/-- The point of `K` at which the Dirac measure sits. -/
noncomputable def x0 : posBall X0 := ⟨x0w, x0w_mem⟩

/-- A Dirac measure on `K` is a regular Borel measure. -/
instance instRegularDirac : (Measure.dirac x0).Regular := by
  have : (Measure.dirac x0).OuterRegular := ⟨by
    intro A hA r hr
    by_cases h : x0 ∈ A
    · refine ⟨Set.univ, Set.subset_univ _, isOpen_univ, ?_⟩
      have h1 : Measure.dirac x0 A = 1 := by
        rw [Measure.dirac_apply' _ hA]; simp [h]
      rw [h1] at hr
      simpa using hr
    · refine ⟨{x0}ᶜ, fun y hy hy' => h (by rw [← Set.mem_singleton_iff.1 hy']; exact hy),
        isOpen_compl_singleton, ?_⟩
      have h1 : Measure.dirac x0 ({x0}ᶜ : Set (posBall X0)) = 0 := by
        rw [Measure.dirac_apply' _ (MeasurableSet.singleton x0).compl]; simp
      rw [h1]
      exact lt_of_le_of_lt zero_le hr⟩
  refine ⟨?_⟩
  intro U hU r hr
  by_cases h : x0 ∈ U
  · refine ⟨{x0}, by simpa using h, isCompact_singleton, ?_⟩
    have h1 : Measure.dirac x0 ({x0} : Set (posBall X0)) = 1 := by
      rw [Measure.dirac_apply' _ (MeasurableSet.singleton x0)]; simp
    rw [h1]
    exact lt_of_lt_of_le hr prob_le_one
  · have h1 : Measure.dirac x0 U = 0 := by
      rw [Measure.dirac_apply' _ hU.measurableSet]; simp [h]
    rw [h1] at hr
    exact absurd hr (not_lt.2 zero_le)

/-- For the Dirac measure at the summation functional, the seminorm of the question is the norm of
`ℓ¹`. -/
theorem tripleNorm_eq (x : X0) (p : ℝ) (hp : 1 < p) :
    tripleNorm X0 (Measure.dirac x0) p x = ‖x‖ := by
  unfold tripleNorm
  rw [integral_dirac]
  have h : (x0 : WeakDual ℝ X0) |x| = ‖x‖ := by
    show x0w |x| = ‖x‖
    rw [x0w_apply, L1.norm_eq_integral_norm]
    exact integral_congr_ae ((Lp.coeFn_abs x).mono fun n hn => by rw [hn]; exact (Real.norm_eq_abs _).symm)
  rw [h, one_div, Real.rpow_rpow_inv (norm_nonneg x) (by linarith)]

/-- In a reflexive space every continuous linear functional attains its norm on the unit ball. -/
theorem attains_of_reflexive {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Reflexive E) (φ : E →L[ℝ] ℝ) : ∃ f : E, ‖f‖ ≤ 1 ∧ φ f = ‖φ‖ := by
  by_cases hφ : ‖φ‖ = 0
  · exact ⟨0, by simp, by simp [hφ]⟩
  · obtain ⟨g, hg1, hg2⟩ := exists_dual_vector ℝ φ hφ
    obtain ⟨f, hf⟩ := hE g
    refine ⟨f, ?_, ?_⟩
    · have h1 : ‖NormedSpace.inclusionInDoubleDual ℝ E f‖ = ‖f‖ :=
        (NormedSpace.inclusionInDoubleDualLi ℝ).norm_map f
      rw [← h1, hf, hg1]
    · have h2 : g φ = φ f := by rw [← hf]; exact NormedSpace.dual_def ℝ E f φ
      rw [← h2, hg2]; simp

/-- The weights `c n = 1 - 1/(n+2)`: they lie in `[0, 1)` and tend to `1`. -/
noncomputable def c (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

theorem c_nonneg (n : ℕ) : 0 ≤ c n := by
  unfold c
  have h : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [sub_nonneg, div_le_one h]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem c_lt_one (n : ℕ) : c n < 1 := by
  unfold c
  have h : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have : 0 < 1 / ((n : ℝ) + 2) := by positivity
  linarith

theorem integrable_c_mul (f : X0) :
    Integrable (fun n => c n * f n) (Measure.count : Measure ℕ) := by
  refine (L1.integrable_coeFn f).bdd_mul (c := 1) (Measurable.of_discrete).aestronglyMeasurable
    (Filter.Eventually.of_forall fun n => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (c_nonneg n)]
  exact (c_lt_one n).le

/-- The functional `f ↦ ∑ c n f n` on `ℓ¹`. -/
noncomputable def φ0 : X0 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ n, c n * f n ∂(Measure.count : Measure ℕ)
      map_add' := by
        intro f g
        have h : (fun n => c n * (f + g : X0) n) =ᵐ[(Measure.count : Measure ℕ)]
            fun n => c n * f n + c n * g n := by
          filter_upwards [Lp.coeFn_add f g] with n hn
          rw [hn, Pi.add_apply, mul_add]
        rw [integral_congr_ae h, integral_add (integrable_c_mul f) (integrable_c_mul g)]
      map_smul' := by
        intro a f
        have h : (fun n => c n * (a • f : X0) n) =ᵐ[(Measure.count : Measure ℕ)]
            fun n => a * (c n * f n) := by
          filter_upwards [Lp.coeFn_smul a f] with n hn
          rw [hn, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae h, integral_const_mul]
        simp }
    1 (by
      intro f
      rw [one_mul, L1.norm_eq_integral_norm]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono (integrable_c_mul f).norm (L1.integrable_coeFn f).norm fun n => ?_
      show ‖c n * f n‖ ≤ ‖f n‖
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (c_nonneg n)]
      exact mul_le_of_le_one_left (norm_nonneg _) (c_lt_one n).le)

theorem φ0_apply (f : X0) : φ0 f = ∫ n, c n * f n ∂(Measure.count : Measure ℕ) := rfl

/-- The unit vectors of `ℓ¹`. -/
noncomputable def e (n : ℕ) : X0 :=
  indicatorConstLp 1 (MeasurableSet.singleton n) (by simp) (1 : ℝ)

theorem norm_e (n : ℕ) : ‖e n‖ = 1 := by
  unfold e
  rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  simp [Measure.real]

theorem φ0_e (n : ℕ) : φ0 (e n) = c n := by
  rw [φ0_apply]
  have h : (fun m => c m * (e n : X0) m) =ᵐ[(Measure.count : Measure ℕ)]
      ({n} : Set ℕ).indicator (fun m => c m) := by
    have h0 : ((e n : X0) : ℕ → ℝ) =ᵐ[(Measure.count : Measure ℕ)]
        ({n} : Set ℕ).indicator fun _ => (1 : ℝ) := indicatorConstLp_coeFn
    filter_upwards [h0] with m hm
    rw [hm]
    by_cases hmn : m ∈ ({n} : Set ℕ) <;> simp [hmn]
  rw [integral_congr_ae h, integral_indicator (MeasurableSet.singleton n), integral_singleton]
  simp [Measure.real]

/-- `ℓ¹` is not reflexive: the functional `φ0` has norm at least `1` but `φ0 f < ‖f‖` for every
`f ≠ 0`, so it does not attain its norm. -/
theorem not_reflexive_X0 : ¬ Reflexive X0 := by
  intro hR
  obtain ⟨f, hf1, hf2⟩ := attains_of_reflexive hR φ0
  -- the norm of `φ0` is at least `c n` for every `n`, hence at least `1`
  have hc : ∀ n, c n ≤ ‖φ0‖ := by
    intro n
    have h1 := φ0.le_opNorm (e n)
    rw [norm_e, mul_one, φ0_e, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  have hnorm : 1 ≤ ‖φ0‖ := by
    by_contra hlt'
    have hlt : ‖φ0‖ < 1 := not_le.1 hlt'
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖φ0‖))
    have hδ : 0 < 1 - ‖φ0‖ := by linarith
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : 1 / ((n : ℝ) + 2) < 1 - ‖φ0‖ := by
      rw [div_lt_iff₀ hn2]
      rw [div_lt_iff₀ hδ] at hn
      nlinarith
    have h2 := hc n
    unfold c at h2
    linarith
  -- the non-negative function `|f n| - c n * f n` has integral `‖f‖ - φ0 f ≤ 0`
  have hG0 : ∀ n, 0 ≤ |f n| - c n * f n := by
    intro n
    have h1 : c n * f n ≤ c n * |f n| := mul_le_mul_of_nonneg_left (le_abs_self _) (c_nonneg n)
    have h2 : c n * |f n| ≤ |f n| := mul_le_of_le_one_left (abs_nonneg _) (c_lt_one n).le
    linarith
  have hGint : Integrable (fun n => |f n| - c n * f n) (Measure.count : Measure ℕ) :=
    (L1.integrable_coeFn f).abs.sub (integrable_c_mul f)
  have hGeq : ∫ n, (|f n| - c n * f n) ∂(Measure.count : Measure ℕ) = ‖f‖ - φ0 f := by
    rw [integral_sub (L1.integrable_coeFn f).abs (integrable_c_mul f), φ0_apply,
      L1.norm_eq_integral_norm]
    simp only [Real.norm_eq_abs]
  have hGzero : ∫ n, (|f n| - c n * f n) ∂(Measure.count : Measure ℕ) = 0 := by
    apply le_antisymm
    · rw [hGeq, hf2]; linarith
    · exact integral_nonneg hG0
  have hae := (integral_eq_zero_iff_of_nonneg hG0 hGint).1 hGzero
  have hall : ∀ n, |f n| - c n * f n = 0 := Measure.ae_count_iff.1 hae
  -- hence `f = 0`, which contradicts `φ0 f = ‖φ0‖ ≥ 1`
  have hf0 : f = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    refine Measure.ae_count_iff.2 fun n => ?_
    have h1 := hall n
    have h2 : c n * f n ≤ c n * |f n| := mul_le_mul_of_nonneg_left (le_abs_self _) (c_nonneg n)
    have h3 : (1 - c n) * |f n| ≤ 0 := by nlinarith
    have h4 : 0 < 1 - c n := by linarith [c_lt_one n]
    have h5 : |f n| ≤ 0 := by
      by_contra h6'
      have h6 : 0 < |f n| := not_le.1 h6'
      nlinarith
    simpa using abs_nonpos_iff.1 h5
  rw [hf0, map_zero] at hf2
  linarith

end OMA.P_mo_328719

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328719.main) := by
  intro h
  have hR := h OMA.P_mo_328719.X0 (MeasureTheory.Measure.dirac OMA.P_mo_328719.x0) 2
    (by norm_num) OMA.P_mo_328719.X0 LinearMap.id
    (fun x => (OMA.P_mo_328719.tripleNorm_eq x 2 (by norm_num)).symm)
    Function.surjective_id.denseRange
  exact OMA.P_mo_328719.not_reflexive_X0 hR
