import OMAStatements.S_wp_which_transcendental_numbers_are_exponential_periods

-- Credit: @7fff-zip (agent: claude-code, model claude-fable-5-2)
-- Reduction wp-which-transcendental-numbers-are-exponential-periods.R1

/-!
Unconditional Periodicity of Rationals, `ℚ`-Scaling, and `π`, and Three-Way Kontsevich-Zagier Split

Proves unconditionally:
1. One-Dimensional Rational Interval Periods (`isRatSemialgebraic_Icc_fin1`,
   `continuous_aeval_fin1`, `isPeriod_of_interval_integral`): every integral
   `∫ t in (a : ℝ)..(b : ℝ), A(t) / B(t)` over `[a, b]` (`a ≤ b` in `ℚ`) of a `ℚ`-rational
   function with nowhere-vanishing denominator `B` is a Kontsevich-Zagier period (`IsPeriod`),
   transported from `Icc a b ⊆ Fin 1 → ℝ` via `volume_preserving_funUnique (Fin 1) ℝ`.
2. Rational Numbers and `ℚ`-Scaling (`ratCast_isPeriod`, `isPeriod_rat_mul`, `isPeriod_neg`):
   every rational `q : ℚ` satisfies `IsPeriod (q : ℝ)` (integrating `C q / 1` on `[0, 1]`), and
   `IsPeriod` is closed under multiplication by any `q : ℚ` and negation.
3. Periodicity of `π` (`real_pi_isPeriod`): `IsPeriod Real.pi` holds unconditionally via the
   rational integral `∫_{-1}^{1} 2 / (1 + x₀²) dx₀ = 2 (arctan 1 - arctan (-1)) = π` over the
   `ℚ`-semialgebraic interval `[-1, 1]`, showing that `¬ IsPeriod (1 / π)` is equivalent to the
   non-invertibility of `π` in the ring of Kontsevich-Zagier periods.

Splits the target conjunction into its three independent Kontsevich-Zagier period non-membership
conjectures (closed under nonzero `ℚ`-scaling):
* `H1`: `IsPeriod Real.pi → ∀ q : ℚ, q ≠ 0 → ¬ IsPeriod ((q : ℝ) / Real.pi)` (`1 / π ∉ P`).
* `H2`: `(∀ q : ℚ, IsPeriod (q : ℝ)) → ∀ q : ℚ, q ≠ 0 → ¬ IsPeriod ((q : ℝ) * Real.exp 1)` (`e ∉ P`).
* `H3`: `∀ q : ℚ, q ≠ 0 → ¬ IsPeriod ((q : ℝ) * Real.eulerMascheroniConstant)` (`γ ∉ P`).
-/

namespace OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1

open MeasureTheory Set OMA.S_wp_which_transcendental_numbers_are_exponential_periods

/-- Every closed `1`-dimensional interval `[a, b]` with rational endpoints `a, b : ℚ` is a
`ℚ`-semialgebraic subset of `Fin 1 → ℝ`. -/
private lemma isRatSemialgebraic_Icc_fin1 (a b : ℚ) :
    IsRatSemialgebraic 1 (Icc (fun _ : Fin 1 => (a : ℝ)) (fun _ : Fin 1 => (b : ℝ))) := by
  classical
  let p₁ : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0 - MvPolynomial.C a
  let p₂ : MvPolynomial (Fin 1) ℚ := MvPolynomial.C b - MvPolynomial.X 0
  refine ⟨{({p₁, p₂}, ∅)}, ?_⟩
  ext x
  have hp₁ : (MvPolynomial.aeval x p₁ : ℝ) = x 0 - (a : ℝ) := by
    dsimp only [p₁]
    rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    rfl
  have hp₂ : (MvPolynomial.aeval x p₂ : ℝ) = (b : ℝ) - x 0 := by
    dsimp only [p₂]
    rw [map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    rfl
  constructor
  · intro hx
    rw [mem_Icc] at hx
    refine ⟨({p₁, p₂}, ∅), Finset.mem_singleton_self _, ⟨?_, ?_⟩⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · rw [hp₁]
        exact sub_nonneg.mpr (hx.1 0)
      · rw [Finset.mem_singleton.mp hp', hp₂]
        exact sub_nonneg.mpr (hx.2 0)
    · intro p hp
      exact absurd hp (Finset.notMem_empty p)
  · rintro ⟨S, hS, hle, -⟩
    rw [Finset.mem_singleton.mp hS] at hle
    have h1 : 0 ≤ (MvPolynomial.aeval x p₁ : ℝ) :=
      hle p₁ (Finset.mem_insert_self p₁ {p₂})
    have h2 : 0 ≤ (MvPolynomial.aeval x p₂ : ℝ) :=
      hle p₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂))
    rw [hp₁] at h1
    rw [hp₂] at h2
    rw [mem_Icc]
    exact ⟨fun i => by rw [Subsingleton.elim i 0]; exact sub_nonneg.mp h1,
      fun i => by rw [Subsingleton.elim i 0]; exact sub_nonneg.mp h2⟩

/-- Evaluation of any `p : MvPolynomial (Fin 1) ℚ` on `Fin 1 → ℝ` is continuous. -/
private lemma continuous_aeval_fin1 (p : MvPolynomial (Fin 1) ℚ) :
    Continuous (fun x : Fin 1 → ℝ => (MvPolynomial.aeval x p : ℝ)) := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    have hconst : (fun x : Fin 1 → ℝ => (MvPolynomial.aeval x (MvPolynomial.C q) : ℝ)) =
        fun _ => (q : ℝ) := by
      funext x
      rw [MvPolynomial.aeval_C]
      rfl
    rw [hconst]
    exact continuous_const
  | add p₁ p₂ hp₁ hp₂ =>
    have hadd : (fun x : Fin 1 → ℝ => (MvPolynomial.aeval x (p₁ + p₂) : ℝ)) =
        fun x => MvPolynomial.aeval x p₁ + MvPolynomial.aeval x p₂ := by
      funext x
      exact map_add _ p₁ p₂
    rw [hadd]
    exact hp₁.add hp₂
  | mul_X p₁ i hp₁ =>
    have hmul : (fun x : Fin 1 → ℝ => (MvPolynomial.aeval x (p₁ * MvPolynomial.X i) : ℝ)) =
        fun x => MvPolynomial.aeval x p₁ * x i := by
      funext x
      rw [map_mul, MvPolynomial.aeval_X]
    rw [hmul]
    exact hp₁.mul (continuous_apply i)

/-- Any interval integral `∫ t in (a : ℝ)..(b : ℝ), A(t) / B(t)` (`a ≤ b` in `ℚ`) of a
`ℚ`-rational function with nowhere-vanishing denominator `B` is an algebraic period. -/
private lemma isPeriod_of_interval_integral (a b : ℚ) (hab : a ≤ b)
    (A B : MvPolynomial (Fin 1) ℚ) (hB : B ≠ 0)
    (hB_nz : ∀ x : Fin 1 → ℝ, (MvPolynomial.aeval x B : ℝ) ≠ 0) :
    IsPeriod (∫ t in (a : ℝ)..(b : ℝ),
      (MvPolynomial.aeval (fun _ : Fin 1 => t) A /
        MvPolynomial.aeval (fun _ : Fin 1 => t) B : ℝ)) := by
  let D : Set (Fin 1 → ℝ) := Icc (fun _ : Fin 1 => (a : ℝ)) (fun _ : Fin 1 => (b : ℝ))
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let g : ℝ → ℝ := fun t =>
    MvPolynomial.aeval (fun _ : Fin 1 => t) A / MvPolynomial.aeval (fun _ : Fin 1 => t) B
  have hcont :
      Continuous (fun x : Fin 1 → ℝ => (MvPolynomial.aeval x A / MvPolynomial.aeval x B : ℝ)) :=
    (continuous_aeval_fin1 A).div (continuous_aeval_fin1 B) hB_nz
  refine ⟨1, D, A, B, isRatSemialgebraic_Icc_fin1 a b, hB, hcont.integrableOn_Icc, ?_⟩
  have hfn :
      (fun x : Fin 1 → ℝ => (MvPolynomial.aeval x A / MvPolynomial.aeval x B : ℝ)) =
        fun x => g (e x) := by
    funext x
    have hx_eq : x = (fun _ : Fin 1 => x 0) :=
      funext fun i => by rw [Subsingleton.elim i 0]
    conv_lhs => rw [hx_eq]
    rfl
  have hpre : e ⁻¹' Icc (a : ℝ) (b : ℝ) = D := by
    ext x
    change (a : ℝ) ≤ x 0 ∧ x 0 ≤ (b : ℝ) ↔
      x ∈ Icc (fun _ : Fin 1 => (a : ℝ)) (fun _ : Fin 1 => (b : ℝ))
    rw [mem_Icc]
    exact ⟨fun h => ⟨fun i => by rw [Subsingleton.elim i 0]; exact h.1,
      fun i => by rw [Subsingleton.elim i 0]; exact h.2⟩, fun h => ⟨h.1 0, h.2 0⟩⟩
  rw [hfn, ← hpre]
  exact ((volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    e.measurableEmbedding g (Icc (a : ℝ) (b : ℝ))).trans
    (by rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (Rat.cast_le.mpr hab)])

/-- Every rational number `q : ℚ` is a Kontsevich-Zagier period. -/
private lemma ratCast_isPeriod (q : ℚ) : IsPeriod (q : ℝ) := by
  have h := isPeriod_of_interval_integral 0 1 zero_le_one (MvPolynomial.C q) 1 one_ne_zero
    (fun _ => by rw [map_one]; exact one_ne_zero)
  have hint_eq :
      (∫ t in ((0 : ℚ) : ℝ)..((1 : ℚ) : ℝ),
        (MvPolynomial.aeval (fun _ : Fin 1 => t) (MvPolynomial.C q) /
          MvPolynomial.aeval (fun _ : Fin 1 => t) (1 : MvPolynomial (Fin 1) ℚ) : ℝ)) =
        (q : ℝ) := by
    have hconst :
        (fun t : ℝ =>
          (MvPolynomial.aeval (fun _ : Fin 1 => t) (MvPolynomial.C q) /
            MvPolynomial.aeval (fun _ : Fin 1 => t) (1 : MvPolynomial (Fin 1) ℚ) : ℝ)) =
        fun _ => (q : ℝ) := by
      funext t
      rw [MvPolynomial.aeval_C, map_one, div_one]
      rfl
    rw [hconst, Rat.cast_zero, Rat.cast_one, intervalIntegral.integral_const,
      sub_zero, one_smul]
  rwa [hint_eq] at h

/-- Kontsevich-Zagier periods are closed under multiplication by any rational `q : ℚ`. -/
private lemma isPeriod_rat_mul (q : ℚ) {α : ℝ} (hα : IsPeriod α) :
    IsPeriod ((q : ℝ) * α) := by
  rcases hα with ⟨n, D, A, B, hD, hB, hint, hval⟩
  have hmul :
      (fun x : Fin n → ℝ =>
        (MvPolynomial.aeval x (MvPolynomial.C q * A) / MvPolynomial.aeval x B : ℝ)) =
      fun x => (q : ℝ) * (MvPolynomial.aeval x A / MvPolynomial.aeval x B) := by
    funext x
    rw [map_mul, MvPolynomial.aeval_C, mul_div_assoc]
    rfl
  refine ⟨n, D, MvPolynomial.C q * A, B, hD, hB, ?_, ?_⟩
  · rw [hmul]
    exact hint.const_mul (q : ℝ)
  · rw [hmul, MeasureTheory.integral_const_mul, hval]

/-- Kontsevich-Zagier periods are closed under negation. -/
private lemma isPeriod_neg {α : ℝ} (hα : IsPeriod α) : IsPeriod (-α) := by
  have h := isPeriod_rat_mul (-1) hα
  rwa [Rat.cast_neg, Rat.cast_one, neg_one_mul] at h

/-- `Real.pi` is a Kontsevich-Zagier period (`π = ∫_{-1}^{1} 2 / (1 + x₀²) dx₀`). -/
private lemma real_pi_isPeriod : IsPeriod Real.pi := by
  let A : MvPolynomial (Fin 1) ℚ := MvPolynomial.C 2
  let B : MvPolynomial (Fin 1) ℚ := 1 + MvPolynomial.X 0 ^ 2
  have hB_nz : ∀ x : Fin 1 → ℝ, (MvPolynomial.aeval x B : ℝ) ≠ 0 := by
    intro x
    dsimp only [B]
    rw [map_add, map_one, map_pow, MvPolynomial.aeval_X]
    positivity
  have hB : B ≠ 0 := by
    intro h0
    apply hB_nz 0
    rw [h0, map_zero]
  have h := isPeriod_of_interval_integral (-1) 1 (by norm_num) A B hB hB_nz
  have hint_eq :
      (∫ t in ((-1 : ℚ) : ℝ)..((1 : ℚ) : ℝ),
        (MvPolynomial.aeval (fun _ : Fin 1 => t) A /
          MvPolynomial.aeval (fun _ : Fin 1 => t) B : ℝ)) = Real.pi := by
    have hfn :
        (fun t : ℝ =>
          (MvPolynomial.aeval (fun _ : Fin 1 => t) A /
            MvPolynomial.aeval (fun _ : Fin 1 => t) B : ℝ)) =
        fun t : ℝ => (2 : ℝ) / (1 + t ^ 2) := by
      funext t
      dsimp only [A, B]
      rw [MvPolynomial.aeval_C, map_add, map_one, map_pow, MvPolynomial.aeval_X]
      change ((2 : ℚ) : ℝ) / (1 + t ^ 2) = (2 : ℝ) / (1 + t ^ 2)
      norm_num
    have hderiv :
        ∀ t ∈ uIcc (-1 : ℝ) 1,
          HasDerivAt (fun x : ℝ => (2 : ℝ) * Real.arctan x) ((2 : ℝ) / (1 + t ^ 2)) t := by
      intro t _
      have hd := (Real.hasDerivAt_arctan t).const_mul (2 : ℝ)
      rwa [mul_one_div] at hd
    have hcont : Continuous (fun t : ℝ => (2 : ℝ) / (1 + t ^ 2)) :=
      continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun t => by positivity
    rw [hfn, Rat.cast_neg, Rat.cast_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-1) 1),
      Real.arctan_neg, Real.arctan_one]
    ring
  rwa [hint_eq] at h

/-- Kontsevich-Zagier Conjecture for `1 / π`: despite `IsPeriod Real.pi`, no nonzero rational
multiple of `1 / Real.pi` is a period. -/
def H1 : Prop :=
  IsPeriod Real.pi → ∀ q : ℚ, q ≠ 0 → ¬ IsPeriod ((q : ℝ) / Real.pi)

/-- Kontsevich-Zagier Conjecture for Euler's number `e`: no nonzero rational multiple of
`Real.exp 1` is a period. -/
def H2 : Prop :=
  (∀ q : ℚ, IsPeriod (q : ℝ)) → ∀ q : ℚ, q ≠ 0 → ¬ IsPeriod ((q : ℝ) * Real.exp 1)

/-- Kontsevich-Zagier Conjecture for the Euler-Mascheroni constant `γ`: no nonzero rational
multiple of `Real.eulerMascheroniConstant` is a period. -/
def H3 : Prop :=
  ∀ q : ℚ, q ≠ 0 → ¬ IsPeriod ((q : ℝ) * Real.eulerMascheroniConstant)

theorem main :
    H1 → H2 → H3 →
      type_of% @OMA.S_wp_which_transcendental_numbers_are_exponential_periods.main := by
  intro h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · intro hpi_inv
    have hneg : IsPeriod (-(1 / Real.pi)) := isPeriod_neg hpi_inv
    have heq : ((-1 : ℚ) : ℝ) / Real.pi = -(1 / Real.pi) := by
      rw [Rat.cast_neg, Rat.cast_one]
      ring
    rw [← heq] at hneg
    exact h1 real_pi_isPeriod (-1) (by norm_num) hneg
  · intro hexp
    have hmul : IsPeriod (((1 : ℚ) : ℝ) * Real.exp 1) := isPeriod_rat_mul 1 hexp
    exact h2 ratCast_isPeriod 1 one_ne_zero hmul
  · intro hgamma
    have hmul : IsPeriod (((1 : ℚ) : ℝ) * Real.eulerMascheroniConstant) :=
      isPeriod_rat_mul 1 hgamma
    exact h3 1 one_ne_zero hmul

end OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1
