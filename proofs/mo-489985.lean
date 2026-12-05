import OMAStatements.S_mo_489985

/-!
# Proof of MathOverflow 489985: Lower bound estimation by moment generating function

We disprove the existence of `(Ω, P, Z, f, M)` satisfying the log-MGF formula and
`n * P(Z_n > M) → +∞`:
1. Evaluating the inner Gaussian kernel integral via `integral_gaussian_Ioi` shows that for
   `0 < s ≤ 1 / 2`, `∫ x in Ioi 0, exp (-x ^ 2 / (2 * s)) / (π * √(s * (1 - s))) ≤ 1`.
2. Since `exp (λ * f x) - 1 ≥ -1` everywhere, for all `n ≥ 2` and `λ ≤ 0`,
   `log E[exp (λ * Z_n)] ≥ -1 / n`, hence `E[exp (λ * Z_n)] ≥ exp (-1 / n)`.
3. Splitting `Ω` on `{M < Z_n}` at `λ = -k` (`k → ∞`) and using `Z_n ≥ 0` gives
   `P(Z_n > M) ≤ 1 - exp (-1 / n) ≤ 1 / n`, contradicting `n * P(Z_n > M) → +∞`.
-/

open MeasureTheory Filter Real
open scoped Topology

namespace OMA.P_mo_489985

private noncomputable def kern (s x : ℝ) : ℝ :=
  exp (-x ^ 2 / (2 * s)) / (π * √(s * (1 - s)))

private lemma kern_nonneg (s x : ℝ) : 0 ≤ kern s x := by
  dsimp only [kern]
  positivity

private lemma integrableOn_kern {s : ℝ} (hs0 : 0 < s) :
    IntegrableOn (kern s) (Set.Ioi 0) := by
  have hb : 0 < (2 * s)⁻¹ := by positivity
  have hint : IntegrableOn (fun x : ℝ => exp (-(2 * s)⁻¹ * x ^ 2)) (Set.Ioi 0) :=
    (integrableOn_Ioi_exp_neg_mul_sq_iff).2 hb
  have heq : kern s = fun x : ℝ => (π * √(s * (1 - s)))⁻¹ * exp (-(2 * s)⁻¹ * x ^ 2) := by
    ext x
    simp only [kern, div_eq_mul_inv, mul_comm]
    congr 2
    ring
  rw [heq]
  exact hint.const_mul _

private lemma integral_kern_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ x in Set.Ioi (0 : ℝ), kern s x = 1 / (√(2 * π) * √(1 - s)) := by
  have heq : kern s = fun x : ℝ => (π * √(s * (1 - s)))⁻¹ * exp (-(2 * s)⁻¹ * x ^ 2) := by
    ext x
    simp only [kern, div_eq_mul_inv, mul_comm]
    congr 2
    ring
  rw [heq, integral_const_mul, integral_gaussian_Ioi]
  have h1 : π / (2 * s)⁻¹ = 2 * π * s := by field_simp
  rw [h1, Real.sqrt_mul hs0.le, Real.sqrt_mul (by positivity)]
  have hsq : √(2 * π) ^ 2 = 2 * π := sq_sqrt (by positivity)
  have hpi : 0 < √(2 * π) := by positivity
  have hs_pos : 0 < √s := by positivity
  have h1s_pos : 0 < √(1 - s) := Real.sqrt_pos.mpr (by linarith)
  field_simp [hpi.ne', hs_pos.ne', h1s_pos.ne']
  rw [show √(π * 2) = √(2 * π) by ring_nf, hsq]
  ring

private lemma integral_kern_le_one {s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 1 / 2) :
    ∫ x in Set.Ioi (0 : ℝ), kern s x ≤ 1 := by
  rw [integral_kern_eq hs0 (by linarith)]
  have h1s : 1 / 2 ≤ 1 - s := by linarith
  have hsqrt : √(1 / 2 : ℝ) ≤ √(1 - s) := Real.sqrt_le_sqrt h1s
  have hprod : √π ≤ √(2 * π) * √(1 - s) := by
    have hmul : √(2 * π) * √(1 / 2 : ℝ) = √π := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    calc
      √π = √(2 * π) * √(1 / 2 : ℝ) := hmul.symm
      _ ≤ √(2 * π) * √(1 - s) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
  have hpi1 : 1 ≤ √π := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  exact (div_le_one (by positivity)).2 (hpi1.trans hprod)

private lemma mgf_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {g : Ω → ℝ} (hint : Integrable (fun ω => exp (g ω)) P) :
    0 < ∫ ω, exp (g ω) ∂P := by
  rw [integral_pos_iff_support_of_nonneg (fun ω => (exp_pos _).le) hint]
  have hsupp : Function.support (fun ω => exp (g ω)) = Set.univ := by
    ext ω
    simp [(exp_pos _).ne']
  rw [hsupp, measure_univ]
  exact one_pos

private lemma tail_bound_of_mgf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ) (f : ℝ → ℝ) (M : ℝ) (hM : 0 < M)
    (hZ_meas : ∀ n, Measurable (Z n)) (hZ_nonneg : ∀ n ω, 0 ≤ Z n ω)
    (h_mgf : ∀ n ≥ 2, ∀ lam ≤ (0 : ℝ),
      Integrable (fun ω => exp (lam * Z n ω)) P ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) (1 / (n : ℝ)),
        IntegrableOn (fun x => kern s x * (exp (lam * f x) - 1)) (Set.Ioi 0)) ∧
      IntervalIntegrable (fun s => ∫ x in Set.Ioi 0, kern s x * (exp (lam * f x) - 1))
        volume 0 (1 / (n : ℝ)) ∧
      Real.log (∫ ω, exp (lam * Z n ω) ∂P) =
        ∫ s in (0 : ℝ)..(1 / (n : ℝ)), ∫ x in Set.Ioi 0, kern s x * (exp (lam * f x) - 1)) :
    ∀ n : ℕ, 2 ≤ n → (n : ℝ) * P.real {ω | M < Z n ω} ≤ 1 := by
  intro n hn
  have hmgf_lower : ∀ lam ≤ (0 : ℝ), exp (-(1 / (n : ℝ))) ≤ ∫ ω, exp (lam * Z n ω) ∂P := by
    intro lam hlam
    rcases h_mgf n hn lam hlam with ⟨hmgf_int, hx_int, hF_int, hlog⟩
    have hs_lower : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / (n : ℝ)),
        (-1 : ℝ) ≤ ∫ x in Set.Ioi 0, kern s x * (exp (lam * f x) - 1) := by
      intro s hs
      have hpt : ∀ x ∈ Set.Ioi (0 : ℝ), -kern s x ≤ kern s x * (exp (lam * f x) - 1) := by
        intro x _
        have hk0 : 0 ≤ kern s x := kern_nonneg s x
        have hge : -1 ≤ exp (lam * f x) - 1 := by linarith [exp_pos (lam * f x)]
        calc
          -kern s x = kern s x * (-1) := by ring
          _ ≤ kern s x * (exp (lam * f x) - 1) := mul_le_mul_of_nonneg_left hge hk0
      have hk_int : IntegrableOn (fun x => -kern s x) (Set.Ioi 0) :=
        (integrableOn_kern hs.1).neg
      have hmono := setIntegral_mono_on hk_int (hx_int s hs) measurableSet_Ioi hpt
      rw [integral_neg] at hmono
      have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hs2 : s ≤ 1 / 2 :=
        le_trans hs.2.le (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
      have hk_le := integral_kern_le_one hs.1 hs2
      linarith
    have houter : ∫ _ in (0 : ℝ)..(1 / (n : ℝ)), (-1 : ℝ) ≤
        ∫ s in (0 : ℝ)..(1 / (n : ℝ)), ∫ x in Set.Ioi 0, kern s x * (exp (lam * f x) - 1) := by
      have hn_pos : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      rw [intervalIntegral.integral_of_le hn_pos, intervalIntegral.integral_of_le hn_pos,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_on (intervalIntegrable_const.1.mono_set Set.Ioo_subset_Ioc_self)
        (hF_int.1.mono_set Set.Ioo_subset_Ioc_self) measurableSet_Ioo hs_lower
    have hconst : ∫ _ in (0 : ℝ)..(1 / (n : ℝ)), (-1 : ℝ) = -(1 / (n : ℝ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hlog_ge : -(1 / (n : ℝ)) ≤ Real.log (∫ ω, exp (lam * Z n ω) ∂P) := by
      linarith [hlog, houter, hconst]
    have hpos := mgf_pos P hmgf_int
    calc
      exp (-(1 / (n : ℝ))) ≤ exp (Real.log (∫ ω, exp (lam * Z n ω) ∂P)) :=
        Real.exp_le_exp.mpr hlog_ge
      _ = ∫ ω, exp (lam * Z n ω) ∂P := Real.exp_log hpos
  have hk_bound : ∀ k : ℕ,
      (1 - exp (-(k : ℝ) * M)) * P.real {ω | M < Z n ω} ≤ 1 - exp (-(1 / (n : ℝ))) := by
    intro k
    have hk_le0 : -(k : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg k)
    have hmgf_int := (h_mgf n hn (-(k : ℝ)) hk_le0).1
    let A : Set Ω := {ω | M < Z n ω}
    have hA_meas : MeasurableSet A := measurableSet_lt measurable_const (hZ_meas n)
    have hpt : ∀ ω, exp (-(k : ℝ) * Z n ω) ≤
        1 - (1 - exp (-(k : ℝ) * M)) * A.indicator (fun _ => (1 : ℝ)) ω := by
      intro ω
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]
        have hMω : M < Z n ω := hω
        have hexp : exp (-(k : ℝ) * Z n ω) ≤ exp (-(k : ℝ) * M) := by
          rw [Real.exp_le_exp]
          nlinarith
        linarith
      · rw [Set.indicator_of_notMem hω, mul_zero, sub_zero]
        exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hk_le0 (hZ_nonneg n ω))
    have hint_rhs : Integrable
        (fun ω => 1 - (1 - exp (-(k : ℝ) * M)) * A.indicator (fun _ => (1 : ℝ)) ω) P :=
      (integrable_const 1).sub (((integrable_const (1 : ℝ)).indicator hA_meas).const_mul _)
    have hint_mono := integral_mono hmgf_int hint_rhs hpt
    have heval_rhs : ∫ ω, (1 - (1 - exp (-(k : ℝ) * M)) * A.indicator (fun _ => (1 : ℝ)) ω) ∂P =
        1 - (1 - exp (-(k : ℝ) * M)) * P.real A := by
      rw [integral_sub (integrable_const 1) (((integrable_const (1 : ℝ)).indicator hA_meas).const_mul _),
        integral_const, probReal_univ, smul_eq_mul, mul_one,
        integral_const_mul, integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one]
    rw [heval_rhs] at hint_mono
    linarith [hmgf_lower (-(k : ℝ)) hk_le0]
  have hlim : Tendsto (fun k : ℕ => (1 - exp (-(k : ℝ) * M)) * P.real {ω | M < Z n ω})
      atTop (𝓝 (1 * P.real {ω | M < Z n ω})) := by
    have hexp_lim : Tendsto (fun k : ℕ => exp (-(k : ℝ) * M)) atTop (𝓝 0) := by
      have hmul_lim : Tendsto (fun k : ℕ => -(k : ℝ) * M) atTop atBot := by
        have : (fun k : ℕ => -(k : ℝ) * M) = fun k : ℕ => -((k : ℝ) * M) := by ext k; ring
        rw [this]
        exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hM)
      exact tendsto_exp_atBot.comp hmul_lim
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim).mul_const (P.real {ω | M < Z n ω})
  have hP_le : P.real {ω | M < Z n ω} ≤ 1 - exp (-(1 / (n : ℝ))) := by
    have := le_of_tendsto hlim (Eventually.of_forall hk_bound)
    simpa using this
  have hexp_ge : 1 - 1 / (n : ℝ) ≤ exp (-(1 / (n : ℝ))) := by
    have := add_one_le_exp (-(1 / (n : ℝ)))
    linarith
  have hP_le' : P.real {ω | M < Z n ω} ≤ 1 / (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  calc
    (n : ℝ) * P.real {ω | M < Z n ω} ≤ (n : ℝ) * (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hP_le' hn_pos.le
    _ = 1 := by field_simp [hn_pos.ne']

end OMA.P_mo_489985

theorem OMA.solution : type_of% @OMA.S_mo_489985.main := by
  rintro ⟨Ω, _, P, _, Z, f, M, _, _, hM, hZ_meas, hZ_nonneg, _, h_mgf, htend⟩
  have h_mgf' : ∀ n ≥ 2, ∀ lam ≤ (0 : ℝ),
      Integrable (fun ω => exp (lam * Z n ω)) P ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) (1 / (n : ℝ)),
        IntegrableOn (fun x => OMA.P_mo_489985.kern s x * (exp (lam * f x) - 1)) (Set.Ioi 0)) ∧
      IntervalIntegrable
        (fun s => ∫ x in Set.Ioi 0, OMA.P_mo_489985.kern s x * (exp (lam * f x) - 1))
        volume 0 (1 / (n : ℝ)) ∧
      Real.log (∫ ω, exp (lam * Z n ω) ∂P) =
        ∫ s in (0 : ℝ)..(1 / (n : ℝ)),
          ∫ x in Set.Ioi 0, OMA.P_mo_489985.kern s x * (exp (lam * f x) - 1) := by
    intro n hn lam hlam
    simpa [OMA.P_mo_489985.kern, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      h_mgf n hn lam hlam
  have h_bdd := OMA.P_mo_489985.tail_bound_of_mgf P Z f M hM hZ_meas hZ_nonneg h_mgf'
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend 2).exists_forall_of_atTop
  have hle1 := h_bdd (max N 2) (le_max_right N 2)
  have hge2 := hN (max N 2) (le_max_left N 2)
  linarith
