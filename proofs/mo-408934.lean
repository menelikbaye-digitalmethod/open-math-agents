import OMAStatements.S_mo_408934
import Mathlib

/-!
Proof idea. Write the convolution as `T φ b (ξ) = ∫ φ(η) • b(ξ - η) dη`, so that derivatives in
`ξ` fall on `b` (here `b = a` and its iterated derivatives).

1. Peetre's inequality: `(1 + |ξ - η|)^s ≤ (1 + |ξ|)^s (1 + |η|)^|s|` for every real `s`
   (from `1 + |ξ - η| ≤ (1 + |ξ|)(1 + |η|)` and `1 + |ξ| ≤ (1 + |ξ - η|)(1 + |η|)`).
2. For a Schwartz function `φ`, `|φ(η)| (1 + |η|)^s` is integrable for every `s ≥ 0`: bound it by a
   Schwartz seminorm times `(1 + |η|)^(s - N)` with `N > dim + s`.
3. If `b` is `C¹` with `|b(ξ)| ≤ C₀ (1 + |ξ|)^s₀` and `|Db(ξ)| ≤ C₁ (1 + |ξ|)^s₁`, then
   differentiation under the integral sign (dominated by step 1 and step 2, locally uniformly in
   `ξ`) gives `D(T φ b) = T φ (Db)`.
4. By induction on `k`, `D^k (T φ a) = T φ (D^k a)`; the step uses step 3 for `b = D^k a`, the
   identification of `D^(k+1)` with the derivative of `D^k` (a linear isometry, which commutes
   with the integral and with complex scalars), and the symbol bounds of orders `k` and `k + 1`.
5. Hence every iterated derivative of `T φ a` is differentiable, so `T φ a` is smooth, and by
   steps 1 and 2, `|D^k (T φ a)(ξ)| ≤ |C_k| (∫ |φ(η)| (1 + |η|)^|m - k| dη) (1 + |ξ|)^(m - k)`.
6. Finally `∫ a(ξ - η) φ(η) dη = T φ a (ξ)` by commutativity of multiplication.
-/

open MeasureTheory
open scoped ContDiff

namespace OMA.P_mo_408934


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

lemma peetre (ξ η : E) (s : ℝ) :
    (1 + ‖ξ - η‖) ^ s ≤ (1 + ‖ξ‖) ^ s * (1 + ‖η‖) ^ |s| := by
  have h1 : 0 < 1 + ‖ξ - η‖ := by positivity
  have h2 : 0 < 1 + ‖ξ‖ := by positivity
  have h3 : 0 < 1 + ‖η‖ := by positivity
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs, ← Real.mul_rpow h2.le h3.le]
    apply Real.rpow_le_rpow h1.le _ hs
    have := norm_sub_le ξ η
    nlinarith [norm_nonneg ξ, norm_nonneg η, mul_nonneg (norm_nonneg ξ) (norm_nonneg η)]
  · rw [abs_of_neg hs]
    have key : 1 + ‖ξ‖ ≤ (1 + ‖ξ - η‖) * (1 + ‖η‖) := by
      nlinarith [norm_nonneg (ξ - η), norm_nonneg η, norm_sub_norm_le ξ η,
        mul_nonneg (norm_nonneg (ξ - η)) (norm_nonneg η)]
    have hp := Real.rpow_le_rpow h2.le key (by linarith : 0 ≤ -s)
    rw [Real.mul_rpow h1.le h3.le] at hp
    have hA : (1 + ‖ξ - η‖) ^ s = ((1 + ‖ξ - η‖) ^ (-s))⁻¹ := by
      rw [Real.rpow_neg h1.le, inv_inv]
    have hB : (1 + ‖ξ‖) ^ s = ((1 + ‖ξ‖) ^ (-s))⁻¹ := by
      rw [Real.rpow_neg h2.le, inv_inv]
    have hAt : 0 < (1 + ‖ξ - η‖) ^ (-s) := Real.rpow_pos_of_pos h1 _
    have hBt : 0 < (1 + ‖ξ‖) ^ (-s) := Real.rpow_pos_of_pos h2 _
    rw [hA, hB, inv_mul_eq_div, le_div_iff₀ hBt, inv_mul_le_iff₀ hAt]
    exact hp

lemma integrable_weight (φ : SchwartzMap E ℂ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun η : E => ‖φ η‖ * (1 + ‖η‖) ^ s) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((Module.finrank ℝ E : ℝ) + s)
  set K := 2 ^ N * (Finset.Iic (N, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) φ
  have hK : ∀ η : E, (1 + ‖η‖) ^ N * ‖φ η‖ ≤ K := fun η => by
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) le_rfl le_rfl φ η
    simpa [norm_iteratedFDeriv_zero] using this
  have hint := (integrable_one_add_norm (E := E) (μ := volume) (r := N - s) (by linarith)).const_mul K
  refine hint.mono' ?_ (Filter.Eventually.of_forall fun η => ?_)
  · exact (φ.continuous.norm.mul ((continuous_const.add continuous_norm).rpow_const
      (fun _ => Or.inr hs))).aestronglyMeasurable
  · have h1 : 0 < 1 + ‖η‖ := by positivity
    have hsplit : (1 + ‖η‖) ^ s = (1 + ‖η‖) ^ (N : ℝ) * (1 + ‖η‖) ^ (-(N - s)) := by
      rw [← Real.rpow_add h1]; congr 1; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hsplit, Real.rpow_natCast]
    have hK' := hK η
    calc ‖φ η‖ * ((1 + ‖η‖) ^ N * (1 + ‖η‖) ^ (-(↑N - s)))
        = ((1 + ‖η‖) ^ N * ‖φ η‖) * (1 + ‖η‖) ^ (-(↑N - s)) := by ring
      _ ≤ K * (1 + ‖η‖) ^ (-(↑N - s)) := by gcongr

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [CompleteSpace F]

/-- Convolution with `φ`, written so that derivatives fall on `b`. -/
noncomputable def T (φ : SchwartzMap E ℂ) (b : E → F) : E → F :=
  fun ξ => ∫ η, φ η • b (ξ - η)

lemma norm_T_le (φ : SchwartzMap E ℂ) {b : E → F} (hbc : Continuous b) {C s : ℝ}
    (h : ∀ ξ, ‖b ξ‖ ≤ C * (1 + ‖ξ‖) ^ s) (ξ : E) :
    ‖T φ b ξ‖ ≤ (|C| * ∫ η, ‖φ η‖ * (1 + ‖η‖) ^ |s|) * (1 + ‖ξ‖) ^ s := by
  have hpt : ∀ η, ‖φ η • b (ξ - η)‖ ≤ |C| * (1 + ‖ξ‖) ^ s * (‖φ η‖ * (1 + ‖η‖) ^ |s|) := by
    intro η
    rw [norm_smul]
    have hb := h (ξ - η)
    have hpe := peetre ξ η s
    have hC : C * (1 + ‖ξ - η‖) ^ s ≤ |C| * (1 + ‖ξ - η‖) ^ s :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    calc ‖φ η‖ * ‖b (ξ - η)‖ ≤ ‖φ η‖ * (|C| * (1 + ‖ξ - η‖) ^ s) := by gcongr; linarith
      _ ≤ ‖φ η‖ * (|C| * ((1 + ‖ξ‖) ^ s * (1 + ‖η‖) ^ |s|)) := by gcongr
      _ = |C| * (1 + ‖ξ‖) ^ s * (‖φ η‖ * (1 + ‖η‖) ^ |s|) := by ring
  calc ‖T φ b ξ‖ ≤ ∫ η, |C| * (1 + ‖ξ‖) ^ s * (‖φ η‖ * (1 + ‖η‖) ^ |s|) :=
        norm_integral_le_of_norm_le ((integrable_weight φ (abs_nonneg s)).const_mul _)
          (Filter.Eventually.of_forall hpt)
    _ = (|C| * ∫ η, ‖φ η‖ * (1 + ‖η‖) ^ |s|) * (1 + ‖ξ‖) ^ s := by
        rw [integral_const_mul]; ring

lemma hasFDerivAt_T (φ : SchwartzMap E ℂ) {b : E → F} (hb : ContDiff ℝ 1 b)
    {C0 s0 C1 s1 : ℝ} (h0 : ∀ ξ, ‖b ξ‖ ≤ C0 * (1 + ‖ξ‖) ^ s0)
    (h1 : ∀ ξ, ‖fderiv ℝ b ξ‖ ≤ C1 * (1 + ‖ξ‖) ^ s1) (ξ0 : E) :
    HasFDerivAt (T φ b) (T φ (fderiv ℝ b) ξ0) ξ0 := by
  have hbc : Continuous b := hb.continuous
  have hbd : Differentiable ℝ b := hb.differentiable one_ne_zero
  have hdc : Continuous (fderiv ℝ b) := hb.continuous_fderiv one_ne_zero
  have hint0 : Integrable (fun η => φ η • b (ξ0 - η)) := by
    refine ((integrable_weight φ (abs_nonneg s0)).const_mul (|C0| * (1 + ‖ξ0‖) ^ s0)).mono'
      (φ.continuous.smul (hbc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η => ?_)
    rw [norm_smul]
    have hb0 := h0 (ξ0 - η)
    have hpe := peetre ξ0 η s0
    have hC : C0 * (1 + ‖ξ0 - η‖) ^ s0 ≤ |C0| * (1 + ‖ξ0 - η‖) ^ s0 :=
      mul_le_mul_of_nonneg_right (le_abs_self C0) (by positivity)
    calc ‖φ η‖ * ‖b (ξ0 - η)‖ ≤ ‖φ η‖ * (|C0| * (1 + ‖ξ0 - η‖) ^ s0) := by gcongr; linarith
      _ ≤ ‖φ η‖ * (|C0| * ((1 + ‖ξ0‖) ^ s0 * (1 + ‖η‖) ^ |s0|)) := by gcongr
      _ = |C0| * (1 + ‖ξ0‖) ^ s0 * (‖φ η‖ * (1 + ‖η‖) ^ |s0|) := by ring
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun x η => φ η • b (x - η)) (F' := fun x η => φ η • fderiv ℝ b (x - η))
    (bound := fun η => |C1| * (2 + ‖ξ0‖) ^ |s1| * (‖φ η‖ * (1 + ‖η‖) ^ |s1|))
    (Metric.ball_mem_nhds ξ0 one_pos)
    (Filter.Eventually.of_forall fun x =>
      (φ.continuous.smul (hbc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    hint0
    ((φ.continuous.smul (hdc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun η x hx => ?_)
    ((integrable_weight φ (abs_nonneg s1)).const_mul _)
    (Filter.Eventually.of_forall fun η x _ => ?_)
  · exact key
  · rw [norm_smul]
    have hb1 := h1 (x - η)
    have hpe := peetre x η s1
    have hC : C1 * (1 + ‖x - η‖) ^ s1 ≤ |C1| * (1 + ‖x - η‖) ^ s1 :=
      mul_le_mul_of_nonneg_right (le_abs_self C1) (by positivity)
    have hx' : ‖x‖ ≤ ‖ξ0‖ + 1 := by
      have := Metric.mem_ball.1 hx
      rw [dist_eq_norm] at this
      have := norm_le_norm_add_norm_sub' x ξ0
      linarith [norm_sub_rev x ξ0]
    have hxs : (1 + ‖x‖) ^ s1 ≤ (2 + ‖ξ0‖) ^ |s1| := by
      have hx1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
      calc (1 + ‖x‖) ^ s1 ≤ (1 + ‖x‖) ^ |s1| := Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self _)
        _ ≤ (2 + ‖ξ0‖) ^ |s1| := Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg _)
    calc ‖φ η‖ * ‖fderiv ℝ b (x - η)‖ ≤ ‖φ η‖ * (|C1| * (1 + ‖x - η‖) ^ s1) := by gcongr; linarith
      _ ≤ ‖φ η‖ * (|C1| * ((1 + ‖x‖) ^ s1 * (1 + ‖η‖) ^ |s1|)) := by gcongr
      _ ≤ ‖φ η‖ * (|C1| * ((2 + ‖ξ0‖) ^ |s1| * (1 + ‖η‖) ^ |s1|)) := by gcongr
      _ = |C1| * (2 + ‖ξ0‖) ^ |s1| * (‖φ η‖ * (1 + ‖η‖) ^ |s1|) := by ring
  · have hc := ((hbd (x - η)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const η)).const_smul (φ η)
    simp only [ContinuousLinearMap.comp_id] at hc
    exact hc

lemma T_comm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    [SMulCommClass ℝ ℂ G] [CompleteSpace G]
    (φ : SchwartzMap E ℂ) (e : F ≃ₗᵢ[ℝ] G) (he : ∀ (c : ℂ) (x : F), e (c • x) = c • e x)
    (b : E → F) (ξ : E) : e (T φ b ξ) = T φ (fun y => e (b y)) ξ := by
  simp only [T]
  calc e (∫ η, φ η • b (ξ - η)) = e.toContinuousLinearEquiv (∫ η, φ η • b (ξ - η)) := rfl
    _ = ∫ η, e.toContinuousLinearEquiv (φ η • b (ξ - η)) :=
        (e.toContinuousLinearEquiv.integral_comp_comm _).symm
    _ = ∫ η, φ η • e (b (ξ - η)) := by
        congr 1; funext η
        exact he _ _

lemma le_infty_aux (k : ℕ) : (1 : WithTop ℕ∞) + (k : WithTop ℕ∞) ≤ ∞ := by
  have : ((1 + k : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  simpa using this

lemma curry0_smul (c z : ℂ) :
    (continuousMultilinearCurryFin0 ℝ E ℂ).symm (c • z) =
      c • (continuousMultilinearCurryFin0 ℝ E ℂ).symm z := by
  ext m; simp

lemma curryLeft_smul (k : ℕ) (c : ℂ)
    (f : E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℂ) :
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℂ).symm (c • f) =
      c • (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℂ).symm f := by
  ext m; simp

lemma iteratedFDeriv_T (φ : SchwartzMap E ℂ) {a : E → ℂ} (ha : ContDiff ℝ ∞ a) {m : ℝ}
    (hbd : ∀ k : ℕ, ∃ C : ℝ, ∀ ξ, ‖iteratedFDeriv ℝ k a ξ‖ ≤ C * (1 + ‖ξ‖) ^ (m - k)) :
    ∀ k : ℕ, iteratedFDeriv ℝ k (T φ a) = T φ (iteratedFDeriv ℝ k a) := by
  intro k
  induction k with
  | zero =>
    funext ξ
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
    simp only [Function.comp_apply]
    exact T_comm φ (continuousMultilinearCurryFin0 ℝ E ℂ).symm curry0_smul a ξ
  | succ k ih =>
    funext ξ
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, ih]
    simp only [Function.comp_apply]
    obtain ⟨C0, hC0⟩ := hbd k
    obtain ⟨C1, hC1⟩ := hbd (k + 1)
    have hk : ContDiff ℝ 1 (iteratedFDeriv ℝ k a) :=
      ha.iteratedFDeriv_right (m := 1) (i := k) (le_infty_aux k)
    have h1 : ∀ ξ, ‖fderiv ℝ (iteratedFDeriv ℝ k a) ξ‖ ≤ C1 * (1 + ‖ξ‖) ^ (m - ↑(k + 1)) := by
      intro ξ; rw [norm_fderiv_iteratedFDeriv]; exact hC1 ξ
    rw [(hasFDerivAt_T φ hk hC0 h1 ξ).fderiv]
    have hT := T_comm φ (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℂ).symm
      (curryLeft_smul k) (fderiv ℝ (iteratedFDeriv ℝ k a)) ξ
    exact hT

theorem symbol_conv (φ : SchwartzMap E ℂ) {a : E → ℂ} (ha : ContDiff ℝ ∞ a) {m : ℝ}
    (hbd : ∀ k : ℕ, ∃ C : ℝ, ∀ ξ, ‖iteratedFDeriv ℝ k a ξ‖ ≤ C * (1 + ‖ξ‖) ^ (m - k)) :
    ContDiff ℝ ∞ (T φ a) ∧
      ∀ k : ℕ, ∃ C : ℝ, ∀ ξ, ‖iteratedFDeriv ℝ k (T φ a) ξ‖ ≤ C * (1 + ‖ξ‖) ^ (m - k) := by
  have hit := iteratedFDeriv_T φ ha hbd
  constructor
  · apply contDiff_of_differentiable_iteratedFDeriv
    intro k _
    rw [hit k]
    intro ξ
    obtain ⟨C0, hC0⟩ := hbd k
    obtain ⟨C1, hC1⟩ := hbd (k + 1)
    have hk : ContDiff ℝ 1 (iteratedFDeriv ℝ k a) :=
      ha.iteratedFDeriv_right (m := 1) (i := k) (le_infty_aux k)
    have h1 : ∀ ξ, ‖fderiv ℝ (iteratedFDeriv ℝ k a) ξ‖ ≤ C1 * (1 + ‖ξ‖) ^ (m - ↑(k + 1)) := by
      intro ξ; rw [norm_fderiv_iteratedFDeriv]; exact hC1 ξ
    exact (hasFDerivAt_T φ hk hC0 h1 ξ).differentiableAt
  · intro k
    obtain ⟨C, hC⟩ := hbd k
    refine ⟨|C| * ∫ η, ‖φ η‖ * (1 + ‖η‖) ^ |m - k|, fun ξ => ?_⟩
    rw [hit k]
    exact norm_T_le φ (ha.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.2 le_top)) hC ξ

end OMA.P_mo_408934

open OMA.P_mo_408934 in
theorem OMA.solution : type_of% @OMA.S_mo_408934.main := by
  intro n m φ a ha
  have e : (fun ξ => ∫ η, a (ξ - η) * φ η) = T φ a := by
    funext ξ
    simp only [T, smul_eq_mul, mul_comm]
  rw [e]
  exact symbol_conv φ ha.1 ha.2
