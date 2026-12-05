import OMAStatements.S_mo_435897

-- Problem: Converse of Itô's formula
-- Upstream: formal-conjectures statements/mo-435897.lean:0 (declaration OMA.S_mo_435897.main)
-- Credit: @CoyStan (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal


namespace OMA.P435897

open OMA.S_mo_435897

/-! ## Gaussian moments -/

noncomputable def c4 : ℝ := ∫ x, x ^ 4 ∂(gaussianReal 0 1)

lemma c4_nonneg : 0 ≤ c4 := integral_nonneg fun x => by positivity

lemma gauss_integrable_pow (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 v) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h0 : MemLp (id : ℝ → ℝ) (k : ℝ≥0∞) (gaussianReal 0 v) := by
      simpa using memLp_id_gaussianReal (μ := 0) (v := v) (k : ℝ≥0)
    have h1 := h0.integrable_norm_pow hk.ne'
    refine h1.mono' (measurable_id.pow_const k).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp

lemma gauss_m1 (v : ℝ≥0) : ∫ x, x ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal

lemma gauss_m2 (v : ℝ≥0) : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
  have h := variance_eq_integral (X := fun x : ℝ => x) (μ := gaussianReal 0 v)
    measurable_id.aemeasurable
  rw [variance_fun_id_gaussianReal] at h
  simp only [integral_id_gaussianReal, sub_zero] at h
  exact h.symm

lemma gauss_m4 (v : ℝ≥0) : ∫ x, x ^ 4 ∂(gaussianReal 0 v) = c4 * (v : ℝ) ^ 2 := by
  have h' : Measure.map (fun x => Real.sqrt v * x) (gaussianReal 0 1) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt v.coe_nonneg]
  rw [← h']
  erw [integral_map (measurable_const_mul _).aemeasurable
    (measurable_id.pow_const 4).aestronglyMeasurable]
  change (∫ x : ℝ, (Real.sqrt v * x)^4 ∂(gaussianReal 0 1)) = _
  simp only [mul_pow]
  rw [integral_const_mul]
  have h4 : Real.sqrt v ^ 4 = (v : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt v.coe_nonneg]
  rw [h4, c4]
  ring

section Prob

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

/-- The past σ-algebra. -/
def Past (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ u, ⨆ (_ : u ≤ t), MeasurableSpace.comap (B u) inferInstance

lemma past_le (hm : ∀ t, Measurable (B t)) (t : ℝ≥0) : Past B t ≤ mΩ :=
  iSup₂_le fun u _ => (hm u).comap_le

lemma past_mono {s t : ℝ≥0} (h : s ≤ t) : Past B s ≤ Past B t :=
  iSup₂_le fun u hu => le_iSup₂_of_le u (hu.trans h) le_rfl

lemma meas_B_past {u t : ℝ≥0} (h : u ≤ t) : Measurable[Past B t] (B u) := by
  have h1 : MeasurableSpace.comap (B u) inferInstance ≤ Past B t := le_iSup₂_of_le u h le_rfl
  exact (comap_measurable (B u)).mono h1 le_rfl

lemma inc_meas (hB : IsBrownianMotion P B) (s t : ℝ≥0) :
    Measurable (fun ω => B t ω - B s ω) :=
  (hB.1 t).sub (hB.1 s)

lemma inc_integral (hB : IsBrownianMotion P B) {s t : ℝ≥0} (hst : s ≤ t) {F : ℝ → ℝ}
    (hF : Measurable F) :
    ∫ ω, F (B t ω - B s ω) ∂P = ∫ x, F x ∂(gaussianReal 0 (t - s)) := by
  rw [← hB.2.2.1 s t hst, integral_map (inc_meas hB s t).aemeasurable hF.aestronglyMeasurable]

lemma inc_integrable_pow (hB : IsBrownianMotion P B) {s t : ℝ≥0} (hst : s ≤ t) (k : ℕ) :
    Integrable (fun ω => (B t ω - B s ω) ^ k) P := by
  have h := gauss_integrable_pow (t - s) k
  rw [← hB.2.2.1 s t hst] at h
  exact h.comp_measurable (inc_meas hB s t)

lemma inc_memLp_two (hB : IsBrownianMotion P B) {s t : ℝ≥0} (hst : s ≤ t) :
    MemLp (fun ω => B t ω - B s ω) 2 P :=
  (memLp_two_iff_integrable_sq (inc_meas hB s t).aestronglyMeasurable).2
    (inc_integrable_pow hB hst 2)

lemma inc_m2 (hB : IsBrownianMotion P B) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (B t ω - B s ω) ^ 2 ∂P = (t : ℝ) - s := by
  rw [inc_integral hB hst (F := fun x => x ^ 2) (measurable_id.pow_const 2), gauss_m2,
    NNReal.coe_sub hst]

lemma inc_m4 (hB : IsBrownianMotion P B) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (B t ω - B s ω) ^ 4 ∂P = c4 * ((t : ℝ) - s) ^ 2 := by
  rw [inc_integral hB hst (F := fun x => x ^ 4) (measurable_id.pow_const 4), gauss_m4,
    NNReal.coe_sub hst]

/-- Factorisation of expectations: an increment is independent of the past. -/
lemma integral_inc_mul (hB : IsBrownianMotion P B) {s t : ℝ≥0} (hst : s ≤ t) {Y : Ω → ℝ}
    (hY : Measurable[Past B s] Y) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ ω, F (B t ω - B s ω) * Y ω ∂P
      = (∫ x, F x ∂(gaussianReal 0 (t - s))) * ∫ ω, Y ω ∂P := by
  have hmeas := inc_meas hB s t
  have hY' : Measurable Y := hY.mono (past_le hB.1 s) le_rfl
  have hind : IndepFun (fun ω => B t ω - B s ω) Y P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (hB.2.2.2 s t hst) hY.comap_le
  have h2 : IndepFun (F ∘ fun ω => B t ω - B s ω) (id ∘ Y) P := hind.comp hF measurable_id
  have h3 := h2.integral_mul_eq_mul_integral (hF.comp hmeas).aestronglyMeasurable
    hY'.aestronglyMeasurable
  rw [← inc_integral hB hst hF]
  simpa using h3

lemma integral_inc_mul_zero (hB : IsBrownianMotion P B) {s t : ℝ≥0} (hst : s ≤ t) {Y : Ω → ℝ}
    (hY : Measurable[Past B s] Y) :
    ∫ ω, (B t ω - B s ω) * Y ω ∂P = 0 := by
  have h := integral_inc_mul hB hst hY (F := id) measurable_id
  simpa [gauss_m1] using h

lemma integral_inc_sq_mul (hB : IsBrownianMotion P B) {s t : ℝ≥0} (hst : s ≤ t) {Y : Ω → ℝ}
    (hY : Measurable[Past B s] Y) :
    ∫ ω, (B t ω - B s ω) ^ 2 * Y ω ∂P = ((t : ℝ) - s) * ∫ ω, Y ω ∂P := by
  have h := integral_inc_mul hB hst hY (F := fun x => x ^ 2) (measurable_id.pow_const 2)
  rw [gauss_m2, NNReal.coe_sub hst] at h
  exact h

lemma inc_cheb (hB : IsBrownianMotion P B) {s t : ℝ≥0} (hst : s ≤ t) {ρ : ℝ} (hρ : 0 < ρ) :
    P.real {ω | ρ < |B t ω - B s ω|} ≤ ((t : ℝ) - s) / ρ ^ 2 := by
  have h := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => (B t ω - B s ω) ^ 2)
    (ae_of_all _ fun ω => sq_nonneg _) (inc_integrable_pow hB hst 2) (ρ ^ 2)
  rw [inc_m2 hB hst] at h
  have hsub : {ω | ρ < |B t ω - B s ω|} ⊆ {ω | ρ ^ 2 ≤ (B t ω - B s ω) ^ 2} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    calc ρ ^ 2 ≤ |B t ω - B s ω| ^ 2 := pow_le_pow_left₀ hρ.le hω.le 2
      _ = (B t ω - B s ω) ^ 2 := sq_abs _
  have h2 := measureReal_mono (μ := P) hsub
  rw [le_div_iff₀ (pow_pos hρ 2)]
  nlinarith [pow_pos hρ 2]

/-! ## Sums of simple integrands -/

/-- Riemann-type sum of a simple integrand along the times `τ`. -/
def rsum (B : ℝ≥0 → Ω → ℝ) (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range N, a i ω * (B (τ (i + 1)) ω - B (τ i) ω)

lemma rsum_zero (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ) : rsum B τ a 0 = fun _ => 0 := by
  funext ω; simp [rsum]

lemma rsum_succ (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ) (N : ℕ) :
    rsum B τ a (N + 1)
      = fun ω => rsum B τ a N ω + a N ω * (B (τ (N + 1)) ω - B (τ N) ω) := by
  funext ω; exact Finset.sum_range_succ _ _

variable {τ : ℕ → ℝ≥0} {a a' : ℕ → Ω → ℝ}

lemma rsum_meas (hτ : Monotone τ) (ha : ∀ i, Measurable[Past B (τ i)] (a i)) (N : ℕ) :
    Measurable[Past B (τ N)] (rsum B τ a N) := by
  induction N with
  | zero => rw [rsum_zero]; exact measurable_const
  | succ N ih =>
    rw [rsum_succ]
    have hle := past_mono (B := B) (hτ (Nat.le_succ N))
    exact (ih.mono hle le_rfl).add (((ha N).mono hle le_rfl).mul
      ((meas_B_past le_rfl).sub (meas_B_past (hτ (Nat.le_succ N)))))

lemma memLp_bdd_mul {f g : Ω → ℝ} {C : ℝ} (hg : MemLp g 2 P) (hf : Measurable f)
    (hC : ∀ ω, |f ω| ≤ C) : MemLp (fun ω => f ω * g ω) 2 P := by
  refine hg.of_le_mul (c := C) (hf.aestronglyMeasurable.mul hg.1) (ae_of_all _ fun ω => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC ω) (abs_nonneg _)

lemma int_mul_L2 {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω => f ω * g ω) P := hf.integrable_mul hg

lemma rsum_memLp (hB : IsBrownianMotion P B) (hτ : Monotone τ)
    (ha : ∀ i, Measurable[Past B (τ i)] (a i)) {C : ℝ} (hC : ∀ i ω, |a i ω| ≤ C) (N : ℕ) :
    MemLp (rsum B τ a N) 2 P := by
  induction N with
  | zero => rw [rsum_zero]; exact memLp_const 0
  | succ N ih =>
    rw [rsum_succ]
    exact ih.add (memLp_bdd_mul (inc_memLp_two hB (hτ (Nat.le_succ N)))
      ((ha N).mono (past_le hB.1 _) le_rfl) (hC N))

lemma rsum_inner (hB : IsBrownianMotion P B) (hτ : Monotone τ)
    (ha : ∀ i, Measurable[Past B (τ i)] (a i)) (ha' : ∀ i, Measurable[Past B (τ i)] (a' i))
    {C C' : ℝ} (hC : ∀ i ω, |a i ω| ≤ C) (hC' : ∀ i ω, |a' i ω| ≤ C') (N : ℕ) :
    ∫ ω, rsum B τ a N ω * rsum B τ a' N ω ∂P
      = ∑ i ∈ Finset.range N, (∫ ω, a i ω * a' i ω ∂P) * ((τ (i + 1) : ℝ) - τ i) := by
  induction N with
  | zero => simp [rsum]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hst := hτ (Nat.le_succ N)
    have hT := rsum_memLp hB hτ ha hC N
    have hT' := rsum_memLp hB hτ ha' hC' N
    have hTm := rsum_meas hτ ha N
    have hTm' := rsum_meas hτ ha' N
    have hX := inc_memLp_two hB hst
    have hXm := inc_meas hB (τ N) (τ (N + 1))
    have ham : Measurable (a N) := (ha N).mono (past_le hB.1 _) le_rfl
    have ham' : Measurable (a' N) := (ha' N).mono (past_le hB.1 _) le_rfl
    have e1 : ∫ ω, (B (τ (N + 1)) ω - B (τ N) ω) * (rsum B τ a N ω * a' N ω) ∂P = 0 :=
      integral_inc_mul_zero hB hst (hTm.mul (ha' N))
    have e2 : ∫ ω, (B (τ (N + 1)) ω - B (τ N) ω) * (a N ω * rsum B τ a' N ω) ∂P = 0 :=
      integral_inc_mul_zero hB hst ((ha N).mul hTm')
    have e3 : ∫ ω, (B (τ (N + 1)) ω - B (τ N) ω) ^ 2 * (a N ω * a' N ω) ∂P
        = ((τ (N + 1) : ℝ) - τ N) * ∫ ω, a N ω * a' N ω ∂P :=
      integral_inc_sq_mul hB hst ((ha N).mul (ha' N))
    have i1 : Integrable (fun ω => rsum B τ a N ω * rsum B τ a' N ω) P := int_mul_L2 hT hT'
    have i2 : Integrable
        (fun ω => (B (τ (N + 1)) ω - B (τ N) ω) * (rsum B τ a N ω * a' N ω)) P :=
      int_mul_L2 hX (by
        have := memLp_bdd_mul hT ham' (hC' N)
        simpa [mul_comm] using this)
    have i3 : Integrable
        (fun ω => (B (τ (N + 1)) ω - B (τ N) ω) * (a N ω * rsum B τ a' N ω)) P :=
      int_mul_L2 hX (memLp_bdd_mul hT' ham (hC N))
    have i4 : Integrable
        (fun ω => (B (τ (N + 1)) ω - B (τ N) ω) ^ 2 * (a N ω * a' N ω)) P := by
      have hsq := inc_integrable_pow hB hst 2
      refine (hsq.const_mul (|C| * |C'|)).mono'
        ((hXm.pow_const 2).mul (ham.mul ham')).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul ((hC N ω).trans (le_abs_self _))
        ((hC' N ω).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _)
    have hexp : (fun ω => rsum B τ a (N + 1) ω * rsum B τ a' (N + 1) ω)
        = fun ω => rsum B τ a N ω * rsum B τ a' N ω
          + (B (τ (N + 1)) ω - B (τ N) ω) * (rsum B τ a N ω * a' N ω)
          + (B (τ (N + 1)) ω - B (τ N) ω) * (a N ω * rsum B τ a' N ω)
          + (B (τ (N + 1)) ω - B (τ N) ω) ^ 2 * (a N ω * a' N ω) := by
      funext ω
      rw [rsum_succ, rsum_succ]
      ring
    rw [hexp]
    erw [integral_add ((i1.add i2).add i3) i4, integral_add (i1.add i2) i3,
      integral_add i1 i2, e1, e2, e3]
    ring

lemma rsum_orth (hB : IsBrownianMotion P B) (hτ : Monotone τ)
    (ha : ∀ i, Measurable[Past B (τ i)] (a i)) {C : ℝ} (hC : ∀ i ω, |a i ω| ≤ C)
    {Θ : Ω → ℝ} (hΘ : Measurable[Past B (τ 0)] Θ) {CΘ : ℝ} (hΘb : ∀ ω, |Θ ω| ≤ CΘ) (N : ℕ) :
    ∫ ω, Θ ω * rsum B τ a N ω ∂P = 0 := by
  induction N with
  | zero => simp [rsum]
  | succ N ih =>
    have hst := hτ (Nat.le_succ N)
    have hΘN : Measurable[Past B (τ N)] Θ := hΘ.mono (past_mono (hτ (Nat.zero_le N))) le_rfl
    have hΘm : Measurable Θ := hΘ.mono (past_le hB.1 _) le_rfl
    have ham : Measurable (a N) := (ha N).mono (past_le hB.1 _) le_rfl
    have hT := rsum_memLp hB hτ ha hC N
    have hX := inc_memLp_two hB hst
    have e1 : ∫ ω, (B (τ (N + 1)) ω - B (τ N) ω) * (Θ ω * a N ω) ∂P = 0 :=
      integral_inc_mul_zero hB hst (hΘN.mul (ha N))
    have i1 : Integrable (fun ω => Θ ω * rsum B τ a N ω) P :=
      (memLp_bdd_mul hT hΘm hΘb).integrable (by norm_num)
    have i2 : Integrable (fun ω => (B (τ (N + 1)) ω - B (τ N) ω) * (Θ ω * a N ω)) P :=
      int_mul_L2 hX (by
        have := memLp_bdd_mul (memLp_const (1 : ℝ) (μ := P) (p := 2)) (hΘm.mul ham)
          (C := |CΘ| * |C|) (fun ω => by
            rw [Pi.mul_apply, abs_mul]
            exact mul_le_mul ((hΘb ω).trans (le_abs_self _)) ((hC N ω).trans (le_abs_self _))
              (abs_nonneg _) (abs_nonneg _))
        simpa using this)
    have hexp : (fun ω => Θ ω * rsum B τ a (N + 1) ω)
        = fun ω => Θ ω * rsum B τ a N ω
          + (B (τ (N + 1)) ω - B (τ N) ω) * (Θ ω * a N ω) := by
      funext ω
      rw [rsum_succ]
      ring
    rw [hexp, integral_add i1 i2, ih, e1, add_zero]

lemma rsum_const (τ : ℕ → ℝ≥0) (Θ : Ω → ℝ) (N : ℕ) (ω : Ω) :
    rsum B τ (fun _ => Θ) N ω = Θ ω * (B (τ N) ω - B (τ 0) ω) := by
  unfold rsum
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => B (τ i) ω)]

/-! ## Maximal inequality -/

/-- Exceedance sets. -/
def exc (B : ℝ≥0 → Ω → ℝ) (τ : ℕ → ℝ≥0) (ρ : ℝ) : ℕ → Set Ω
  | 0 => ∅
  | (N + 1) => exc B τ ρ N ∪ {ω | ρ < |B (τ (N + 1)) ω - B (τ 0) ω|}

lemma mem_exc_iff {ρ : ℝ} {N : ℕ} {ω : Ω} :
    ω ∈ exc B τ ρ N ↔ ∃ k, 1 ≤ k ∧ k ≤ N ∧ ρ < |B (τ k) ω - B (τ 0) ω| := by
  induction N with
  | zero =>
    simp only [exc, Set.mem_empty_iff_false, false_iff]
    rintro ⟨k, h1, h2, -⟩
    omega
  | succ N ih =>
    simp only [exc, Set.mem_union, ih, Set.mem_setOf_eq]
    constructor
    · rintro (⟨k, h1, h2, h3⟩ | h)
      · exact ⟨k, h1, by omega, h3⟩
      · exact ⟨N + 1, by omega, le_rfl, h⟩
    · rintro ⟨k, h1, h2, h3⟩
      rcases Nat.lt_or_ge k (N + 1) with h | h
      · exact Or.inl ⟨k, h1, by omega, h3⟩
      · have : k = N + 1 := by omega
        subst this
        exact Or.inr h3

lemma exc_meas (hτ : Monotone τ) (ρ : ℝ) (N : ℕ) : MeasurableSet[Past B (τ N)] (exc B τ ρ N) := by
  induction N with
  | zero => exact @MeasurableSet.empty _ (Past B (τ 0))
  | succ N ih =>
    have hle := past_mono (B := B) (hτ (Nat.le_succ N))
    refine MeasurableSet.union (hle _ ih) ?_
    letI : MeasurableSpace Ω := Past B (τ (N + 1))
    have hm : Measurable[Past B (τ (N + 1))] (fun ω => |B (τ (N + 1)) ω - B (τ 0) ω|) :=
      ((meas_B_past le_rfl).sub (meas_B_past (hτ (Nat.zero_le _)))).abs
    exact measurableSet_lt measurable_const hm

lemma exc_bound (hB : IsBrownianMotion P B) (hτ : Monotone τ) {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) :
    ρ ^ 4 * P.real (exc B τ ρ N) ≤ ∫ ω in exc B τ ρ N, (B (τ N) ω - B (τ 0) ω) ^ 4 ∂P := by
  induction N with
  | zero => simp [exc]
  | succ N ih =>
    have hst := hτ (Nat.le_succ N)
    have h0N := hτ (Nat.zero_le N)
    have h0N' := hτ (Nat.zero_le (N + 1))
    set G := exc B τ ρ N with hG
    set H := {ω | ρ < |B (τ (N + 1)) ω - B (τ 0) ω|} \ G with hH
    have hGp : MeasurableSet[Past B (τ N)] G := exc_meas hτ ρ N
    have hGm : MeasurableSet G := past_le hB.1 _ _ hGp
    have hEm : MeasurableSet {ω | ρ < |B (τ (N + 1)) ω - B (τ 0) ω|} :=
      measurableSet_lt measurable_const (inc_meas hB _ _).abs
    have hHm : MeasurableSet H := hEm.diff hGm
    have hunion : exc B τ ρ (N + 1) = G ∪ H := by
      rw [hH, Set.union_diff_self]; rfl
    have hdisj : Disjoint G H := Set.disjoint_sdiff_right
    have int4 := inc_integrable_pow hB h0N 4
    have int4' := inc_integrable_pow hB h0N' 4
    have intX4 := inc_integrable_pow hB hst 4
    rw [hunion, setIntegral_union hdisj hHm int4'.integrableOn int4'.integrableOn,
      measureReal_union hdisj hHm, mul_add]
    have h1 : ρ ^ 4 * P.real H ≤ ∫ ω in H, (B (τ (N + 1)) ω - B (τ 0) ω) ^ 4 ∂P := by
      have := setIntegral_mono_on (μ := P) (f := fun _ => ρ ^ 4)
        (g := fun ω => (B (τ (N + 1)) ω - B (τ 0) ω) ^ 4) (s := H)
        (integrable_const _).integrableOn int4'.integrableOn hHm (fun ω hω => by
          have h := hω.1
          simp only [Set.mem_setOf_eq] at h
          have h4 : |B (τ (N + 1)) ω - B (τ 0) ω| ^ 4 = (B (τ (N + 1)) ω - B (τ 0) ω) ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
          rw [← h4]
          exact pow_le_pow_left₀ hρ.le h.le 4)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at this
      exact this
    have h2 : ∫ ω in G, (B (τ N) ω - B (τ 0) ω) ^ 4 ∂P
        ≤ ∫ ω in G, (B (τ (N + 1)) ω - B (τ 0) ω) ^ 4 ∂P := by
      have hS3 : Measurable[Past B (τ N)] (fun ω => (B (τ N) ω - B (τ 0) ω) ^ 3) :=
        ((meas_B_past le_rfl).sub (meas_B_past h0N)).pow_const 3
      have hzero : ∫ ω in G, (B (τ (N + 1)) ω - B (τ N) ω) * (B (τ N) ω - B (τ 0) ω) ^ 3 ∂P
          = 0 := by
        rw [← integral_indicator hGm]
        have := integral_inc_mul_zero hB hst (hS3.indicator hGp)
        rw [← this]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        by_cases hω : ω ∈ G <;> simp [Set.indicator, hω]
      have i3 : Integrable
          (fun ω => (B (τ (N + 1)) ω - B (τ N) ω) * (B (τ N) ω - B (τ 0) ω) ^ 3) P := by
        refine (int4.add intX4).mono'
          ((inc_meas hB _ _).mul ((inc_meas hB _ _).pow_const 3)).aestronglyMeasurable
          (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        set x := |B (τ (N + 1)) ω - B (τ N) ω| with hx
        set y := |B (τ N) ω - B (τ 0) ω| with hy
        have hx0 : 0 ≤ x := abs_nonneg _
        have hy0 : 0 ≤ y := abs_nonneg _
        have e1 : (B (τ N) ω - B (τ 0) ω) ^ 4 = y ^ 4 := by
          rw [hy, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
        have e2 : (B (τ (N + 1)) ω - B (τ N) ω) ^ 4 = x ^ 4 := by
          rw [hx, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
        simp only [Pi.add_apply, e1, e2]
        rcases le_total x y with h | h
        · have : x * y ^ 3 ≤ y * y ^ 3 := mul_le_mul_of_nonneg_right h (by positivity)
          nlinarith [pow_nonneg hx0 4]
        · have : x * y ^ 3 ≤ x * x ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 h 3) hx0
          nlinarith [pow_nonneg hy0 4]
      have hlow : ∫ ω in G, ((B (τ N) ω - B (τ 0) ω) ^ 4
            + 4 * ((B (τ (N + 1)) ω - B (τ N) ω) * (B (τ N) ω - B (τ 0) ω) ^ 3)) ∂P
          ≤ ∫ ω in G, (B (τ (N + 1)) ω - B (τ 0) ω) ^ 4 ∂P := by
        refine setIntegral_mono_on (int4.add (i3.const_mul 4)).integrableOn int4'.integrableOn hGm
          (fun ω _ => ?_)
        have : B (τ (N + 1)) ω - B (τ 0) ω
            = (B (τ N) ω - B (τ 0) ω) + (B (τ (N + 1)) ω - B (τ N) ω) := by ring
        rw [this]
        nlinarith [sq_nonneg ((B (τ (N + 1)) ω - B (τ N) ω)
          * ((B (τ (N + 1)) ω - B (τ N) ω) + 2 * (B (τ N) ω - B (τ 0) ω))),
          sq_nonneg ((B (τ (N + 1)) ω - B (τ N) ω) * (B (τ N) ω - B (τ 0) ω))]
      rw [integral_add int4.integrableOn (i3.const_mul 4).integrableOn, integral_const_mul,
        hzero] at hlow
      linarith
    linarith

lemma exc_prob (hB : IsBrownianMotion P B) (hτ : Monotone τ) {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) :
    P.real (exc B τ ρ N) ≤ c4 * ((τ N : ℝ) - τ 0) ^ 2 / ρ ^ 4 := by
  have h := exc_bound hB hτ hρ N
  have int4 := inc_integrable_pow hB (hτ (Nat.zero_le N)) 4
  have h2 : ∫ ω in exc B τ ρ N, (B (τ N) ω - B (τ 0) ω) ^ 4 ∂P
      ≤ ∫ ω, (B (τ N) ω - B (τ 0) ω) ^ 4 ∂P :=
    setIntegral_le_integral int4 (ae_of_all _ fun ω => by positivity)
  rw [inc_m4 hB (hτ (Nat.zero_le N))] at h2
  rw [le_div_iff₀ (pow_pos hρ 4)]
  linarith

end Prob

end OMA.P435897

namespace OMA.P435897
noncomputable def primitive (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ r in (0 : ℝ)..x, h r

lemma hasDerivAt_primitive {h : ℝ → ℝ} (hh : Continuous h) (x : ℝ) :
    HasDerivAt (primitive h) (h x) x := (hh.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma continuous_primitive {h : ℝ → ℝ} (hh : Continuous h) : Continuous (primitive h) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_primitive hh x).continuousAt

lemma regular_of_derivatives {f g h : ℝ → ℝ} (hh : Continuous h)
    (df : ∀ x, HasDerivAt f (g x) x) (dg : ∀ x, HasDerivAt g (h x) x) :
    ContDiff ℝ 2 f ∧ deriv f = g ∧ deriv (deriv f) = h := by
  have ef : deriv f = g := funext fun x => (df x).deriv
  have eg : deriv g = h := funext fun x => (dg x).deriv
  refine ⟨?_, ef, ef ▸ eg⟩
  apply (contDiff_succ_iff_deriv (n := 1)).mpr
  refine ⟨fun x => (df x).differentiableAt, by simp, ?_⟩
  rw [ef, contDiff_one_iff_deriv, eg]
  exact ⟨fun x => (dg x).differentiableAt, hh⟩

lemma affine_of_chords {F : ℝ → ℝ}
    (hc : ∀ a x b : ℝ, a < x → x < b →
      (b-a)*F x = (b-x)*F a + (x-a)*F b) (x : ℝ) :
    F x = F 0 + (F 1 - F 0) * x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have := hc x 0 1 hx zero_lt_one
    linarith
  · ring
  · rcases lt_trichotomy x 1 with h | rfl | h
    · have := hc 0 x 1 hx h
      linarith
    · ring
    · have := hc 0 1 x zero_lt_one h
      linarith

lemma twice_primitive_add_affine {f h : ℝ → ℝ} (hh : Continuous h)
    (hc : ∀ a x b : ℝ, a < x → x < b →
      (b-a)*(f x - primitive (primitive h) x) =
        (b-x)*(f a - primitive (primitive h) a) + (x-a)*(f b - primitive (primitive h) b)) :
    ContDiff ℝ 2 f ∧ deriv (deriv f) = h := by
  let F := fun x => f x - primitive (primitive h) x
  let c := F 1 - F 0
  have he : f = fun x => primitive (primitive h) x + (F 0 + c*x) := by
    funext x
    have := affine_of_chords (F := F) hc x
    change f x - primitive (primitive h) x = F 0 + c*x at this
    linarith
  have hf x : HasDerivAt f (primitive h x + c) x := by
    rw [he]
    simpa [id_def, Pi.add_def] using (hasDerivAt_primitive (continuous_primitive hh) x).add
      ((hasDerivAt_const x (F 0)).add ((hasDerivAt_id x).const_mul c))
  have hg x : HasDerivAt (fun y => primitive h y + c) (h x) x :=
    (hasDerivAt_primitive hh x).add_const c
  obtain ⟨h1, _, h2⟩ := regular_of_derivatives hh hf hg
  exact ⟨h1,h2⟩
end OMA.P435897

namespace OMA.P435897
open OMA.S_mo_435897
lemma eq_of_ae_at_pos {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianMotion P B) {s : ℝ≥0} (hs : 0 < s) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (he : ∀ᵐ ω ∂P, f (B s ω) = g (B s ω)) : f = g := by
  let D := fun ω => B s ω - B 0 ω
  have hm : Measurable D := (hB.1 s).sub (hB.1 0)
  have hi : IndepFun D (B 0) P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (hB.2.2.2 0 s hs.le)
      (le_iSup₂_of_le 0 le_rfl le_rfl)
  have hd : P.map D = gaussianReal 0 s := by simpa [D] using hB.2.2.1 0 s hs.le
  have hp := hi.symm.map_prod_eq_prod_map_map (hB.1 0).aemeasurable hm.aemeasurable
  rw [hd] at hp
  have ha : ∀ᵐ z : ℝ × ℝ ∂((P.map (B 0)).prod (gaussianReal 0 s)),
      f (z.1 + z.2) = g (z.1 + z.2) := by
    rw [← hp, ae_map_iff ((hB.1 0).prodMk hm).aemeasurable]
    · simpa [D] using he
    · exact measurableSet_eq_fun (hf.measurable.comp (measurable_fst.add measurable_snd))
        (hg.measurable.comp (measurable_fst.add measurable_snd))
  have : IsProbabilityMeasure (P.map (B 0)) := Measure.isProbabilityMeasure_map (hB.1 0).aemeasurable
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod ha).exists
  have hx' := (gaussianReal_absolutelyContinuous' 0 hs.ne').ae_le hx
  have e := (Continuous.ae_eq_iff_eq volume
    (hf.comp (continuous_const.add continuous_id : Continuous fun y : ℝ => x+y))
    (hg.comp (continuous_const.add continuous_id : Continuous fun y : ℝ => x+y))).mp hx'
  funext y
  simpa using congrFun e (y-x)
lemma eq_of_ae_at_one {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianMotion P B) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (he : ∀ᵐ ω ∂P, f (B 1 ω) = g (B 1 ω)) : f = g :=
  eq_of_ae_at_pos hB zero_lt_one hf hg he
end OMA.P435897

namespace OMA.P435897
open OMA.S_mo_435897
section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}
noncomputable def grid (u : ℝ≥0) (n i : ℕ) := u * i / 2^n
lemma monotone_grid (u : ℝ≥0) (n : ℕ) : Monotone (grid u n) :=
  fun i j hij => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) u.coe_nonneg) (by positivity)
lemma grid_zero (u : ℝ≥0) (n : ℕ) : grid u n 0 = 0 := by simp [grid]
lemma grid_last (u : ℝ≥0) (n : ℕ) : grid u n (2^n) = u := by simp [grid]
lemma itoSum_eq_rsum (g : ℝ → ℝ) (u : ℝ≥0) (n : ℕ) :
    itoSum g B u n = rsum B (grid u n) (fun i ω => g (B (grid u n i) ω)) (2^n) := by
  funext ω
  simp [itoSum, rsum, grid, Nat.cast_add]
lemma itoSum_integral_zero (hB : IsBrownianMotion P B) {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) (u : ℝ≥0) (n : ℕ) : ∫ ω, itoSum g B u n ω ∂P = 0 := by
  rw [itoSum_eq_rsum]
  simpa [Function.comp_def] using rsum_orth (B := B) hB (monotone_grid u n)
    (fun i => hg.comp (meas_B_past (B := B) (u := grid u n i) le_rfl))
    (fun i ω => hC _) (Θ := fun _ => (1:ℝ)) measurable_const (CΘ := 1) (by simp) (2^n)
lemma itoSum_isometry (hB : IsBrownianMotion P B) {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) (u : ℝ≥0) (n : ℕ) :
    ∫ ω, (itoSum g B u n ω)^2 ∂P =
      ∑ i ∈ Finset.range (2^n), (∫ ω, (g (B (grid u n i) ω))^2 ∂P) * ((u:ℝ)/2^n) := by
  rw [itoSum_eq_rsum]
  have ha : ∀ i, Measurable[Past B (grid u n i)] (fun ω => g (B (grid u n i) ω)) := fun i => hg.comp (meas_B_past (B := B) (u := grid u n i) le_rfl)
  have hc := fun (i : ℕ) (ω : Ω) => hC (B (grid u n i) ω)
  simp only [sq]
  rw [rsum_inner hB (monotone_grid u n) ha ha hc hc]
  apply Finset.sum_congr rfl
  intro i _
  simp [grid, Nat.cast_add] <;> ring <;> simp
end
end OMA.P435897

namespace OMA.P435897
open OMA.S_mo_435897
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}
def centeredSq (B : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) : ℝ :=
  (B t ω - B s ω)^2 - ((t:ℝ)-s)
lemma centeredSq_m2_le (hB : IsBrownianMotion P B) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (centeredSq B s t ω)^2 ∂P ≤ (2*c4+2)*((t:ℝ)-s)^2 := by
  have int4 := inc_integrable_pow hB hst 4
  have major ω : (centeredSq B s t ω)^2 ≤ 2*(B t ω-B s ω)^4 + 2*((t:ℝ)-s)^2 := by
    unfold centeredSq
    nlinarith [sq_nonneg ((B t ω-B s ω)^2 + ((t:ℝ)-s))]
  have hi := (int4.const_mul 2).add (integrable_const (μ := P) (2*((t:ℝ)-s)^2))
  have hi' : Integrable (fun ω => (centeredSq B s t ω)^2) P :=
    hi.mono' ((((inc_meas hB s t).pow_const 2).sub (measurable_const (a := ((t:ℝ)-s)))).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (centeredSq B s t ω))]
      exact major ω)
  have e := integral_mono hi' hi major
  change _ ≤ ∫ ω, 2*(B t ω-B s ω)^4 + 2*((t:ℝ)-s)^2 ∂P at e
  rw [integral_add (int4.const_mul 2) (integrable_const _), integral_const_mul, inc_m4 hB hst] at e
  simpa [add_mul, mul_assoc] using e

lemma centeredSq_memLp (hB : IsBrownianMotion P B) {s t : ℝ≥0} (hst : s ≤ t) :
    MemLp (centeredSq B s t) 2 P := by
  have h2 : MemLp (fun ω => (B t ω - B s ω)^2) 2 P :=
    (memLp_two_iff_integrable_sq ((inc_meas hB s t).pow_const 2).aestronglyMeasurable).2
      (by simpa only [← pow_mul] using inc_integrable_pow hB hst 4)
  exact h2.sub (memLp_const ((t:ℝ)-s))

lemma centeredSq_mul_zero (hB : IsBrownianMotion P B) {s t : ℝ≥0} (hst : s ≤ t)
    {Y : Ω → ℝ} (hY : Measurable[Past B s] Y) :
    ∫ ω, centeredSq B s t ω * Y ω ∂P = 0 := by
  have e := integral_inc_mul hB hst hY (F := fun x => x^2 - ((t:ℝ)-s))
    (by fun_prop)
  rw [integral_sub (gauss_integrable_pow _ 2) (integrable_const _), gauss_m2,
    NNReal.coe_sub hst] at e
  simpa [centeredSq] using e

end OMA.P435897

namespace OMA.P435897
open OMA.S_mo_435897
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {a : ℕ → Ω → ℝ} {τ : ℕ → ℝ≥0}
def qsum (B : ℝ≥0 → Ω → ℝ) (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | n+1 => fun ω => qsum B τ a n ω + a n ω * centeredSq B (τ n) (τ (n+1)) ω

lemma qsum_meas (ht : Monotone τ) (ha : ∀ i, Measurable[Past B (τ i)] (a i)) (N : ℕ) :
    Measurable[Past B (τ N)] (qsum B τ a N) := by
  induction N with
  | zero => exact measurable_const
  | succ n ih =>
    have hle := past_mono (B := B) (ht (Nat.le_succ n))
    exact (ih.mono hle le_rfl).add (((ha n).mono hle le_rfl).mul
      ((((meas_B_past le_rfl).sub (meas_B_past (ht (Nat.le_succ n)))).pow_const 2).sub measurable_const))

lemma qsum_memLp (hB : IsBrownianMotion P B) (ht : Monotone τ)
    (ha : ∀ i, Measurable[Past B (τ i)] (a i)) {C : ℝ} (hc : ∀ i ω, |a i ω| ≤ C) (N : ℕ) :
    MemLp (qsum B τ a N) 2 P := by
  induction N with
  | zero => exact memLp_const 0
  | succ n ih => exact ih.add (memLp_bdd_mul (centeredSq_memLp hB (ht (Nat.le_succ n)))
      ((ha n).mono (past_le hB.1 _) le_rfl) (hc n))

lemma qsum_m2_le (hB : IsBrownianMotion P B) (ht : Monotone τ)
    (ha : ∀ i, Measurable[Past B (τ i)] (a i)) {C : ℝ} (hc : ∀ i ω, |a i ω| ≤ C) (N : ℕ) :
    ∫ ω, (qsum B τ a N ω)^2 ∂P ≤ C^2 * (2*c4+2) *
      ∑ i ∈ Finset.range N, ((τ (i+1):ℝ)-τ i)^2 := by
  induction N with
  | zero => simp [qsum]
  | succ n ih =>
    let S := qsum B τ a n
    let Z := centeredSq B (τ n) (τ (n+1))
    have hz : MemLp Z 2 P := centeredSq_memLp hB (ht (Nat.le_succ n))
    have hs : MemLp S 2 P := qsum_memLp hB ht ha hc n
    have hm := (ha n).mono (past_le hB.1 _) le_rfl
    have hv := memLp_bdd_mul hz hm (hc n)
    have hcov : ∫ ω, Z ω * (a n ω * S ω) ∂P = 0 :=
      centeredSq_mul_zero hB (ht (Nat.le_succ n)) ((ha n).mul (qsum_meas ht ha n))
    have hi := hz.integrable_mul (memLp_bdd_mul hs hm (hc n))
    have he : (fun ω => (qsum B τ a (n+1) ω)^2) =
        fun ω => S ω ^ 2 + 2*(Z ω * (a n ω * S ω)) + (a n ω * Z ω)^2 := by
      funext ω; change (_ + _) ^ 2 = _; dsimp [S,Z]; ring
    rw [he]
    erw [integral_add (hs.integrable_sq.add (hi.const_mul 2)) hv.integrable_sq,
      integral_add hs.integrable_sq (hi.const_mul 2), integral_const_mul, hcov]
    have hb : ∫ ω, (a n ω * Z ω)^2 ∂P ≤ C^2*∫ ω, (Z ω)^2 ∂P := by
      rw [← integral_const_mul]
      apply integral_mono hv.integrable_sq (hz.integrable_sq.const_mul _)
      intro ω
      change (a n ω * Z ω)^2 ≤ _
      rw [mul_pow]
      have h := pow_le_pow_left₀ (abs_nonneg _) (hc n ω) 2
      rw [sq_abs] at h
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    have hbound := mul_le_mul_of_nonneg_left (centeredSq_m2_le hB (ht (Nat.le_succ n))) (sq_nonneg C)
    change _ ≤ C^2 * ((2*c4+2)*_) at hbound
    rw [Finset.sum_range_succ, mul_add]
    change ∫ ω, (S ω)^2 ∂P ≤ _ at ih
    linarith [hb.trans hbound]
end OMA.P435897

namespace OMA.P435897
open OMA.S_mo_435897
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}
lemma grid_step (u : ℝ≥0) (n i : ℕ) :
    (grid u n (i+1) : ℝ) - grid u n i = (u:ℝ)/2^n := by
  simp [grid, Nat.cast_add]
  ring

lemma qsum_dyadic_m2 (hB : IsBrownianMotion P B) (u : ℝ≥0) (a : ℕ → ℕ → Ω → ℝ)
    {C : ℝ} (hc : ∀ n i ω, |a n i ω| ≤ C)
    (ha : ∀ n i, Measurable[Past B (grid u n i)] (a n i)) (n : ℕ) :
    ∫ ω, (qsum B (grid u n) (a n) (2^n) ω)^2 ∂P ≤ C^2 * (2*c4+2) * (u:ℝ)^2 / 2^n := by
  have e := qsum_m2_le hB (monotone_grid u n) (ha n) (hc n) (2^n)
  simp only [grid_step, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat] at e
  convert e using 1
  field_simp
  <;> ring

lemma ae_tendsto_zero_of_geometric_m2 {X : ℕ → Ω → ℝ} {M : ℝ}
    (hi : ∀ n, Integrable (fun ω => (X n ω)^2) P)
    (hb : ∀ n, ∫ ω, (X n ω)^2 ∂P ≤ M/2^n) :
    ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 0) := by
  have small (r : ℝ) (hr : 0 < r) :
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ {w | r^2 ≤ (X n w)^2} := by
    apply ae_eventually_notMem
    have h n := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => (X n ω)^2)
      (ae_of_all _ fun ω => sq_nonneg _) (hi n) (r^2)
    have hle n : P.real {ω | r^2 ≤ (X n ω)^2} ≤ (M/r^2)*(1/2)^n := by
      rw [div_pow, one_pow, ← div_eq_mul_one_div, div_div, mul_comm (r^2), ← div_div]
      apply (le_div_iff₀ (sq_pos_of_pos hr)).2
      linarith [hb n, h n]
    have hs := (summable_geometric_two.mul_left (M/r^2)).of_nonneg_of_le
      (fun n => measureReal_nonneg) hle
    have he := ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg (μ := P)
      (s := {ω | r^2 ≤ (X n ω)^2})) hs
    simp_rw [ofReal_measureReal (measure_ne_top P _)] at he
    rw [← he]
    exact ENNReal.ofReal_ne_top
  have hall := ae_all_iff.mpr (fun k : ℕ => small (1/((k:ℝ)+1)) (by positivity))
  filter_upwards [hall] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k] with n hn
  change ¬ _ ≤ _ at hn
  rw [Real.dist_eq, sub_zero]
  have rpos : 0 < 1 / ((k:ℝ)+1) := by positivity
  have hlt : |X n ω| < 1/((k:ℝ)+1) := by nlinarith [lt_of_not_ge hn, sq_abs (X n ω), abs_nonneg (X n ω)]
  exact hlt.trans hk

/-- The second moments on dyadic grids are summable, so the centered sums vanish almost surely. -/
lemma ae_qsum_dyadic (hB : IsBrownianMotion P B) (u : ℝ≥0) (a : ℕ → ℕ → Ω → ℝ)
    {C : ℝ} (hc : ∀ n i ω, |a n i ω| ≤ C)
    (ha : ∀ n i, Measurable[Past B (grid u n i)] (a n i)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => qsum B (grid u n) (a n) (2^n) ω) atTop (𝓝 0) :=
  ae_tendsto_zero_of_geometric_m2
    (fun n => (qsum_memLp hB (monotone_grid u n) (ha n) (hc n) (2^n)).integrable_sq)
    (qsum_dyadic_m2 hB u a hc ha)
end OMA.P435897

namespace OMA.P435897
open OMA.S_mo_435897
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}
lemma qsum_eq_sum (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    qsum B τ a N ω = ∑ i ∈ Finset.range N, a i ω * centeredSq B (τ i) (τ (i+1)) ω := by
  induction N with
  | zero => simp [qsum]
  | succ n ih => simp only [qsum, ih, Finset.sum_range_succ]

lemma grid_le (u : ℝ≥0) {n i : ℕ} (hi : i ≤ 2^n) : grid u n i ≤ u := by
  simpa only [grid_last] using monotone_grid u n hi

/-- On each continuous path, clipping at some integer leaves every dyadic sum unchanged. -/
lemma ae_qsum_continuous (hB : IsBrownianMotion P B) (u : ℝ≥0) {w : ℝ → ℝ} (hw : Continuous w) :
    ∀ᵐ ω ∂P, Tendsto (fun n => qsum B (grid u n)
      (fun i z => w (B (grid u n i) z)) (2^n) ω) atTop (𝓝 0) := by
  let clip (k : ℕ) (x : ℝ) := max (-(k:ℝ)) (min (k:ℝ) (w x))
  have hclip k : Continuous (clip k) :=
    continuous_const.max (continuous_const.min hw)
  have he (k : ℕ) := ae_qsum_dyadic hB u
    (fun n i z => clip k (B (grid u n i) z)) (C := (k:ℝ))
    (fun n i ω => by
      unfold clip
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (min_le_left _ _)⟩)
    (fun n i => (hclip k).measurable.comp (meas_B_past le_rfl))
  filter_upwards [ae_all_iff.mpr he,hB.2.1] with ω hall hpath
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0:ℝ≥0) u) (f := fun t => w (B t ω)) (hw.comp hpath).continuousOn
  obtain ⟨k,hk⟩ := exists_nat_ge C
  apply (hall k).congr
  intro n
  rw [qsum_eq_sum, qsum_eq_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := (hC (grid u n i) ⟨bot_le,grid_le u (Finset.mem_range.mp hi).le⟩).trans hk
  rw [Real.norm_eq_abs,abs_le] at hh
  simp [clip, min_eq_right hh.2, max_eq_right hh.1]
end OMA.P435897

namespace OMA.P435897
lemma taylor2_point {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x y : ℝ) :
    ∃ z ∈ Set.uIcc x y, f y - f x - deriv f x * (y-x) =
      (1/2:ℝ) * deriv (deriv f) z * (y-x)^2 := by
  by_cases he : x = y
  · subst y; exact ⟨x,Set.left_mem_uIcc,by ring⟩
  obtain ⟨z,hz,h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) he hf.contDiffOn
  refine ⟨z, Set.uIoo_subset_uIcc_self hz, ?_⟩
  have hud := uniqueDiffOn_uIcc he
  rw [show (1:ℕ) = 0+1 from rfl, taylorWithinEval_succ] at h
  simp [iteratedDerivWithin_one, (hf.differentiable (by norm_num) x).derivWithin
    (hud x Set.left_mem_uIcc), taylorWithinEval, taylorWithin, taylorCoeffWithin, iteratedDeriv_succ, Nat.factorial] at h
  linarith
end OMA.P435897

namespace OMA.P435897
open OMA.S_mo_435897
noncomputable def stepDiff (X : ℝ≥0 → ℝ) (u : ℝ≥0) (n i : ℕ) :=
  X (grid u n (i+1)) - X (grid u n i)
noncomputable def squares (X : ℝ≥0 → ℝ) (u : ℝ≥0) (n : ℕ) :=
  ∑ i ∈ Finset.range (2^n), (stepDiff X u n i)^2
lemma mesh_tendsto (u : ℝ≥0) : Tendsto (fun n : ℕ => (u:ℝ)/2^n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

lemma grid_mem (u : ℝ≥0) {n i : ℕ} (hi : i ≤ 2^n) : grid u n i ∈ Set.Icc (0:ℝ≥0) u :=
  ⟨bot_le, grid_le u hi⟩

lemma grid_small {X : ℝ≥0 → ℝ} (hX : Continuous X) (u : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ i < 2^n, |stepDiff X u n i| < r := by
  obtain ⟨d,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc 0 u) hX.continuousOn) r hr
  filter_upwards [(mesh_tendsto u).eventually_lt_const hd] with n hn
  intro i hi
  apply hδ _ (grid_mem u hi) _ (grid_mem u hi.le)
  change |(grid u n (i+1):ℝ)-grid u n i| < d
  rwa [grid_step, abs_of_nonneg (by positivity : 0 ≤ (u:ℝ)/2^n)]

lemma ae_squares {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianMotion P B) (u : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => squares (fun t => B t ω) u n) atTop (𝓝 (u:ℝ)) := by
  filter_upwards [ae_qsum_continuous hB u (w := fun _ => 1) continuous_const] with ω hw
  have he (n : ℕ) : qsum B (grid u n) (fun _ _ => 1) (2^n) ω =
      squares (fun t => B t ω) u n - u := by
    rw [qsum_eq_sum]
    simp only [one_mul, centeredSq, grid_step, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    unfold squares stepDiff
    field_simp
  simpa only [he, sub_add_cancel, zero_add] using hw.add (tendsto_const_nhds (x := (u:ℝ)))

lemma primitive_increment {w : ℝ → ℝ} (hw : Continuous w) {a b : ℝ} (hab : a ≤ b) :
    ∃ c ∈ Set.Icc a b, primitive w b - primitive w a = w c * (b-a) := by
  rcases hab.eq_or_lt with rfl | h
  · exact ⟨a,⟨le_rfl, le_rfl⟩,by simp⟩
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (primitive w) w h
    (continuous_primitive hw).continuousOn (fun x _ => hasDerivAt_primitive hw x)
  exact ⟨c,⟨hc.1.le, hc.2.le⟩, ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩

lemma riemann_dyadic {w : ℝ → ℝ} (hw : Continuous w) (u : ℝ≥0) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (2^n), w (grid u n i) * ((u:ℝ)/2^n))
      atTop (𝓝 (primitive w u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / ((u:ℝ)+1)
  have heta : 0 < η := by dsimp [η]; positivity
  obtain ⟨d,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (0:ℝ) u) hw.continuousOn) η heta
  filter_upwards [(mesh_tendsto u).eventually_lt_const hd] with n hn
  let L (i : ℕ) : ℝ := grid u n i
  have hstep i : L (i+1)-L i = (u:ℝ)/2^n := grid_step u n i
  have htot : ∑ i ∈ Finset.range (2^n), (primitive w (L (i+1)) - primitive w (L i)) =
      primitive w u := by
    rw [Finset.sum_range_sub (fun i => primitive w (L i))]
    simp [L, grid_last, grid_zero, primitive]
  rw [Real.dist_eq, ← htot, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range (2^n), |w (L i) * ((u:ℝ)/2^n) -
          (primitive w (L (i+1)) - primitive w (L i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (2^n), η * ((u:ℝ)/2^n) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      obtain ⟨c,hc,he⟩ := primitive_increment hw (show L i ≤ L (i+1) from
        NNReal.coe_le_coe.mpr (monotone_grid u n (Nat.le_succ i)))
      have hc0 : 0 ≤ L i := (grid u n i).coe_nonneg
      have hcu : L (i+1) ≤ u := NNReal.coe_le_coe.mpr (grid_le u hi')
      have hdist : dist c (L i) < d := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hc.1)]
        linarith [hc.2, hstep i]
      have hclose := hδ c ⟨hc0.trans hc.1, hc.2.trans hcu⟩ (L i)
        ⟨hc0,hc.1.trans (hc.2.trans hcu)⟩ hdist
      rw [he, hstep, ← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (u:ℝ)/2^n)]
      rw [Real.dist_eq, abs_sub_comm] at hclose
      exact mul_le_mul_of_nonneg_right hclose.le (by positivity)
    _ < ε := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h : (2:ℝ)^n * (η * ((u:ℝ)/2^n)) = η * u := by field_simp
      rw [h]
      dsimp [η]
      have := u.coe_nonneg
      field_simp
      linarith
end OMA.P435897

namespace OMA.P435897
open OMA.S_mo_435897
noncomputable def err (f : ℝ → ℝ) (x y : ℝ) :=
  f y - f x - deriv f x * (y-x) - (1/2:ℝ) * deriv (deriv f) x * (y-x)^2
lemma taylor_uniform {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ {x y : ℝ}, |x| ≤ C → |y| ≤ C → |y-x| < d →
      |err f x y| ≤ ε * (y-x)^2 := by
  have hc : Continuous (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.continuous_deriv (by norm_num)
  obtain ⟨d,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (-C) C) hc.continuousOn) ε hε
  refine ⟨d,hd,?_⟩
  intro x y hx hy hxy
  obtain ⟨z,hz,he⟩ := taylor2_point hf x y
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hz' : z ∈ Set.Icc (-C) C ∧ |z-x| ≤ |y-x| := by
    rcases Set.mem_uIcc.mp hz with h | h
    · exact ⟨⟨hx'.1.trans h.1,h.2.trans hy'.2⟩,by
        rw [abs_of_nonneg (sub_nonneg.mpr h.1), abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
        linarith [h.2]⟩
    · exact ⟨⟨hy'.1.trans h.1,h.2.trans hx'.2⟩,by
        rw [abs_of_nonpos (sub_nonpos.mpr h.2), abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
        linarith [h.1]⟩
  have hdiff := (hδ z hz'.1 x hx' (hz'.2.trans_lt hxy)).le
  change |deriv (deriv f) z - deriv (deriv f) x| ≤ ε at hdiff
  unfold err
  rw [he, show 1/2 * deriv (deriv f) z * (y-x)^2 - 1/2 * deriv (deriv f) x * (y-x)^2 =
    (deriv (deriv f) z - deriv (deriv f) x) * ((y-x)^2/2) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (y-x)^2/2)]
  nlinarith [mul_le_mul_of_nonneg_right hdiff (sq_nonneg (y-x)),
    mul_nonneg (abs_nonneg (deriv (deriv f) z - deriv (deriv f) x)) (sq_nonneg (y-x))]

noncomputable def errSum (f : ℝ → ℝ) (X : ℝ≥0 → ℝ) (u : ℝ≥0) (n : ℕ) :=
  ∑ i ∈ Finset.range (2^n), err f (X (grid u n i)) (X (grid u n (i+1)))

lemma errSum_tendsto {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {X : ℝ≥0 → ℝ} (hX : Continuous X)
    (u : ℝ≥0) (hs : Tendsto (squares X u) atTop (𝓝 (u:ℝ))) :
    Tendsto (errSum f X u) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0:ℝ≥0) u) hX.continuousOn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/((u:ℝ)+1)
  have heta : 0 < η := by dsimp [η]; positivity
  obtain ⟨d,hd,hδ⟩ := taylor_uniform hf C heta
  filter_upwards [grid_small hX u hd, hs.eventually_lt_const (show (u:ℝ) < u+1 by linarith)] with n hn hs'
  rw [Real.dist_eq, sub_zero]
  calc
    _ ≤ ∑ i ∈ Finset.range (2^n), |err f (X (grid u n i)) (X (grid u n (i+1)))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (2^n), η * (stepDiff X u n i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h := Finset.mem_range.mp hi
      exact hδ (hC _ (grid_mem u h.le)) (hC _ (grid_mem u h)) (hn i h)
    _ = η * squares X u n := (Finset.mul_sum ..).symm
    _ < η * ((u:ℝ)+1) := mul_lt_mul_of_pos_left hs' heta
    _ = ε := by dsimp [η]; field_simp

/-- Taylor expansion on the dyadic grid. The three errors are the Taylor remainders,
centered quadratic variation and ordinary time Riemann sums. -/
lemma forward_ito_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianMotion P B) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (u : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => itoSum (deriv f) B u n ω) atTop
      (𝓝 (f (B u ω) - f (B 0 ω) -
        (1/2:ℝ) * ∫ r in (0:ℝ)..(u:ℝ), deriv (deriv f) (B r.toNNReal ω))) := by
  have hc : Continuous (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.continuous_deriv (by norm_num)
  filter_upwards [hB.2.1,ae_squares hB u,ae_qsum_continuous hB u hc] with ω hp hs hq
  let X := fun t => B t ω
  let w := fun r : ℝ => deriv (deriv f) (X r.toNNReal)
  have hw : Continuous w := hc.comp (hp.comp continuous_real_toNNReal)
  have he := errSum_tendsto hf hp u hs
  have hh := riemann_dyadic hw u
  have ht := ((tendsto_const_nhds (x := f (B u ω) - f (B 0 ω))).sub
    ((hq.add hh).const_mul (1/2:ℝ))).sub he
  simp only [zero_add, sub_zero] at ht
  apply ht.congr
  intro n
  have telesc := Finset.sum_range_sub (fun i => f (X (grid u n i))) (2^n)
  rw [grid_zero, grid_last] at telesc
  change f (X u) - f (X 0) - _ - _ = _
  rw [← telesc, qsum_eq_sum, itoSum_eq_rsum, rsum, errSum]
  simp only [centeredSq, grid_step, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [err, w, X]
  ring
end OMA.P435897

namespace OMA.P435897
open OMA.S_mo_435897
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}
lemma itoSum_sub (g k : ℝ → ℝ) (u : ℝ≥0) (n : ℕ) (ω : Ω) :
    itoSum (fun x => g x - k x) B u n ω = itoSum g B u n ω - itoSum k B u n ω := by
  simp [itoSum, sub_mul, Finset.sum_sub_distrib]

lemma sub_in_measure {X Y : ℕ → Ω → ℝ} {a b : Ω → ℝ}
    (hX : TendstoInMeasure P X atTop a) (hY : TendstoInMeasure P Y atTop b) :
    TendstoInMeasure P (fun n ω => X n ω - Y n ω) atTop (fun ω => a ω - b ω) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hX hY ⊢
  intro ε hε
  have he : 0 < ε/2 := by positivity
  apply squeeze_zero (fun _ => measureReal_nonneg)
    (g := fun n => P.real {ω | ε/2 ≤ ‖X n ω - a ω‖} + P.real {ω | ε/2 ≤ ‖Y n ω - b ω‖})
  · intro n
    apply (measureReal_mono (μ := P) (s₂ := {ω | ε/2 ≤ ‖X n ω - a ω‖} ∪ {ω | ε/2 ≤ ‖Y n ω - b ω‖}) ?_).trans
      (measureReal_union_le _ _)
    intro ω hω
    change ε ≤ |X n ω-Y n ω-(a ω-b ω)| at hω
    change ε/2 ≤ |X n ω-a ω| ∨ ε/2 ≤ |Y n ω-b ω|
    by_contra! h
    rw [show X n ω-Y n ω-(a ω-b ω) = (X n ω-a ω)-(Y n ω-b ω) by ring] at hω
    linarith [abs_sub (X n ω-a ω) (Y n ω-b ω),h.1,h.2]
  · simpa only [add_zero] using (hX (ε/2) he).add (hY (ε/2) he)

lemma itoSum_meas (hB : IsBrownianMotion P B) {g : ℝ → ℝ} (hg : Measurable g) (u : ℝ≥0) (n : ℕ) :
    Measurable (itoSum g B u n) := by
  rw [itoSum_eq_rsum]
  exact (rsum_meas (monotone_grid u n) (fun i => hg.comp (meas_B_past le_rfl)) (2^n)).mono
    (past_le hB.1 _) le_rfl

lemma forward_ito (hB : IsBrownianMotion P B) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (u : ℝ≥0) :
    TendstoInMeasure P (fun n => itoSum (deriv f) B u n) atTop (fun ω => f (B u ω) - f (B 0 ω) -
        (1/2:ℝ) * ∫ r in (0:ℝ)..(u:ℝ), deriv (deriv f) (B r.toNNReal ω)) :=
  tendstoInMeasure_of_tendsto_ae
    (fun n => (itoSum_meas hB (hf.continuous_deriv (by norm_num)).measurable u n).aestronglyMeasurable)
    (forward_ito_ae hB hf u)
end OMA.P435897

namespace OMA.P435897
open OMA.S_mo_435897
section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {f g h : ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ}

def Represents (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (q F : ℝ → ℝ) : Prop :=
  ∀ u, TendstoInMeasure P (fun n => itoSum q B u n) atTop (fun ω => F (B u ω) - F (B 0 ω))

/-- Removing a smooth function with second derivative h cancels the time integral. -/
lemma subtract_forward (hB : IsBrownianMotion P B)
    (hT : ∀ u, TendstoInMeasure P (fun n => itoSum g B u n) atTop (I u))
    (hE : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, f (B u ω) = f (B 0 ω) + I u ω
      + (1/2:ℝ) * ∫ r in (0:ℝ)..(u:ℝ), h (B r.toNNReal ω))
    {K : ℝ → ℝ} (hK : ContDiff ℝ 2 K) (hK'' : deriv (deriv K) = h) :
    Represents P B (fun x => g x - deriv K x) (fun x => f x - K x) := by
  intro u
  have hd := sub_in_measure (hT u) (forward_ito hB hK u)
  rw [hK''] at hd
  simp only [← itoSum_sub] at hd
  apply hd.congr_right
  filter_upwards [hE] with ω hω
  linarith [hω u]

end
end OMA.P435897

namespace OMA.P435897
open OMA.S_mo_435897
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}
def shift (B : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) : Ω → ℝ := B (s+t)
lemma itoSum_double (q : ℝ → ℝ) (s : ℝ≥0) (n : ℕ) (ω : Ω) :
    itoSum q B (s+s) (n+1) ω = itoSum q B s n ω + itoSum q (shift B s) s n ω := by
  have first (i : ℕ) : grid (s+s) (n+1) i = grid s n i := by
    unfold grid
    rw [pow_succ]; field_simp; ring
  have second (i : ℕ) : grid s n (2^n+i) = s+grid s n i := by
    simp [grid, Nat.cast_add, mul_add, add_div]
  simp only [itoSum_eq_rsum, rsum, first, shift]
  rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
  simp only [Nat.add_assoc, second]

lemma shift_rep_seq {q F : ℝ → ℝ} (hrep : Represents P B q F) (s : ℝ≥0) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, Tendsto (fun n => itoSum q (shift B s) s (ns n) ω)
      atTop (𝓝 (F (shift B s s ω) - F (shift B s 0 ω))) := by
  have h := hrep (s+s)
  have hs : TendstoInMeasure P (fun n => itoSum q B (s+s) (n+1)) atTop
      (fun ω => F (B (s+s) ω) - F (B 0 ω)) := h.comp (tendsto_add_atTop_nat 1)
  have hd := sub_in_measure hs (hrep s)
  have hfun n : (fun ω => itoSum q B (s+s) (n+1) ω - itoSum q B s n ω) = itoSum q (shift B s) s n := by
    funext ω; rw [itoSum_double]; ring
  change TendstoInMeasure P (fun n ω => itoSum q B (s+s) (n+1) ω - itoSum q B s n ω) atTop _ at hd
  rw [funext hfun] at hd
  have hh : (fun ω => (F (B (s+s) ω)-F (B 0 ω))-(F (B s ω)-F (B 0 ω))) =
      fun ω => F (shift B s s ω) - F (shift B s 0 ω) := by
    funext ω; simp [shift]
  rw [hh] at hd
  exact hd.exists_seq_tendsto_ae
end OMA.P435897

namespace OMA.P435897
open OMA.S_mo_435897
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}
lemma ball_pos (hB : IsBrownianMotion P B) {s : ℝ≥0} (hs : 0 < s) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    P {ω | |B s ω-x| < r} ≠ 0 := by
  intro he
  have ha : ∀ᵐ ω ∂P, ¬ |B s ω-x| < r := by simpa only [ae_iff,not_not] using he
  have h := eq_of_ae_at_pos hB hs (f := fun z => max (r-|z-x|) 0) (g := fun _ => 0)
    ((continuous_const.sub (continuous_id.sub continuous_const).abs).max continuous_const) continuous_const
    (by filter_upwards [ha] with ω hw; exact max_eq_right (by linarith))
  have := congrFun h x
  simp [hr.le] at this
  linarith
lemma shift_cond_brownian (hB : IsBrownianMotion P B) (s : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[Past B s] A) (hpos : P A ≠ 0) : IsBrownianMotion (cond P A) (shift B s) := by
  have hmA : MeasurableSet A := past_le hB.1 s _ hA
  have hc : cond P A ≪ P := cond_absolutelyContinuous
  refine ⟨fun t => hB.1 _,?_,?_,?_⟩
  · filter_upwards [hc.ae_le hB.2.1] with ω hω
    exact hω.comp (continuous_const.add continuous_id)
  · intro v t hvt
    let D := fun ω => B (s+t) ω - B (s+v) ω
    have hm : Measurable D := inc_meas hB _ _
    have hid := (Indep_iff _ _ _).mp (hB.2.2.2 (s+v) (s+t) (add_le_add_right hvt s))
    have hAv : MeasurableSet[Past B (s+v)] A := past_mono (B := B) (le_self_add) _ hA
    have eqm : (cond P A).map D = P.map D := by
      ext T hT
      rw [Measure.map_apply hm hT,Measure.map_apply hm hT,cond_apply hmA,Set.inter_comm,
        hid _ _ (MeasurableSpace.measurableSet_comap.mpr ⟨T,hT,rfl⟩) hAv, mul_left_comm,
        ENNReal.inv_mul_cancel hpos (measure_ne_top P _),mul_one]
    change (cond P A).map D = _
    rw [eqm]
    simpa [D,add_tsub_add_eq_tsub_left] using hB.2.2.1 (s+v) (s+t) (add_le_add_right hvt s)
  · intro v t hvt
    apply (Indep_iff _ _ _).mpr
    intro U V hU hV
    have hinc := (Indep_iff _ _ _).mp (hB.2.2.2 (s+v) (s+t) (add_le_add_right hvt s))
    have hAv : MeasurableSet[Past B (s+v)] A := past_mono (B := B) le_self_add _ hA
    have hle : Past (shift B s) v ≤ Past B (s+v) :=
      iSup₂_le fun j hj => le_iSup₂_of_le (s+j) (add_le_add_right hj s) le_rfl
    have hV' := hle _ hV
    have e : P (A ∩ U) = P U * P A := by rw [Set.inter_comm]; exact hinc _ _ hU hAv
    have e' : P (A ∩ (U ∩ V)) = P U * P (A ∩ V) := by
      rw [Set.inter_left_comm]; exact hinc _ _ hU (hAv.inter hV')
    rw [cond_apply hmA,cond_apply hmA,cond_apply hmA,e,e',mul_left_comm _ (P U) (P A),
      ENNReal.inv_mul_cancel hpos (measure_ne_top P _),mul_one]
    ac_rfl

/-- Split the grid at its midpoint and condition on the midpoint lying near x.
Future increments are still Brownian, and their integral represents the change in F. -/
lemma prepared {q F : ℝ → ℝ} (hB : IsBrownianMotion P B) (hrep : Represents P B q F)
    {s : ℝ≥0} (hs : 0 < s) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ (Q : Measure Ω) (_ : IsProbabilityMeasure Q) (X : ℝ≥0 → Ω → ℝ) (ns : ℕ → ℕ),
      IsBrownianMotion Q X ∧ StrictMono ns ∧ (∀ᵐ ω ∂Q, |X 0 ω-x| < r) ∧
      ∀ᵐ ω ∂Q, Tendsto (fun n => itoSum q X s (ns n) ω) atTop (𝓝 (F (X s ω)-F (X 0 ω))) := by
  let A := {ω | |B s ω-x| < r}
  have hm : MeasurableSet[Past B s] A := by
    letI : MeasurableSpace Ω := Past B s
    exact measurableSet_lt ((meas_B_past le_rfl).sub measurable_const).abs measurable_const
  have ha := past_le hB.1 _ _ hm
  have hpos : P A ≠ 0 := ball_pos hB hs x hr
  have prob : IsProbabilityMeasure (cond P A) := ⟨by
    rw [cond_apply ha,Set.inter_univ,ENNReal.inv_mul_cancel hpos (measure_ne_top P _)]⟩
  obtain ⟨ns,hns,he⟩ := shift_rep_seq hrep s
  refine ⟨cond P A,prob,shift B s,ns,shift_cond_brownian hB s hm hpos,hns,?_,cond_absolutelyContinuous.ae_le he⟩
  simpa only [A,Set.mem_setOf_eq,shift,add_zero] using (show ∀ᵐ ω ∂cond P A, ω ∈ A from
    (ae_iff.mpr (by change cond P A Aᶜ = 0; rw [cond_apply ha]; simp)))
end OMA.P435897

namespace OMA.P435897
open OMA.S_mo_435897
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}
lemma itoSum_memLp (hB : IsBrownianMotion P B) {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) (u : ℝ≥0) (n : ℕ) : MemLp (itoSum g B u n) 2 P := by
  rw [itoSum_eq_rsum]
  exact rsum_memLp hB (monotone_grid u n) (fun i => hg.comp (meas_B_past le_rfl))
    (fun i ω => hC _) (2^n)

lemma itoSum_m2_le (hB : IsBrownianMotion P B) {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) (u : ℝ≥0) (n : ℕ) :
    ∫ ω, (itoSum g B u n ω)^2 ∂P ≤ C^2 * u := by
  rw [itoSum_isometry hB hg hC]
  calc
    _ ≤ ∑ _i ∈ Finset.range (2^n), C^2 * ((u:ℝ)/2^n) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (integrable_const (C^2))
        (ae_of_all P (fun ω => ?_))).trans_eq (by simp)
      have := pow_le_pow_left₀ (abs_nonneg _) (hC (B (grid u n i) ω)) 2
      simpa only [sq_abs] using this
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      field_simp

lemma one_sided_bound {Y : Ω → ℝ} (hm : Measurable Y) (hy : MemLp Y 2 P)
    (h0 : ∫ ω, Y ω ∂P = 0) {a L : ℝ} (ha : 0 ≤ a) (hL : 0 < L) :
    a ≤ (∫ ω, (Y ω)^2 ∂P)/L + (L+a) * P.real {ω | -a < Y ω} := by
  let E := {ω | -a < Y ω}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hm
  let J := E.indicator (fun _ : Ω => L+a)
  have hJ : Integrable J P := (integrable_const _).indicator hE
  have hc : ∀ ω, Y ω ≤ -a + (L⁻¹ * (Y ω)^2) + J ω := by
    intro ω
    by_cases h : ω ∈ E
    · simp only [J,Set.indicator_of_mem h]
      have h' := sq_nonneg (Y ω - L)
      have h'' : Y ω * L ≤ (Y ω)^2 + L^2 := by nlinarith [sq_nonneg (Y ω),sq_nonneg L]
      have := (le_div_iff₀ hL).mpr h''
      rw [add_div, show L^2/L = L by field_simp] at this
      linarith [show L⁻¹ * (Y ω)^2 = (Y ω)^2/L by ring]
    · have h' : Y ω ≤ -a := le_of_not_gt h
      simp only [J,Set.indicator_of_notMem h,add_zero]
      linarith [mul_nonneg (inv_nonneg.mpr hL.le) (sq_nonneg (Y ω))]
  have e := integral_mono (hy.integrable (by norm_num))
    (((integrable_const (-a)).add (hy.integrable_sq.const_mul L⁻¹)).add hJ) hc
  change _ ≤ ∫ ω, -a + L⁻¹ * (Y ω)^2 + J ω ∂P at e
  erw [integral_add ((integrable_const (-a)).add (hy.integrable_sq.const_mul L⁻¹)) hJ,
    integral_add (integrable_const _) (hy.integrable_sq.const_mul _), integral_const_mul] at e
  simp only [h0, integral_const,probReal_univ,one_smul,J,integral_indicator hE,setIntegral_const,
    smul_eq_mul] at e
  simp [E,Measure.real,Measure.restrict_apply] at e
  change _ ≤ _ + (L+a) * (P {ω | -a < Y ω}).toReal
  linarith [show L⁻¹ * (∫ ω, (Y ω)^2 ∂P) = (∫ ω, (Y ω)^2 ∂P)/L by ring]
end OMA.P435897

namespace OMA.P435897
open OMA.S_mo_435897
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}
noncomputable def clipped (q : ℝ → ℝ) (C : ℝ) (x : ℝ) := max (-C) (min C (q x))
lemma clip_bound (q : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C) (x : ℝ) : |clipped q C x| ≤ C :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
lemma clip_cont {q : ℝ → ℝ} (hq : Continuous q) (C : ℝ) : Continuous (clipped q C) :=
  continuous_const.max (continuous_const.min hq)
lemma clip_eq {q : ℝ → ℝ} {C x : ℝ} (h : |q x| ≤ C) : clipped q C x = q x := by
  simp [clipped,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

lemma grid_on_good {ω : Ω} {u : ℝ≥0} {n i : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hg : ω ∉ exc B (grid u n) ρ (2^n)) (hi : i ≤ 2^n) :
    |B (grid u n i) ω - B 0 ω| ≤ ρ := by
  by_cases h : i = 0
  · simpa [h,grid_zero] using hρ
  · by_contra! hbad
    exact hg (mem_exc_iff.mpr ⟨i,Nat.one_le_iff_ne_zero.mpr h,hi,by simpa [grid_zero] using hbad⟩)

lemma local_itoSum_eq {q q' : ℝ → ℝ} {ω : Ω} {x ρ : ℝ} {u : ℝ≥0} {n : ℕ}
    (hρ : 0 < ρ) (hs : |B 0 ω-x| ≤ ρ) (hgood : ω ∉ exc B (grid u n) ρ (2^n))
    (he : ∀ z, |z-x| ≤ 2*ρ → q' z = q z) :
    itoSum q' B u n ω = itoSum q B u n ω := by
  simp only [itoSum_eq_rsum, rsum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [he]
  linarith [abs_sub_le (B (grid u n i) ω) (B 0 ω) x,
    grid_on_good hρ.le hgood (Finset.mem_range.mp hi).le]

lemma exc_grid_prob (hB : IsBrownianMotion P B) (u : ℝ≥0) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    P.real (exc B (grid u n) ρ (2^n)) ≤ c4 * (u:ℝ)^2 / ρ^4 := by
  simpa [grid_zero,grid_last] using exc_prob hB (monotone_grid u n) hρ (2^n)

lemma real_mono_ae {S T : Set Ω} (h : S ≤ᵐ[P] T) : P.real S ≤ P.real T :=
  (ENNReal.toReal_le_toReal (measure_ne_top P _) (measure_ne_top P _)).mpr (measure_mono_ae h)

lemma local_upper_estimate {q D : ℝ → ℝ} {x ρ k L C : ℝ} {u : ℝ≥0} {ns : ℕ → ℕ}
    (hB : IsBrownianMotion P B) (hq : Continuous q) (hρ : 0 < ρ) (hk : 0 < k) (hL : 0 < L)
    (hu : 0 < u) (hC : 0 ≤ C) (hb : ∀ z, |z-x| ≤ 2*ρ → |q z| ≤ C)
    (hmax : ∀ z, |z-x| ≤ 2*ρ → D z ≤ D x)
    (hinit : ∀ᵐ ω ∂P, |B 0 ω-x| ≤ ρ ∧ D x - D (B 0 ω) ≤ k*u)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => itoSum q B u (ns n) ω) atTop
      (𝓝 (D (B u ω)-D (B 0 ω)-3*k*u))) :
    k*u ≤ C^2*u/L + (L+k*u)*(c4*(u:ℝ)^2/ρ^4) := by
  let a := k*(u:ℝ)
  have ha : 0 < a := mul_pos hk hu
  let Y n := itoSum (clipped q C) B u (ns n)
  let limD ω := D (B u ω)-D (B 0 ω)-3*k*u
  have hc := (clip_cont hq C).measurable
  have hprob := tendstoInMeasure_of_tendsto_ae
    (fun n => (itoSum_meas hB hq.measurable u (ns n)).aestronglyMeasurable) hlim
  have hsm := tendstoInMeasure_iff_measureReal_norm.mp hprob a ha
  have est n : a ≤ C^2*u/L + (L+a) * (c4*(u:ℝ)^2/ρ^4 +
      P.real {ω | a ≤ ‖itoSum q B u (ns n) ω-limD ω‖}) := by
    have e := one_sided_bound (itoSum_meas hB hc u (ns n))
      (itoSum_memLp hB hc (clip_bound q hC) u (ns n))
      (itoSum_integral_zero hB hc (clip_bound q hC) u (ns n)) ha.le hL
    have hsub : ({ω | -a < Y n ω} : Set Ω) ≤ᵐ[P] ((exc B (grid u (ns n)) ρ (2^(ns n)) ∪
        {ω | a ≤ ‖itoSum q B u (ns n) ω-limD ω‖}) : Set Ω) := by
      filter_upwards [hinit] with ω hi
      intro hy
      by_cases hg : ω ∈ exc B (grid u (ns n)) ρ (2^(ns n))
      · exact Or.inl hg
      right
      have hb' := grid_on_good hρ.le hg (le_refl (2^(ns n)))
      rw [grid_last] at hb'
      have hnear : |B u ω-x| ≤ 2*ρ := by linarith [abs_sub_le (B u ω) (B 0 ω) x,hi.1]
      have hEq := local_itoSum_eq (q' := clipped q C) hρ hi.1 hg (fun z hz => clip_eq (hb z hz))
      change -a < itoSum (clipped q C) B u (ns n) ω at hy
      rw [hEq] at hy
      change a ≤ |itoSum q B u (ns n) ω-limD ω|
      dsimp [limD,a] at *
      linarith [hmax _ hnear,hi.2,le_abs_self (itoSum q B u (ns n) ω -
        (D (B u ω)-D (B 0 ω)-3*k*u))]
    have hp := (real_mono_ae hsub).trans (measureReal_union_le _ _)
    have hbd := itoSum_m2_le hB hc (clip_bound q hC) u (ns n)
    exact e.trans (add_le_add (div_le_div_of_nonneg_right hbd hL.le)
      (mul_le_mul_of_nonneg_left (hp.trans (add_le_add_left (exc_grid_prob hB u (ns n) hρ) _))
        (by positivity)))
  have ht := (tendsto_const_nhds (x := C^2*u/L)).add (((tendsto_const_nhds (x := c4*(u:ℝ)^2/ρ^4)).add hsm).const_mul (L+a))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa only [add_zero] using ht) est
end OMA.P435897

namespace OMA.P435897
open OMA.S_mo_435897
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}
/-- A strictly concave quadratic cannot touch F from above. Its negative drift on a
short interval contradicts the zero mean of the locally clipped stochastic sum. -/
lemma no_concave_touch {q F p : ℝ → ℝ} (hB : IsBrownianMotion P B) (hrep : Represents P B q F)
    (hq : Continuous q) (hF : Continuous F) (hp : ContDiff ℝ 2 p)
    {k x ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hd : ∀ z, deriv (deriv p) z = -6*k)
    (hm : ∀ z, |z-x| ≤ 2*ρ → F z-p z ≤ F x-p x) : False := by
  let D := fun z => F z - p z
  let g := fun z => q z - deriv p z
  have hc : Continuous g := hq.sub (hp.continuous_deriv (by norm_num))
  have hD : Continuous D := hF.sub hp.continuous
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (x-2*ρ) (x+2*ρ)) hc.continuousOn
  have hb (z : ℝ) (hz : |z-x| ≤ 2*ρ) : |g z| ≤ C :=
    hC z (by obtain ⟨h1,h2⟩ := abs_le.mp hz; constructor <;> linarith)
  have hc0 : 0 ≤ C := (abs_nonneg _).trans (hb x (by simp; positivity))
  let L := (C^2+1)/k
  have hL : 0 < L := by dsimp [L]; positivity
  have hgap : C^2 / L < k := by
    rw [div_lt_iff₀ hL]; dsimp [L]; field_simp; linarith
  have est (s : ℝ≥0) (hs : 0 < s) :
      k ≤ C^2/L + (L+k*s)*(c4*(s:ℝ)/ρ^4) := by
    have eps : 0 < k*(s:ℝ) := mul_pos hk hs
    obtain ⟨r,hr,hclose⟩ := Metric.continuousAt_iff.mp (hD.continuousAt (x := x)) _ eps
    obtain ⟨Q,hQ,X,ns,hX,hns,hstart,he⟩ := prepared hB hrep hs x (lt_min hr hρ)
    have hinit : ∀ᵐ ω ∂Q, |X 0 ω-x| ≤ ρ ∧ D x - D (X 0 ω) ≤ k*s := by
      filter_upwards [hstart] with ω hw
      obtain ⟨h1,h2⟩ := lt_min_iff.mp hw
      have e := hclose (x := X 0 ω) h1
      rw [Real.dist_eq,abs_sub_comm] at e
      exact ⟨h2.le,(le_abs_self _).trans e.le⟩
    have hlim : ∀ᵐ ω ∂Q, Tendsto (fun n => itoSum g X s (ns n) ω) atTop
        (𝓝 (D (X s ω)-D (X 0 ω)-3*k*s)) := by
      filter_upwards [he,forward_ito_ae hX hp s] with ω h1 h2
      have hh := h1.sub (h2.comp hns.tendsto_atTop)
      simp only [Function.comp_apply, hd,intervalIntegral.integral_const, sub_zero,smul_eq_mul] at hh
      convert hh using 1
      · funext n; exact itoSum_sub q (deriv p) s (ns n) ω
      · congr 1; dsimp [D]; ring
    have H := local_upper_estimate hX hc hρ hk hL hs hc0 hb hm hinit hlim
    apply (le_of_mul_le_mul_right (a := (s:ℝ)) _ (show (0:ℝ) < s from hs))
    calc
      _ ≤ _ := H
      _ = _ := by ring
  have H (s : ℝ) (hs : 0 < s) : k ≤ C^2/L+(L+k*s)*(c4*s/ρ^4) := est ⟨s,hs.le⟩ hs
  have ht : Tendsto (fun s : ℝ => C^2/L+(L+k*s)*(c4*s/ρ^4)) (𝓝[>] 0) (𝓝 (C^2/L)) := by
    have hc' : Continuous (fun s : ℝ => C^2/L+(L+k*s)*(c4*s/ρ^4)) := by fun_prop
    simpa [ContinuousWithinAt] using hc'.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  exact (not_le_of_gt hgap) (ge_of_tendsto ht (mem_of_superset self_mem_nhdsWithin (fun s hs => H s hs)))
end OMA.P435897

namespace OMA.P435897
open OMA.S_mo_435897
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}
lemma chord_le (hB : IsBrownianMotion P B) {F q : ℝ → ℝ} (hF : Continuous F)
    (hq : Continuous q) (hrep : Represents P B q F) (a x b : ℝ) (hax : a < x) (hxb : x < b) :
    (b-a)*F x ≤ (b-x)*F a + (x-a)*F b := by
  by_contra! h
  let l := fun z : ℝ => ((b-z)*F a + (z-a)*F b)/(b-a)
  have hab := hax.trans hxb
  have hgap : l x < F x := (div_lt_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  let A := (F x - l x)/(2*(x-a)*(b-x))
  have hA : 0 < A := div_pos (sub_pos.mpr hgap) (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hax)) (sub_pos.mpr hxb))
  let p := fun z => l z + A*(z-a)*(b-z)
  have hp : ContDiff ℝ 2 p := by dsimp [p,l]; fun_prop
  have hp' : deriv p = fun z => (-F a+ F b)/(b-a) + A*(b+a-2*z) := by
    funext z
    dsimp [p,l]
    have d1 := ((hasDerivAt_const z b).sub (hasDerivAt_id z)).mul_const (F a)
    have d2 := ((hasDerivAt_id z).sub_const a).mul_const (F b)
    have d3 := (((hasDerivAt_id z).sub_const a).const_mul A).mul
      ((hasDerivAt_const z b).sub (hasDerivAt_id z))
    convert (((d1.add d2).div_const (b-a)).add d3).deriv using 1 <;>
      simp [Pi.add_def,Pi.mul_def,Pi.sub_def,id_def] <;> ring
  have hp'' (z : ℝ) : deriv (deriv p) z = -6*(A/3) := by
    rw [hp']
    have d := (((hasDerivAt_const z (b+a)).sub ((hasDerivAt_id z).const_mul 2)).const_mul A).const_add ((-F a+F b)/(b-a))
    convert d.deriv using 1 <;> simp [Pi.add_def,Pi.sub_def,id_def] <;> ring
  have ha : p a = F a := by dsimp [p,l]; field_simp [hab.ne']; ring
  have hb : p b = F b := by dsimp [p,l]; field_simp [hab.ne']; ring
  have hx : 0 < F x-p x := by
    have e : A*(x-a)*(b-x) = (F x-l x)/2 := by dsimp [A]; field_simp [(sub_pos.mpr hax).ne',(sub_pos.mpr hxb).ne'] <;> ring
    dsimp only [p]; rw [e]; linarith
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab.le)
    (hF.sub hp.continuous).continuousOn
  have H := hmax (show x ∈ Set.Icc a b from ⟨hax.le,hxb.le⟩)
  change F x-p x ≤ F y-p y at H
  have hya : a < y := hy.1.lt_of_ne (by rintro rfl; rw [ha] at H; linarith)
  have hyb : y < b := hy.2.lt_of_ne (by rintro rfl; rw [hb] at H; linarith)
  let ρ := min (y-a) (b-y) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  apply no_concave_touch hB hrep hq hF hp (k := A/3) (x := y) (by positivity) hρ hp''
  intro z hz
  obtain ⟨h1,h2⟩ := abs_le.mp hz
  apply hmax
  dsimp only [ρ] at h1 h2
  constructor <;> linarith [min_le_left (y-a) (b-y), min_le_right (y-a) (b-y)]

lemma neg_rep {F q : ℝ → ℝ} (hrep : Represents P B q F) :
    Represents P B (fun x => -q x) (fun x => -F x) := by
  intro u
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have he (n : ℕ) (ω : Ω) : itoSum (fun x => -q x) B u n ω = -itoSum q B u n ω := by
    simp [itoSum,Finset.sum_neg_distrib]
  simpa only [he, neg_sub_neg, show ∀ v w z : ℝ, -v-(z-w) = -(v-(w-z)) by intros; ring,
    norm_neg] using (tendstoInMeasure_iff_measureReal_norm.mp (hrep u) ε hε)

/-- Apply the upper comparison to F and to its negative. -/
lemma all_chords (hB : IsBrownianMotion P B) {F q : ℝ → ℝ} (hF : Continuous F)
    (hq : Continuous q) (hrep : Represents P B q F) (a x b : ℝ) (hax : a < x) (hxb : x < b) :
    (b-a)*F x = (b-x)*F a + (x-a)*F b := by
  apply le_antisymm (chord_le hB hF hq hrep a x b hax hxb)
  have H := chord_le hB hF.neg hq.neg (neg_rep hrep) a x b hax hxb
  dsimp at H
  linarith
end OMA.P435897

namespace OMA.P435897
open OMA.S_mo_435897
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}
noncomputable def tailP : ℝ := (gaussianReal 0 1).real (Set.Ioi 1)
lemma tailP_pos : 0 < tailP := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have he := (gaussianReal_absolutelyContinuous' 0 (one_ne_zero)) h
  exact (isOpen_Ioi.measure_ne_zero _ Set.nonempty_Ioi) he

lemma tailP_le : tailP ≤ 1 := by
  simpa [tailP] using measureReal_mono (μ := gaussianReal 0 1) (Set.subset_univ (Set.Ioi 1))

lemma tail_at (hB : IsBrownianMotion P B) {u : ℝ≥0} (hu : 0 < u) :
    P.real {ω | Real.sqrt u < B u ω-B 0 ω} = tailP := by
  have hD := hB.2.2.1 0 u hu.le
  rw [tsub_zero] at hD
  have h : Measure.map (fun x : ℝ => Real.sqrt u * x) (gaussianReal 0 1) = gaussianReal 0 u := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt u.coe_nonneg]
  have hset : (fun x : ℝ => Real.sqrt u*x) ⁻¹' Set.Ioi (Real.sqrt u) = Set.Ioi 1 := by
    ext x; change Real.sqrt u < Real.sqrt u*x ↔ 1 < x
    calc
      _ ↔ Real.sqrt u*1 < Real.sqrt u*x := by rw [mul_one]
      _ ↔ _ := mul_lt_mul_iff_right₀ (Real.sqrt_pos.mpr (show (0:ℝ) < u from hu))
  change (P ((fun ω => B u ω-B 0 ω) ⁻¹' Set.Ioi (Real.sqrt u))).toReal = _
  rw [← Measure.map_apply (inc_meas hB _ _) measurableSet_Ioi, hD, ← h,
    Measure.map_apply (measurable_const_mul _) measurableSet_Ioi,hset]
  rfl

lemma abs_tail_m2 {Y : Ω → ℝ} (hi : MemLp Y 2 P) {a : ℝ} (ha : 0 < a) :
    P.real {ω | a ≤ |Y ω|} ≤ (∫ ω, (Y ω)^2 ∂P)/a^2 := by
  have e := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ fun ω => sq_nonneg (Y ω))
    hi.integrable_sq (a^2)
  have hp := measureReal_mono (μ := P) (s₁ := {ω | a ≤ |Y ω|}) (s₂ := {ω | a^2 ≤ (Y ω)^2})
    (fun ω hw => by change a^2 ≤ (Y ω)^2; simpa only [sq_abs] using pow_le_pow_left₀ ha.le hw 2)
  rw [le_div_iff₀ (sq_pos_of_pos ha)]
  nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg a)]

lemma itoSum_const (c : ℝ) (u : ℝ≥0) (n : ℕ) (ω : Ω) :
    itoSum (fun _ => c) B u n ω = c * (B u ω-B 0 ω) := by
  rw [itoSum_eq_rsum,rsum_const,grid_zero,grid_last]

/-- If q stays close to q(x), its sum differs from q(x) times the Brownian increment
by a sum of small second moment, except on paths leaving the neighborhood. -/
lemma local_zero_estimate {q : ℝ → ℝ} {x η ρ : ℝ} {u : ℝ≥0} {ns : ℕ → ℕ}
    (hB : IsBrownianMotion P B) (hq : Continuous q) (hρ : 0 < ρ) (hη : 0 < η)
    (hu : 0 < u) (hx : q x ≠ 0) (hb : ∀ z, |z-x| ≤ 2*ρ → |q z-q x| ≤ η)
    (hinit : ∀ᵐ ω ∂P, |B 0 ω-x| ≤ ρ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => itoSum q B u (ns n) ω) atTop (𝓝 0)) :
    tailP ≤ c4*(u:ℝ)^2/ρ^4 + 4*η^2/(q x)^2 := by
  let a := |q x| * Real.sqrt u/2
  have ha : 0 < a := by dsimp [a]; positivity
  let g := fun z => q z - q x
  let Y n := itoSum (clipped g η) B u (ns n)
  have hc := (clip_cont (q := g) (hq.sub continuous_const) η).measurable
  have hprob := tendstoInMeasure_of_tendsto_ae
    (fun n => (itoSum_meas hB hq.measurable u (ns n)).aestronglyMeasurable) hlim
  have hsm := tendstoInMeasure_iff_measureReal_norm.mp hprob a ha
  have est n : tailP ≤ (c4*(u:ℝ)^2/ρ^4 + 4*η^2/(q x)^2) + P.real {ω | a ≤ |itoSum q B u (ns n) ω|} := by
    have hsub : ({ω | Real.sqrt u < B u ω-B 0 ω}:Set Ω) ≤ᵐ[P]
        ((exc B (grid u (ns n)) ρ (2^(ns n)) ∪ {ω | a ≤ |Y n ω|} ∪
          {ω | a ≤ |itoSum q B u (ns n) ω|}):Set Ω) := by
      filter_upwards [hinit] with ω hi
      intro hw
      by_cases hg : ω ∈ exc B (grid u (ns n)) ρ (2^(ns n))
      · exact Or.inl (Or.inl hg)
      by_cases h : a ≤ |itoSum q B u (ns n) ω|
      · exact Or.inr h
      apply Or.inl ∘ Or.inr
      have hEq := local_itoSum_eq (q' := clipped g η) hρ hi hg (fun z hz => clip_eq (hb z hz))
      change a ≤ |itoSum (clipped g η) B u (ns n) ω|
      rw [hEq, show g = fun z => q z - (fun _ => q x) z from rfl, itoSum_sub,itoSum_const]
      change Real.sqrt u < B u ω - B 0 ω at hw
      have hd : 2*a < |q x * (B u ω - B 0 ω)| := by
        rw [abs_mul,abs_of_nonneg ((Real.sqrt_nonneg _).trans hw.le)]
        dsimp [a]; linarith [mul_lt_mul_of_pos_left hw (abs_pos.mpr hx)]
      have ht := abs_sub_le (q x*(B u ω-B 0 ω)) (itoSum q B u (ns n) ω) 0
      rw [sub_zero,sub_zero,abs_sub_comm (q x*(B u ω-B 0 ω))] at ht
      linarith
    have hY := abs_tail_m2 (itoSum_memLp hB hc (clip_bound g hη.le) u (ns n)) ha
    have hY' : P.real {ω | a ≤ |Y n ω|} ≤ 4*η^2/(q x)^2 := by
      apply hY.trans
      apply (div_le_div_of_nonneg_right (itoSum_m2_le hB hc (clip_bound g hη.le) u (ns n)) (sq_nonneg a)).trans_eq
      dsimp [a]
      rw [div_pow,mul_pow,sq_abs,Real.sq_sqrt u.coe_nonneg]
      field_simp [hx,show (u:ℝ) ≠ 0 from ne_of_gt hu]
      <;> ring
    rw [← tail_at hB hu]
    exact (real_mono_ae hsub).trans ((measureReal_union_le _ _).trans (add_le_add_left
      ((measureReal_union_le _ _).trans (add_le_add (exc_grid_prob hB u (ns n) hρ) hY')) _))
  have ht := (tendsto_const_nhds (x := c4*(u:ℝ)^2/ρ^4+4*η^2/(q x)^2)).add hsm
  have ht' : Tendsto (fun n : ℕ => (c4*(u:ℝ)^2/ρ^4+4*η^2/(q x)^2) +
      P.real {ω | a ≤ |itoSum q B u (ns n) ω|}) atTop (𝓝 (c4*(u:ℝ)^2/ρ^4+4*η^2/(q x)^2)) := by
    simpa [Real.norm_eq_abs] using ht
  exact ge_of_tendsto ht' (Eventually.of_forall est)

lemma zero_of_rep (hB : IsBrownianMotion P B) {q : ℝ → ℝ} (hq : Continuous q)
    (hrep : Represents P B q (fun _ => 0)) (x : ℝ) : q x = 0 := by
  by_contra hx
  let η := |q x| * tailP/4
  have hη : 0 < η := by dsimp [η]; exact div_pos (mul_pos (abs_pos.mpr hx) tailP_pos) (by norm_num)
  obtain ⟨d,hd,hδ⟩ := Metric.continuousAt_iff.mp (hq.continuousAt (x := x)) _ hη
  let ρ := d/4
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hb (z : ℝ) (hz : |z-x| ≤ 2*ρ) : |q z-q x| ≤ η :=
    (hδ (x := z) (by change |z-x| < d; dsimp [ρ] at hz; linarith)).le
  have H (s : ℝ) (hs : 0 < s) : tailP ≤ c4*s^2/ρ^4 + 4*η^2/(q x)^2 := by
    let u : ℝ≥0 := ⟨s,hs.le⟩
    obtain ⟨Q,hQ,X,ns,hX,_,hstart,he⟩ := prepared hB hrep (s := u) hs x hρ
    exact local_zero_estimate hX hq hρ hη (u := u) hs hx hb
      (hstart.mono fun ω hw => hw.le) (by simpa using he)
  have ht : Tendsto (fun s : ℝ => c4*s^2/ρ^4+4*η^2/(q x)^2) (𝓝[>] 0) (𝓝 (4*η^2/(q x)^2)) := by
    have hc : Continuous (fun s : ℝ => c4*s^2/ρ^4+4*η^2/(q x)^2) := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  have e := ge_of_tendsto ht (mem_of_superset self_mem_nhdsWithin (fun s hs => H s hs))
  have E : 4*η^2/(q x)^2 = tailP^2/4 := by
    dsimp [η]; rw [div_pow,mul_pow,sq_abs]; field_simp [hx] <;> ring
  rw [E] at e
  nlinarith [mul_le_mul_of_nonneg_left tailP_le tailP_pos.le,tailP_pos]
end OMA.P435897

theorem OMA.solution : type_of% @OMA.S_mo_435897.main := by
  intro Ω _ P _ B f g h I hf hg hh hB _ hT hE
  let K := P435897.primitive (P435897.primitive h)
  obtain ⟨hK,hK''⟩ := P435897.twice_primitive_add_affine (f := K) hh (by simp [K])
  have hr := P435897.subtract_forward hB hT hE hK hK''
  have hch := P435897.all_chords hB (hf.sub hK.continuous)
    (hg.sub (hK.continuous_deriv (by norm_num))) hr
  obtain ⟨hf2,hff⟩ := P435897.twice_primitive_add_affine hh hch
  have hd := P435897.subtract_forward hB hT hE hf2 hff
  simp only [sub_self] at hd
  have h0 := P435897.zero_of_rep hB (hg.sub (hf2.continuous_deriv (by norm_num))) hd
  refine ⟨hf2, funext (fun x => (sub_eq_zero.mp (h0 x)).symm), hff⟩
