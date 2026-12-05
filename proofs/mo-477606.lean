import OMAStatements.S_mo_477606

namespace OMA.Sol_mo_477606

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `x^(k+1) - y^(k+1) ≤ (k+1) (x - y) x^k` for `0 ≤ y ≤ x`. -/
theorem pow_sub_pow_le (k : ℕ) {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    x ^ (k + 1) - y ^ (k + 1) ≤ ((k : ℝ) + 1) * (x - y) * x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hx : 0 ≤ x := hy.trans hxy
    have h1 : y ^ (k + 1) ≤ x ^ (k + 1) := pow_le_pow_left₀ hy hxy _
    have e : x ^ (k + 1 + 1) - y ^ (k + 1 + 1) =
        x * (x ^ (k + 1) - y ^ (k + 1)) + y ^ (k + 1) * (x - y) := by ring
    have h3 := mul_le_mul_of_nonneg_left ih hx
    have h2 : y ^ (k + 1) * (x - y) ≤ x ^ (k + 1) * (x - y) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have e2 : x * (((k : ℝ) + 1) * (x - y) * x ^ k) = ((k : ℝ) + 1) * (x - y) * x ^ (k + 1) := by
      ring
    rw [e]
    push_cast
    nlinarith [h3, h2, e2]

end OMA.Sol_mo_477606

open MeasureTheory Filter in
open scoped ENNReal Topology in
theorem OMA.solution : type_of% @OMA.S_mo_477606.main := by
  intro Ω m μ _ ℱ X hX hpos hsum p hp1 hptop
  have hXm : ∀ n, StronglyMeasurable (X n) := fun n => ((hX n).mono (ℱ.le n) le_rfl).stronglyMeasurable
  have hgood : ∀ᵐ ω ∂μ, (∀ n, 0 ≤ X (n + 1) ω) ∧ HasSum (fun n => X (n + 1) ω) 1 := by
    filter_upwards [ae_all_iff.2 hpos, hsum] with ω h1 h2 using ⟨h1, h2⟩
  have hX01 : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ X (n + 1) ω ∧ X (n + 1) ω ≤ 1 := fun n => by
    filter_upwards [hgood] with ω h
    exact ⟨h.1 n, le_hasSum h.2 n (fun j _ => h.1 j)⟩
  have ib : ∀ f : Ω → ℝ, StronglyMeasurable f → ∀ C : ℝ, (∀ᵐ ω ∂μ, |f ω| ≤ C) → Integrable f μ :=
    fun f hf C h => Integrable.of_bound hf.aestronglyMeasurable C (by simpa [Real.norm_eq_abs] using h)
  have hXint : ∀ n, Integrable (X (n + 1)) μ := fun n => ib _ (hXm _) 1 (by
    filter_upwards [hX01 n] with ω h
    rw [abs_of_nonneg h.1]; exact h.2)
  set a : ℕ → Ω → ℝ := fun n => μ[X (n + 1) | ℱ n] with ha
  have ha_meas : ∀ n, StronglyMeasurable[ℱ n] (a n) := fun n => stronglyMeasurable_condExp
  have ham : ∀ n, StronglyMeasurable (a n) := fun n => (ha_meas n).mono (ℱ.le n)
  have ha01 : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ a n ω ∧ a n ω ≤ 1 := fun n => by
    have h0 : 0 ≤ᵐ[μ] a n := condExp_nonneg ((hX01 n).mono fun ω h => h.1)
    have h1 : a n ≤ᵐ[μ] μ[(fun _ => (1 : ℝ)) | ℱ n] :=
      condExp_mono (hXint n) (integrable_const 1) ((hX01 n).mono fun ω h => h.2)
    rw [condExp_const (ℱ.le n)] at h1
    filter_upwards [h0, h1] with ω h0 h1 using ⟨h0, h1⟩
  have hG : ∀ᵐ ω ∂μ, (∀ n, 0 ≤ X (n + 1) ω) ∧ HasSum (fun n => X (n + 1) ω) 1 ∧
      ∀ n, 0 ≤ a n ω ∧ a n ω ≤ 1 := by
    filter_upwards [hgood, ae_all_iff.2 ha01] with ω h1 h2 using ⟨h1.1, h1.2, h2⟩
  set A : ℕ → Ω → ℝ := fun N ω => ∑ n ∈ Finset.range N, a n ω with hA
  -- pointwise facts on the good set
  have A_nonneg : ∀ ω, (∀ n, 0 ≤ a n ω ∧ a n ω ≤ 1) → ∀ N, 0 ≤ A N ω := fun ω h N =>
    Finset.sum_nonneg fun n _ => (h n).1
  have A_mono : ∀ ω, (∀ n, 0 ≤ a n ω ∧ a n ω ≤ 1) → Monotone fun N => A N ω := fun ω h N M hNM =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) fun n _ _ => (h n).1
  have A_le : ∀ ω, (∀ n, 0 ≤ a n ω ∧ a n ω ≤ 1) → ∀ N, A N ω ≤ N := fun ω h N => by
    have := Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) => (h n).2
    simpa using this
  have A_succ : ∀ j ω, A (j + 1) ω = A j ω + a j ω := fun j ω => Finset.sum_range_succ _ _
  have hAF : ∀ N j, N ≤ j + 1 → StronglyMeasurable[ℱ j] (A N) := fun N j hN => by
    have : StronglyMeasurable[ℱ j] (∑ n ∈ Finset.range N, a n) :=
      Finset.stronglyMeasurable_sum _ fun n hn =>
        (ha_meas n).mono (ℱ.mono (by simp at hn; omega))
    convert this using 1
    funext ω; simp [hA]
  have hAm : ∀ N, StronglyMeasurable (A N) := fun N => (hAF N N (by omega)).mono (ℱ.le N)
  -- integrability of the bounded functions used below
  have iA : ∀ N k, Integrable (fun ω => A N ω ^ k) μ := fun N k =>
    ib _ ((hAm N).pow k) ((N : ℝ) ^ k) (by
      filter_upwards [hG] with ω h
      rw [abs_of_nonneg (pow_nonneg (A_nonneg ω h.2.2 N) k)]
      exact pow_le_pow_left₀ (A_nonneg ω h.2.2 N) (A_le ω h.2.2 N) k)
  have iXA : ∀ j N k, Integrable (fun ω => X (j + 1) ω * A N ω ^ k) μ := fun j N k =>
    ib _ ((hXm _).mul ((hAm N).pow k)) ((N : ℝ) ^ k) (by
      filter_upwards [hG] with ω h
      have h0 := A_nonneg ω h.2.2 N
      have hxa : 0 ≤ X (j + 1) ω := h.1 j
      have hx1 : X (j + 1) ω ≤ 1 := le_hasSum h.2.1 j (fun i _ => h.1 i)
      rw [abs_of_nonneg (mul_nonneg hxa (pow_nonneg h0 k))]
      have := pow_le_pow_left₀ h0 (A_le ω h.2.2 N) k
      nlinarith [pow_nonneg h0 k])
  have iaA : ∀ j N k, Integrable (fun ω => a j ω * A N ω ^ k) μ := fun j N k =>
    ib _ ((ham j).mul ((hAm N).pow k)) ((N : ℝ) ^ k) (by
      filter_upwards [hG] with ω h
      have h0 := A_nonneg ω h.2.2 N
      rw [abs_of_nonneg (mul_nonneg (h.2.2 j).1 (pow_nonneg h0 k))]
      have := pow_le_pow_left₀ h0 (A_le ω h.2.2 N) k
      nlinarith [pow_nonneg h0 k, (h.2.2 j).1, (h.2.2 j).2])
  -- the moment bound
  have moment : ∀ k N, ∫ ω, A N ω ^ k ∂μ ≤ (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero => intro N; simp
    | succ k ih =>
      intro N
      have swap : ∀ j, ∫ ω, a j ω * A (j + 1) ω ^ k ∂μ = ∫ ω, X (j + 1) ω * A (j + 1) ω ^ k ∂μ := by
        intro j
        have hg : StronglyMeasurable[ℱ j] (fun ω => A (j + 1) ω ^ k) := (hAF (j + 1) j le_rfl).pow k
        have hc := condExp_mul_of_stronglyMeasurable_right (μ := μ) hg (iXA j (j + 1) k) (hXint j)
        rw [← integral_condExp (ℱ.le j) (f := fun ω => X (j + 1) ω * A (j + 1) ω ^ k)]
        exact integral_congr_ae hc.symm
      have step : ∀ j ∈ Finset.range N, ∫ ω, (A (j + 1) ω ^ (k + 1) - A j ω ^ (k + 1)) ∂μ ≤
          ((k : ℝ) + 1) * ∫ ω, X (j + 1) ω * A N ω ^ k ∂μ := by
        intro j hj
        have hjN : j + 1 ≤ N := by simp at hj; omega
        calc ∫ ω, (A (j + 1) ω ^ (k + 1) - A j ω ^ (k + 1)) ∂μ
            ≤ ∫ ω, ((k : ℝ) + 1) * (a j ω * A (j + 1) ω ^ k) ∂μ := by
              apply integral_mono_ae ((iA _ _).sub (iA _ _)) ((iaA j (j + 1) k).const_mul _)
              filter_upwards [hG] with ω h
              have hle : A j ω ≤ A (j + 1) ω := A_mono ω h.2.2 (Nat.le_succ j)
              have := OMA.Sol_mo_477606.pow_sub_pow_le k (x := A (j + 1) ω) (y := A j ω)
                (A_nonneg ω h.2.2 j) hle
              have e : A (j + 1) ω - A j ω = a j ω := by rw [A_succ]; ring
              rw [e] at this
              exact this.trans_eq (by ring)
          _ = ((k : ℝ) + 1) * ∫ ω, X (j + 1) ω * A (j + 1) ω ^ k ∂μ := by
              rw [integral_const_mul, swap j]
          _ ≤ ((k : ℝ) + 1) * ∫ ω, X (j + 1) ω * A N ω ^ k ∂μ := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply integral_mono_ae (iXA j (j + 1) k) (iXA j N k)
              filter_upwards [hG] with ω h
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (A_nonneg ω h.2.2 _) (A_mono ω h.2.2 hjN) k) (h.1 j)
      have tele : ∫ ω, A N ω ^ (k + 1) ∂μ =
          ∑ j ∈ Finset.range N, ∫ ω, (A (j + 1) ω ^ (k + 1) - A j ω ^ (k + 1)) ∂μ := by
        have hs := integral_finsetSum (μ := μ) (Finset.range N)
          (f := fun j ω => A (j + 1) ω ^ (k + 1) - A j ω ^ (k + 1)) (fun j _ => (iA _ _).sub (iA _ _))
        rw [← hs]
        congr 1
        funext ω
        rw [Finset.sum_range_sub (fun j => A j ω ^ (k + 1))]
        simp [hA]
      have hsumX : ∑ j ∈ Finset.range N, ∫ ω, X (j + 1) ω * A N ω ^ k ∂μ ≤ ∫ ω, A N ω ^ k ∂μ := by
        rw [← integral_finsetSum _ fun j _ => iXA j N k]
        apply integral_mono_ae (integrable_finsetSum _ fun j _ => iXA j N k) (iA N k)
        filter_upwards [hG] with ω h
        rw [← Finset.sum_mul]
        have hs : ∑ j ∈ Finset.range N, X (j + 1) ω ≤ 1 :=
          sum_le_hasSum _ (fun i _ => h.1 i) h.2.1
        have := pow_nonneg (A_nonneg ω h.2.2 N) k
        nlinarith
      calc ∫ ω, A N ω ^ (k + 1) ∂μ
          ≤ ∑ j ∈ Finset.range N, ((k : ℝ) + 1) * ∫ ω, X (j + 1) ω * A N ω ^ k ∂μ := by
            rw [tele]; exact Finset.sum_le_sum step
        _ = ((k : ℝ) + 1) * ∑ j ∈ Finset.range N, ∫ ω, X (j + 1) ω * A N ω ^ k ∂μ := by
            rw [Finset.mul_sum]
        _ ≤ ((k : ℝ) + 1) * (k.factorial : ℝ) := by
            apply mul_le_mul_of_nonneg_left (hsumX.trans (ih N)) (by positivity)
        _ = ((k + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
  -- the supremum of the partial sums has finite moments
  have supmom : ∀ k : ℕ, ∫⁻ ω, ⨆ N, ENNReal.ofReal (A N ω) ^ k ∂μ ≤ (k.factorial : ℝ≥0∞) := by
    intro k
    rw [lintegral_iSup' (fun N => ((hAm N).measurable.ennreal_ofReal.pow_const k).aemeasurable)]
    · apply iSup_le
      intro N
      have e : ∫⁻ ω, ENNReal.ofReal (A N ω) ^ k ∂μ = ENNReal.ofReal (∫ ω, A N ω ^ k ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal (iA N k)]
        · apply lintegral_congr_ae
          filter_upwards [hG] with ω h
          rw [ENNReal.ofReal_pow (A_nonneg ω h.2.2 N)]
        · filter_upwards [hG] with ω h
          exact pow_nonneg (A_nonneg ω h.2.2 N) k
      rw [e]
      calc ENNReal.ofReal (∫ ω, A N ω ^ k ∂μ) ≤ ENNReal.ofReal (k.factorial : ℝ) :=
            ENNReal.ofReal_le_ofReal (moment k N)
        _ = (k.factorial : ℝ≥0∞) := by simp
    · filter_upwards [hG] with ω h
      intro N M hNM
      exact pow_le_pow_left₀ (by positivity) (ENNReal.ofReal_le_ofReal (A_mono ω h.2.2 hNM)) k
  -- almost sure summability
  have hfin : ∀ᵐ ω ∂μ, (⨆ N, ENNReal.ofReal (A N ω) ^ 1) < ∞ := by
    apply ae_lt_top' (AEMeasurable.iSup fun N =>
      ((hAm N).measurable.ennreal_ofReal.pow_const 1).aemeasurable)
    exact ne_top_of_le_ne_top (by simp) (supmom 1)
  set S : Ω → ℝ := fun ω => ∑' n, a n ω with hS
  have hconv : ∀ᵐ ω ∂μ, (∀ n, 0 ≤ a n ω ∧ a n ω ≤ 1) ∧ HasSum (fun n => a n ω) (S ω) := by
    filter_upwards [hG, hfin] with ω h hf
    refine ⟨h.2.2, ?_⟩
    have hb : ∀ N, A N ω ≤ (⨆ N, ENNReal.ofReal (A N ω) ^ 1).toReal := fun N => by
      have : ENNReal.ofReal (A N ω) ^ 1 ≤ ⨆ N, ENNReal.ofReal (A N ω) ^ 1 :=
        le_iSup (fun N => ENNReal.ofReal (A N ω) ^ 1) N
      rw [pow_one] at this
      have := ENNReal.toReal_mono hf.ne this
      rwa [ENNReal.toReal_ofReal (A_nonneg ω h.2.2 N)] at this
    exact (summable_of_sum_range_le (fun n => (h.2.2 n).1) hb).hasSum
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun N => A N ω) atTop (𝓝 (S ω)) := by
    filter_upwards [hconv] with ω h using h.2.tendsto_sum_nat
  have hSmeas : AEStronglyMeasurable S μ :=
    (aemeasurable_of_tendsto_metrizable_ae' (fun N => (hAm N).measurable.aemeasurable) hlim).aestronglyMeasurable
  -- the dominating function
  set k : ℕ := ⌈p.toReal⌉₊ with hk
  have hpr : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hptop hp1
    simpa using this
  have hSk : ∫⁻ ω, ENNReal.ofReal (S ω) ^ k ∂μ ≤ (k.factorial : ℝ≥0∞) := by
    refine le_trans (lintegral_mono_ae ?_) (supmom k)
    filter_upwards [hconv, hlim] with ω h hl
    have ht : Tendsto (fun N => ENNReal.ofReal (A N ω) ^ k) atTop (𝓝 (ENNReal.ofReal (S ω) ^ k)) :=
      ((ENNReal.continuous_pow k).tendsto _).comp ((ENNReal.continuous_ofReal.tendsto _).comp hl)
    exact le_of_tendsto' ht fun N => le_iSup (fun N => ENNReal.ofReal (A N ω) ^ k) N
  have hdom : Tendsto (fun N => ∫⁻ ω, ‖A N ω - S ω‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun N ω => ‖A N ω - S ω‖ₑ ^ p.toReal) (f := fun _ => 0)
      (fun ω => 1 + ENNReal.ofReal (S ω) ^ k)
      (fun N => (((hAm N).aestronglyMeasurable.sub hSmeas).enorm.pow_const _))
      (fun N => by
        filter_upwards [hconv] with ω h
        have hle : A N ω ≤ S ω := sum_le_hasSum _ (fun i _ => (h.1 i).1) h.2
        have h0 : 0 ≤ A N ω := Finset.sum_nonneg fun n _ => (h.1 n).1
        set t := S ω - A N ω with ht
        have t0 : 0 ≤ t := by linarith
        rw [← enorm_neg, neg_sub, Real.enorm_eq_ofReal t0,
          ENNReal.ofReal_rpow_of_nonneg t0 (by linarith)]
        rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (pow_nonneg (by linarith) _)]
        apply ENNReal.ofReal_le_ofReal
        rcases le_total t 1 with h1 | h1
        · have := Real.rpow_le_one t0 h1 (by linarith : (0 : ℝ) ≤ p.toReal)
          have := pow_nonneg (show 0 ≤ S ω by linarith) k
          linarith
        · have e1 : t ^ p.toReal ≤ t ^ (k : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _)
          rw [Real.rpow_natCast] at e1
          have e2 : t ^ k ≤ S ω ^ k := pow_le_pow_left₀ t0 (by linarith) k
          linarith)
      (by
        rw [lintegral_add_left measurable_const]
        simp only [lintegral_const, measure_univ, mul_one]
        exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ne_top_of_le_ne_top (by simp) hSk⟩)
      (by
        filter_upwards [hlim] with ω hl
        have h1 : Tendsto (fun N => ‖A N ω - S ω‖ₑ) atTop (𝓝 0) := by
          have := (hl.sub_const (S ω))
          rw [sub_self] at this
          have h3 := (continuous_enorm.tendsto (0 : ℝ)).comp this
          rw [enorm_zero] at h3
          exact h3
        have h2 := (ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0 |>.comp h1
        rwa [ENNReal.zero_rpow_of_pos (by linarith)] at h2)
    simpa using this
  have hp0 : p ≠ 0 := by
    intro h; rw [h] at hp1; simp at hp1
  have hnorm : Tendsto (fun N => eLpNorm (fun ω => A N ω - S ω) p μ) atTop (𝓝 0) := by
    have e : ∀ N, eLpNorm (fun ω => A N ω - S ω) p μ =
        (∫⁻ ω, ‖A N ω - S ω‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := fun N =>
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop
    simp_rw [e]
    have := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0 |>.comp hdom
    rwa [ENNReal.zero_rpow_of_pos (by positivity)] at this
  refine ⟨S, ?_, hnorm⟩
  obtain ⟨N, hN⟩ := (hnorm.eventually (gt_mem_nhds zero_lt_one)).exists
  have hAN : MemLp (A N) p μ := MemLp.of_bound (hAm N).aestronglyMeasurable N (by
    filter_upwards [hG] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg (A_nonneg ω h.2.2 N)]
    exact A_le ω h.2.2 N)
  have hD : MemLp (fun ω => A N ω - S ω) p μ :=
    ⟨(hAm N).aestronglyMeasurable.sub hSmeas, hN.trans ENNReal.one_lt_top⟩
  have e : S = A N - fun ω => A N ω - S ω := by
    funext ω; simp
  rw [e]
  exact hAN.sub hD
