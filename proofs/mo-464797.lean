import OMAStatements.S_mo_464797

/-!
# Counterexample to orthogonal decomposition of L^2(ℝ, 𝒮)

Disproves `OMA.S_mo_464797.main` following https://mathoverflow.net/questions/464797.
Construct an orthonormal basis `{e_n}_{n ≥ 0}` of `L^2(ℝ)` extending `{1_{[k, k+1)}}_{k ≥ 0}`,
and define `G(λ) = 1_{[1, 2]}(λ) · rankOne(e_0^λ, e_1^λ)`. Then `G ≠ 0`, while for every `n ≥ 0`
and `F ∈ H_n`, `⟪G(λ), F(λ)⟫_{HS} = f(λ) ⟪e_n^λ, e_1^λ⟫ ⟪e_0^λ, e_n^λ⟫ = 0` a.e., so
`⟪G, F⟫ = 0` and hence `G ∉ closure (⨆ n, H_n)`.
-/

noncomputable section

open MeasureTheory Complex Filter OMA.S_mo_464797
open scoped InnerProductSpace ENNReal Topology

private lemma hsOp_ext {e : HilbertBasis ℕ ℂ L2R} {S T : HSOp e} (h : S.toCLM = T.toCLM) :
    S = T := by
  cases S; cases T; simp only at h; subst h; rfl

private lemma inner_HSOp_eq (e : HilbertBasis ℕ ℂ L2R) (S T : HSOp e) :
    inner ℂ S T = ∑' n : ℕ, inner ℂ (S.toCLM (e n)) (T.toCLM (e n)) := rfl

private lemma map_mul_left_vol {a : ℝ} (ha : a ≠ 0) :
    Measure.map (fun x : ℝ => a * x) volume = ENNReal.ofReal |a⁻¹| • volume := by
  ext s hs
  rw [Measure.map_apply (measurable_const_mul a) hs, Real.volume_preimage_mul_left ha,
    Measure.smul_apply, smul_eq_mul]

private lemma norm_scaleVec {a : ℝ} (ha : a ≠ 0) (v : L2R) : ‖scaleVec a v‖ = ‖v‖ := by
  have hcoe : (scaleVec a v : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ => (Real.sqrt |a| : ℂ) * v (a * x) := by
    unfold scaleVec
    rw [dif_neg ha]
    exact MemLp.coeFn_toLp _
  rw [Lp.norm_def, eLpNorm_congr_ae hcoe]
  have hm : AEMeasurable (fun x : ℝ => a * x) volume := (measurable_const_mul a).aemeasurable
  have h0 : (fun x : ℝ => (Real.sqrt |a| : ℂ) * v (a * x)) =
      (Real.sqrt |a| : ℂ) • ((v : ℝ → ℂ) ∘ (fun x : ℝ => a * x)) := rfl
  rw [h0, eLpNorm_const_smul,
    ← eLpNorm_map_measure (Lp.stronglyMeasurable v).aestronglyMeasurable hm,
    map_mul_left_vol ha, eLpNorm_smul_measure_of_ne_zero (by simp [ha]), smul_eq_mul, ← mul_assoc]
  have h1 : ‖((Real.sqrt |a| : ℝ) : ℂ)‖ₑ * ENNReal.ofReal |a⁻¹| ^ (1 / (2 : ℝ≥0∞)).toReal = 1 := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hp : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
    rw [hp, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (abs_nonneg _),
      abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr ha), Real.sqrt_one, ENNReal.ofReal_one]
  rw [h1, one_mul, Lp.norm_def]

private def scaleVecLinear (a : ℝ) : L2R →ₗ[ℂ] L2R where
  toFun := scaleVec a
  map_add' u v := by
    by_cases ha : a = 0
    · simp [scaleVec, ha]
    · unfold scaleVec
      rw [dif_neg ha, dif_neg ha, dif_neg ha]
      apply Lp.ext
      refine (MemLp.coeFn_toLp _).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
      have hq : Measure.QuasiMeasurePreserving (fun x : ℝ => a * x) volume volume :=
        ⟨measurable_const_mul a, by rw [map_mul_left_vol ha]; exact Measure.smul_absolutelyContinuous⟩
      have huv : (fun x => u (a * x) + v (a * x)) =ᵐ[volume] (fun x => (u + v : L2R) (a * x)) :=
        (hq.ae (Lp.coeFn_add u v)).mono fun x hx => hx.symm
      refine EventuallyEq.trans ?_
        (EventuallyEq.add (MemLp.coeFn_toLp _).symm (MemLp.coeFn_toLp _).symm)
      filter_upwards [huv] with x hx
      show ((Real.sqrt |a| : ℝ) : ℂ) * (u + v : L2R) (a * x) =
        ((Real.sqrt |a| : ℝ) : ℂ) * u (a * x) + ((Real.sqrt |a| : ℝ) : ℂ) * v (a * x)
      rw [← hx, mul_add]
  map_smul' c u := by
    by_cases ha : a = 0
    · simp [scaleVec, ha]
    · unfold scaleVec
      rw [dif_neg ha, dif_neg ha, RingHom.id_apply]
      apply Lp.ext
      refine (MemLp.coeFn_toLp _).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
      have hq : Measure.QuasiMeasurePreserving (fun x : ℝ => a * x) volume volume :=
        ⟨measurable_const_mul a, by rw [map_mul_left_vol ha]; exact Measure.smul_absolutelyContinuous⟩
      have hcu : (fun x => c * u (a * x)) =ᵐ[volume] (fun x => (c • u : L2R) (a * x)) :=
        (hq.ae (Lp.coeFn_smul c u)).mono fun x hx => hx.symm
      refine EventuallyEq.trans ?_ ((MemLp.coeFn_toLp _).const_smul c).symm
      filter_upwards [hcu] with x hx
      show ((Real.sqrt |a| : ℝ) : ℂ) * (c • u : L2R) (a * x) =
        c * (((Real.sqrt |a| : ℝ) : ℂ) * u (a * x))
      rw [← hx]; ring

private lemma inner_scaleVec {a : ℝ} (ha : a ≠ 0) (u v : L2R) :
    inner ℂ (scaleVec a u) (scaleVec a v) = inner ℂ u v := by
  let L : L2R →ₗᵢ[ℂ] L2R := ⟨scaleVecLinear a, fun x => norm_scaleVec ha x⟩
  exact L.inner_map_map u v

private lemma inner_rankOneOp (e : HilbertBasis ℕ ℂ L2R) (x₁ y₁ x₂ y₂ : L2R) :
    inner ℂ (rankOneOp e x₁ y₁) (rankOneOp e x₂ y₂) = inner ℂ y₂ y₁ * inner ℂ x₁ x₂ := by
  rw [inner_HSOp_eq]
  have h : (fun n : ℕ => inner ℂ ((rankOneOp e x₁ y₁).toCLM (e n))
      ((rankOneOp e x₂ y₂).toCLM (e n))) =
      fun n : ℕ => (inner ℂ y₂ (e n) * inner ℂ (e n) y₁) * inner ℂ x₁ x₂ := by
    ext n
    simp only [rankOneOp, InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
      ← inner_conj_symm (e n) y₁]
    ring
  rw [h, tsum_mul_right, e.tsum_inner_mul_inner]

private lemma norm_rankOneOp (e : HilbertBasis ℕ ℂ L2R) (x y : L2R) :
    ‖rankOneOp e x y‖ = ‖y‖ * ‖x‖ := by
  have hre (z : L2R) : (inner ℂ z z).re = ‖z‖ ^ 2 := by
    simpa using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) z).symm
  have him (z : L2R) : (inner ℂ z z).im = 0 := by
    have hc := Complex.ext_iff.mp (inner_conj_symm (𝕜 := ℂ) z z)
    simp only [Complex.conj_im] at hc
    linarith
  have hsq : ‖rankOneOp e x y‖ ^ 2 = (‖y‖ * ‖x‖) ^ 2 := by
    have h1 : ‖rankOneOp e x y‖ ^ 2 = (inner ℂ (rankOneOp e x y) (rankOneOp e x y)).re :=
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (rankOneOp e x y)
    rw [h1, inner_rankOneOp, Complex.mul_re, hre y, hre x, him y, him x]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private lemma rankOneOp_sub (e : HilbertBasis ℕ ℂ L2R) (x₁ y₁ x₂ y₂ : L2R) :
    rankOneOp e x₁ y₁ - rankOneOp e x₂ y₂ =
      rankOneOp e (x₁ - x₂) y₁ + rankOneOp e x₂ (y₁ - y₂) := by
  refine hsOp_ext (ContinuousLinearMap.ext fun z => ?_)
  have hl : (rankOneOp e x₁ y₁ - rankOneOp e x₂ y₂).toCLM z =
      InnerProductSpace.rankOne ℂ x₁ y₁ z - InnerProductSpace.rankOne ℂ x₂ y₂ z := by
    rw [sub_eq_add_neg, sub_eq_add_neg]; rfl
  have hr : (rankOneOp e (x₁ - x₂) y₁ + rankOneOp e x₂ (y₁ - y₂)).toCLM z =
      InnerProductSpace.rankOne ℂ (x₁ - x₂) y₁ z + InnerProductSpace.rankOne ℂ x₂ (y₁ - y₂) z := rfl
  rw [hl, hr]
  simp only [InnerProductSpace.rankOne_apply, inner_sub_left, smul_sub, sub_smul]
  abel

private lemma l2_secondCountable : SecondCountableTopology L2R := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact inferInstance

private lemma orthonormal_countable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [SecondCountableTopology E] {v : ι → E} (hv : Orthonormal ℂ v) : Countable ι := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  have hpick : ∀ i : ι, ∃ d ∈ D, dist (v i) d < Real.sqrt 2 / 2 := fun i =>
    Metric.mem_closure_iff.mp (hDd.closure_eq ▸ Set.mem_univ (v i)) (Real.sqrt 2 / 2) (by positivity)
  choose d hd hdist using hpick
  have : Countable D := hDc.to_subtype
  refine Function.Injective.countable (f := fun i => (⟨d i, hd i⟩ : D)) ?_
  intro i j hij
  by_contra hne
  have hdd : d i = d j := congrArg Subtype.val hij
  have h1 : dist (v i) (v j) < Real.sqrt 2 := calc
    dist (v i) (v j) ≤ dist (v i) (d i) + dist (d i) (v j) := dist_triangle _ _ _
    _ = dist (v i) (d i) + dist (v j) (d j) := by rw [dist_comm (d i) (v j), ← hdd]
    _ < Real.sqrt 2 / 2 + Real.sqrt 2 / 2 := add_lt_add (hdist i) (hdist j)
    _ = Real.sqrt 2 := add_halves _
  have h2 : dist (v i) (v j) ^ 2 = 2 := by
    rw [dist_eq_norm, @norm_sub_sq ℂ]
    simp [hv.1 i, hv.1 j, hv.2 hne]
    norm_num
  have h3 : dist (v i) (v j) ^ 2 < (Real.sqrt 2) ^ 2 :=
    pow_lt_pow_left₀ h1 dist_nonneg (by norm_num)
  rw [Real.sq_sqrt (by norm_num), h2] at h3
  exact lt_irrefl 2 h3

private def icoLp (a b : ℝ) : L2R :=
  indicatorConstLp 2 (measurableSet_Ico : MeasurableSet (Set.Ico a b))
    (by rw [Real.volume_Ico]; simp) (1 : ℂ)

private lemma orthonormal_unitIco :
    Orthonormal ℂ (fun n : ℕ => icoLp (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
  rw [orthonormal_iff_ite]
  intro m n
  split_ifs with hmn
  · subst hmn
    have hnorm : ‖icoLp (m : ℝ) ((m + 1 : ℕ) : ℝ)‖ = 1 := by
      rw [icoLp, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, Measure.real_def,
        Real.volume_Ico]
      have hsub : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
      rw [hsub, ENNReal.ofReal_one, ENNReal.toReal_one, Real.one_rpow, one_mul]
    have hsq : (inner ℂ (icoLp (m : ℝ) ((m + 1 : ℕ) : ℝ))
        (icoLp (m : ℝ) ((m + 1 : ℕ) : ℝ))).re = 1 := by
      have hnsq : ‖icoLp (m : ℝ) ((m + 1 : ℕ) : ℝ)‖ ^ 2 =
          (inner ℂ (icoLp (m : ℝ) ((m + 1 : ℕ) : ℝ))
            (icoLp (m : ℝ) ((m + 1 : ℕ) : ℝ))).re :=
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _
      rw [← hnsq, hnorm, one_pow]
    have him : (inner ℂ (icoLp (m : ℝ) ((m + 1 : ℕ) : ℝ))
        (icoLp (m : ℝ) ((m + 1 : ℕ) : ℝ))).im = 0 := by
      have hc := Complex.ext_iff.mp (inner_conj_symm (𝕜 := ℂ)
        (icoLp (m : ℝ) ((m + 1 : ℕ) : ℝ)) (icoLp (m : ℝ) ((m + 1 : ℕ) : ℝ)))
      simp only [Complex.conj_im] at hc
      linarith
    exact Complex.ext hsq him
  · rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := volume)
        (s := Set.Ico (m : ℝ) ((m + 1 : ℕ) : ℝ))
        (hs := measurableSet_Ico) (hμs := by rw [Real.volume_Ico]; simp) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (μ := volume)
        (s := Set.Ico (n : ℝ) ((n + 1 : ℕ) : ℝ))
        (hs := measurableSet_Ico) (hμs := by rw [Real.volume_Ico]; simp) (c := (1 : ℂ))] with x hxm hxn
    change inner ℂ ((icoLp (m : ℝ) ((m + 1 : ℕ) : ℝ)) x)
      ((icoLp (n : ℝ) ((n + 1 : ℕ) : ℝ)) x) = 0
    simp only [icoLp] at hxm hxn ⊢
    rw [hxm, hxn]
    by_cases hx1 : x ∈ Set.Ico (m : ℝ) ((m + 1 : ℕ) : ℝ)
    · have hx2 : x ∉ Set.Ico (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
        intro hx2
        rcases lt_or_gt_of_ne hmn with h | h
        · have hcast : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
          linarith [hx1.2, hx2.1]
        · have hcast : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
          linarith [hx2.2, hx1.1]
      rw [Set.indicator_of_notMem hx2, inner_zero_right]
    · rw [Set.indicator_of_notMem hx1, inner_zero_left]

private lemma scaleVec_icoLp {lam : ℝ} (hlam : 0 < lam) (a b : ℝ) :
    scaleVec lam (icoLp a b) = (Real.sqrt lam : ℂ) • icoLp (a / lam) (b / lam) := by
  unfold scaleVec
  rw [dif_neg hlam.ne']
  apply Lp.ext
  refine (MemLp.coeFn_toLp _).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
  have hq : Measure.QuasiMeasurePreserving (fun x : ℝ => lam * x) volume volume :=
    ⟨measurable_const_mul lam, by rw [map_mul_left_vol hlam.ne']; exact Measure.smul_absolutelyContinuous⟩
  have hae1 : (fun x : ℝ => (icoLp a b) (lam * x)) =ᵐ[volume]
      fun x => (Set.Ico a b).indicator (fun _ => (1 : ℂ)) (lam * x) :=
    hq.ae indicatorConstLp_coeFn
  have hae2 : (icoLp (a / lam) (b / lam) : ℝ → ℂ) =ᵐ[volume]
      (Set.Ico (a / lam) (b / lam)).indicator (fun _ => (1 : ℂ)) :=
    indicatorConstLp_coeFn
  filter_upwards [hae1, hae2] with x hx1 hx2
  show ((Real.sqrt |lam| : ℝ) : ℂ) * (icoLp a b) (lam * x) =
    (Real.sqrt lam : ℂ) * (icoLp (a / lam) (b / lam)) x
  rw [hx1, hx2, abs_of_pos hlam]
  have heq : lam * x ∈ Set.Ico a b ↔ x ∈ Set.Ico (a / lam) (b / lam) := by
    simp only [Set.mem_Ico, div_le_iff₀ hlam, lt_div_iff₀ hlam, mul_comm x lam]
  by_cases hx : x ∈ Set.Ico (a / lam) (b / lam)
  · rw [Set.indicator_of_mem (heq.mpr hx), Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem (mt heq.mp hx), Set.indicator_of_notMem hx]

private lemma norm_sub_icoLp_le (a₁ b₁ a₂ b₂ : ℝ) :
    ‖icoLp a₁ b₁ - icoLp a₂ b₂‖ ≤ Real.sqrt (|a₁ - a₂| + |b₁ - b₂|) := by
  let s : Set ℝ := Set.Ico (min a₁ a₂) (max a₁ a₂) ∪ Set.Ico (min b₁ b₂) (max b₁ b₂)
  have hs : MeasurableSet s := measurableSet_Ico.union measurableSet_Ico
  have hvol : volume s ≤ ENNReal.ofReal (|a₁ - a₂| + |b₁ - b₂|) := by
    calc
      volume s ≤ volume (Set.Ico (min a₁ a₂) (max a₁ a₂)) +
          volume (Set.Ico (min b₁ b₂) (max b₁ b₂)) := measure_union_le _ _
      _ = ENNReal.ofReal (max a₁ a₂ - min a₁ a₂) + ENNReal.ofReal (max b₁ b₂ - min b₁ b₂) := by
          rw [Real.volume_Ico, Real.volume_Ico]
      _ = ENNReal.ofReal |a₁ - a₂| + ENNReal.ofReal |b₁ - b₂| := by
          have hmax (u v : ℝ) : max u v - min u v = |u - v| := by
            rcases le_total u v with huv | huv
            · rw [max_eq_right huv, min_eq_left huv, abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
            · rw [max_eq_left huv, min_eq_right huv, abs_of_nonneg (sub_nonneg.mpr huv)]
          rw [hmax a₁ a₂, hmax b₁ b₂]
      _ = ENNReal.ofReal (|a₁ - a₂| + |b₁ - b₂|) :=
          (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)).symm
  have hsfin : volume s < ⊤ := hvol.trans_lt ENNReal.ofReal_lt_top
  let maj : L2R := indicatorConstLp 2 hs hsfin.ne (1 : ℂ)
  have hmono : ∀ᵐ x ∂volume, ‖(icoLp a₁ b₁ - icoLp a₂ b₂ : L2R) x‖ ≤ ‖maj x‖ := by
    filter_upwards [Lp.coeFn_sub (icoLp a₁ b₁) (icoLp a₂ b₂),
      indicatorConstLp_coeFn (p := 2) (μ := volume) (s := Set.Ico a₁ b₁)
        (hs := measurableSet_Ico) (hμs := by rw [Real.volume_Ico]; simp) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (μ := volume) (s := Set.Ico a₂ b₂)
        (hs := measurableSet_Ico) (hμs := by rw [Real.volume_Ico]; simp) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (μ := volume) (s := s)
        (hs := hs) (hμs := hsfin.ne) (c := (1 : ℂ))] with
      x hsub h1 h2 hm
    rw [hsub, Pi.sub_apply]
    dsimp only [icoLp, maj] at h1 h2 hm ⊢
    rw [h1, h2, hm]
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs, norm_one]
      by_cases hA : x ∈ Set.Ico a₁ b₁ <;> by_cases hB : x ∈ Set.Ico a₂ b₂ <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hA, hB]
    · have hA : x ∉ Set.Ico (min a₁ a₂) (max a₁ a₂) := fun h => hxs (Or.inl h)
      have hB : x ∉ Set.Ico (min b₁ b₂) (max b₁ b₂) := fun h => hxs (Or.inr h)
      have ha_iff : a₁ ≤ x ↔ a₂ ≤ x := by
        simp only [Set.mem_Ico, not_and_or, not_le, not_lt, lt_min_iff, max_le_iff] at hA
        rcases hA with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> constructor <;> intro <;> linarith
      have hb_iff : x < b₁ ↔ x < b₂ := by
        simp only [Set.mem_Ico, not_and_or, not_le, not_lt, lt_min_iff, max_le_iff] at hB
        rcases hB with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> constructor <;> intro <;> linarith
      have hab : x ∈ Set.Ico a₁ b₁ ↔ x ∈ Set.Ico a₂ b₂ :=
        ⟨fun h => ⟨ha_iff.mp h.1, hb_iff.mp h.2⟩, fun h => ⟨ha_iff.mpr h.1, hb_iff.mpr h.2⟩⟩
      by_cases hA1 : x ∈ Set.Ico a₁ b₁
      · rw [Set.indicator_of_mem hA1, Set.indicator_of_mem (hab.mp hA1), sub_self, norm_zero]
        exact norm_nonneg _
      · rw [Set.indicator_of_notMem hA1, Set.indicator_of_notMem (mt hab.mpr hA1), sub_self,
          norm_zero]
        exact norm_nonneg _
  have hle : ‖icoLp a₁ b₁ - icoLp a₂ b₂‖ ≤ ‖maj‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp maj).eLpNorm_ne_top (eLpNorm_mono_ae hmono)
  have hmaj : ‖maj‖ ≤ Real.sqrt (|a₁ - a₂| + |b₁ - b₂|) := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul, Measure.real_def]
    have hp : (1 : ℝ) / ENNReal.toReal 2 = 1 / 2 := by norm_num
    rw [hp, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal (by positivity) hvol) (by norm_num)
  exact hle.trans hmaj

private lemma continuousOn_scaleVec_icoLp (a b : ℝ) :
    ContinuousOn (fun lam : ℝ => scaleVec lam (icoLp a b)) (Set.Icc 1 2) := by
  have hIco : ContinuousOn (fun lam : ℝ => icoLp (a / lam) (b / lam)) (Set.Icc 1 2) := by
    rw [Metric.continuousOn_iff]
    intro l₀ hl₀ ε hε
    have hl0_ne : l₀ ≠ 0 := by linarith [hl₀.1]
    have hca : ContinuousAt (fun lam : ℝ => a / lam) l₀ :=
      continuousAt_const.div continuousAt_id hl0_ne
    have hcb : ContinuousAt (fun lam : ℝ => b / lam) l₀ :=
      continuousAt_const.div continuousAt_id hl0_ne
    have hlim : Tendsto (fun lam : ℝ => |a / lam - a / l₀| + |b / lam - b / l₀|)
        (𝓝 l₀) (𝓝 (|a / l₀ - a / l₀| + |b / l₀ - b / l₀|)) :=
      ((hca.sub continuousAt_const).abs).add ((hcb.sub continuousAt_const).abs)
    simp only [sub_self, abs_zero, add_zero] at hlim
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp hlim (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨δ, hδ, fun lam _ hdist => ?_⟩
    have hbound := norm_sub_icoLp_le (a / lam) (b / lam) (a / l₀) (b / l₀)
    have hlt : |a / lam - a / l₀| + |b / lam - b / l₀| < ε ^ 2 := by
      have hb := hball hdist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hb
      exact hb
    calc
      dist (icoLp (a / lam) (b / lam)) (icoLp (a / l₀) (b / l₀))
        = ‖icoLp (a / lam) (b / lam) - icoLp (a / l₀) (b / l₀)‖ := dist_eq_norm _ _
      _ ≤ Real.sqrt (|a / lam - a / l₀| + |b / lam - b / l₀|) := hbound
      _ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (add_nonneg (abs_nonneg _) (abs_nonneg _)) hlt
      _ = ε := Real.sqrt_sq hε.le
  have hsmul : ContinuousOn
      (fun lam : ℝ => (Real.sqrt lam : ℂ) • icoLp (a / lam) (b / lam)) (Set.Icc 1 2) :=
    (Continuous.continuousOn (Complex.continuous_ofReal.comp Real.continuous_sqrt)).smul hIco
  refine hsmul.congr (fun lam hlam => ?_)
  exact scaleVec_icoLp (by linarith [hlam.1]) a b

private lemma continuousOn_rankOneOp (e : HilbertBasis ℕ ℂ L2R) {x y : ℝ → L2R}
    {s : Set ℝ} (hx : ContinuousOn x s) (hy : ContinuousOn y s) :
    ContinuousOn (fun lam : ℝ => rankOneOp e (x lam) (y lam)) s := by
  rw [Metric.continuousOn_iff]
  intro l₀ hl₀ ε hε
  obtain ⟨δx, hδx, hbx⟩ := Metric.continuousOn_iff.mp hx l₀ hl₀
    (ε / (2 * (‖y l₀‖ + 1))) (div_pos hε (by positivity))
  obtain ⟨δy, hδy, hby⟩ := Metric.continuousOn_iff.mp hy l₀ hl₀
    (min (1 / 2) (ε / (2 * (‖x l₀‖ + 1)))) (lt_min (by norm_num) (div_pos hε (by positivity)))
  refine ⟨min δx δy, lt_min hδx hδy, fun lam hlam hdist => ?_⟩
  have hdx := hbx lam hlam (hdist.trans_le (min_le_left _ _))
  have hdy := hby lam hlam (hdist.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at hdx hdy
  have hyle : ‖y lam‖ ≤ ‖y l₀‖ + 1 := by
    have h1 := norm_le_norm_add_norm_sub' (y lam) (y l₀)
    linarith [hdy.le, min_le_left (1 / 2 : ℝ) (ε / (2 * (‖x l₀‖ + 1)))]
  calc
    dist (rankOneOp e (x lam) (y lam)) (rankOneOp e (x l₀) (y l₀))
      = ‖rankOneOp e (x lam) (y lam) - rankOneOp e (x l₀) (y l₀)‖ := dist_eq_norm _ _
    _ = ‖rankOneOp e (x lam - x l₀) (y lam) + rankOneOp e (x l₀) (y lam - y l₀)‖ := by
        rw [rankOneOp_sub]
    _ ≤ ‖rankOneOp e (x lam - x l₀) (y lam)‖ + ‖rankOneOp e (x l₀) (y lam - y l₀)‖ :=
        norm_add_le _ _
    _ = ‖y lam‖ * ‖x lam - x l₀‖ + ‖y lam - y l₀‖ * ‖x l₀‖ := by
        rw [norm_rankOneOp, norm_rankOneOp]
    _ ≤ (‖y l₀‖ + 1) * ‖x lam - x l₀‖ + ‖y lam - y l₀‖ * (‖x l₀‖ + 1) := by
        gcongr; linarith
    _ < (‖y l₀‖ + 1) * (ε / (2 * (‖y l₀‖ + 1))) +
          (ε / (2 * (‖x l₀‖ + 1))) * (‖x l₀‖ + 1) := by
        refine add_lt_add ?_ ?_
        · exact mul_lt_mul_of_pos_left hdx (by positivity)
        · exact mul_lt_mul_of_pos_right (hdy.trans_le (min_le_right _ _)) (by positivity)
    _ = ε := by field_simp; ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464797.main) := by
  intro hmain
  let u : ℕ → L2R := fun n => icoLp (n : ℝ) ((n + 1 : ℕ) : ℝ)
  have hu : Orthonormal ℂ u := orthonormal_unitIco
  have hu_inj : Function.Injective u := fun i j hij => by
    by_contra hne
    have h2 : inner ℂ (u i) (u j) = 0 := hu.2 hne
    rw [hij] at h2
    have hsq : ‖u j‖ ^ 2 = (inner ℂ (u j) (u j)).re := by
      simpa using InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (u j)
    rw [h2, Complex.zero_re, hu.1 j, one_pow] at hsq
    norm_num at hsq
  have hsu : Orthonormal ℂ ((↑) : Set.range u → L2R) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_, n, rfl⟩; exact hu.1 n
    · rintro ⟨_, m, rfl⟩ ⟨_, n, rfl⟩ hne
      refine hu.2 (fun h => hne ?_)
      exact Subtype.ext (congrArg u h)
  obtain ⟨w, b, hsub, hcoe⟩ := Orthonormal.exists_hilbertBasis_extension hsu
  have : SecondCountableTopology L2R := l2_secondCountable
  have hw_count : Countable w := orthonormal_countable b.orthonormal
  have hw_inf : Infinite w :=
    ((Set.infinite_range_of_injective hu_inj).mono hsub).to_subtype
  let σ₀ : ℕ ≃ w :=
    (@Denumerable.eqv w (@Denumerable.ofEncodableOfInfinite w (Encodable.ofCountable w) hw_inf)).symm
  let w0 : w := ⟨u 0, hsub ⟨0, rfl⟩⟩
  let w1 : w := ⟨u 1, hsub ⟨1, rfl⟩⟩
  have hw01 : w0 ≠ w1 := by
    intro h
    have h01 : u 0 = u 1 := congrArg Subtype.val h
    exact absurd (hu_inj h01) (by decide)
  let σ₁ : ℕ ≃ w := (Equiv.swap 0 (σ₀.symm w0)).trans σ₀
  have hσ1_0 : σ₁ 0 = w0 := by simp [σ₁]
  have hne0 : σ₁.symm w1 ≠ 0 := by
    intro h
    have h1 := congrArg σ₁ h
    rw [Equiv.apply_symm_apply, hσ1_0] at h1
    exact hw01 h1.symm
  let σ : ℕ ≃ w := (Equiv.swap 1 (σ₁.symm w1)).trans σ₁
  have hσ0 : σ 0 = w0 := by
    have hsw : Equiv.swap 1 (σ₁.symm w1) 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) hne0.symm
    simp [σ, hsw, hσ1_0]
  have hσ1 : σ 1 = w1 := by simp [σ]
  have hv_ortho : Orthonormal ℂ (fun n : ℕ => b (σ n)) := b.orthonormal.comp _ σ.injective
  have hv_span : ⊤ ≤ (Submodule.span ℂ (Set.range (fun n : ℕ => b (σ n)))).topologicalClosure := by
    have hr : Set.range (fun n : ℕ => b (σ n)) = Set.range b :=
      Set.ext fun x => ⟨fun ⟨n, hn⟩ => ⟨σ n, hn⟩, fun ⟨y, hy⟩ => ⟨σ.symm y, by simpa using hy⟩⟩
    rw [hr, b.dense_span]
  let e : HilbertBasis ℕ ℂ L2R := HilbertBasis.mk hv_ortho hv_span
  have he0 : e 0 = u 0 := by
    change HilbertBasis.mk hv_ortho hv_span 0 = u 0
    rw [HilbertBasis.coe_mk, hσ0, hcoe]
  have he1 : e 1 = u 1 := by
    change HilbertBasis.mk hv_ortho hv_span 1 = u 1
    rw [HilbertBasis.coe_mk, hσ1, hcoe]
  let gFun : ℝ → HSOp e :=
    (Set.Icc (1 : ℝ) 2).indicator (fun lam => rankOneOp e (scaleVec lam (e 0)) (scaleVec lam (e 1)))
  have hg_cont : ContinuousOn (fun lam : ℝ => rankOneOp e (scaleVec lam (e 0)) (scaleVec lam (e 1)))
      (Set.Icc 1 2) := by
    refine continuousOn_rankOneOp e ?_ ?_
    · have hu0 : u 0 = icoLp 0 1 := by simp [u]
      rw [he0, hu0]
      exact continuousOn_scaleVec_icoLp 0 1
    · have hu1 : u 1 = icoLp 1 2 := by simp [u]; norm_num
      rw [he1, hu1]
      exact continuousOn_scaleVec_icoLp 1 2
  have hg_meas : AEStronglyMeasurable gFun volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
      (hg_cont.aestronglyMeasurable measurableSet_Icc)
  have hg_norm : ∀ lam : ℝ, lam ∈ Set.Icc (1 : ℝ) 2 → ‖gFun lam‖ = 1 := fun lam hlam => by
    have hne : lam ≠ 0 := by linarith [hlam.1]
    simp only [gFun, Set.indicator_of_mem hlam, norm_rankOneOp, norm_scaleVec hne,
      e.orthonormal.1 0, e.orthonormal.1 1, mul_one]
  let maj : L2R :=
    indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Set.Icc (1 : ℝ) 2))
      (by rw [Real.volume_Icc]; simp) (1 : ℂ)
  have hg_mem : MemLp gFun 2 volume := by
    refine ⟨hg_meas, (eLpNorm_mono_ae ?_).trans_lt (Lp.memLp maj).eLpNorm_lt_top⟩
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := volume)
      (hs := (measurableSet_Icc : MeasurableSet (Set.Icc (1 : ℝ) 2)))
      (hμs := by rw [Real.volume_Icc]; simp) (c := (1 : ℂ))] with lam hlam
    rw [hlam]
    by_cases hm : lam ∈ Set.Icc (1 : ℝ) 2
    · rw [hg_norm lam hm, Set.indicator_of_mem hm, norm_one]
    · simp [gFun, Set.indicator_of_notMem hm]
  let G : Lp (HSOp e) 2 (volume : Measure ℝ) := hg_mem.toLp gFun
  have hG_ne : G ≠ 0 := by
    intro hG0
    have hae : gFun =ᵐ[volume] 0 := by
      refine (MemLp.coeFn_toLp hg_mem).symm.trans ?_
      have hG0' : hg_mem.toLp gFun = 0 := hG0
      rw [hG0']
      exact Lp.coeFn_zero (HSOp e) 2 volume
    have hvol0 : volume {lam : ℝ | gFun lam ≠ 0} = 0 := ae_iff.mp hae
    have hsub_icc : Set.Icc (1 : ℝ) 2 ⊆ {lam : ℝ | gFun lam ≠ 0} := fun lam hlam => by
      intro h0
      have hn := hg_norm lam hlam
      rw [h0, norm_zero] at hn
      norm_num at hn
    have hle : volume (Set.Icc (1 : ℝ) 2) ≤ 0 := (measure_mono hsub_icc).trans hvol0.le
    rw [Real.volume_Icc] at hle
    norm_num at hle
  have hortho : ∀ n : ℕ, HSubspace e n ≤ LinearMap.ker (innerSL ℂ G).toLinearMap := by
    intro n F hF
    rcases hF with ⟨f, hf⟩
    change inner ℂ G F = 0
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [MemLp.coeFn_toLp hg_mem, hf] with lam hGlam hFlam
    change inner ℂ ((hg_mem.toLp gFun : Lp (HSOp e) 2 volume) lam) (F lam) = 0
    rw [hGlam, hFlam]
    by_cases hm : lam ∈ Set.Icc (1 : ℝ) 2
    · have hne : lam ≠ 0 := by linarith [hm.1]
      simp only [gFun, Set.indicator_of_mem hm, projOp, inner_smul_right,
        inner_rankOneOp, inner_scaleVec hne]
      have h0 : inner ℂ (e n) (e 1) * inner ℂ (e 0) (e n) = 0 := by
        by_cases hn : n = 0
        · subst hn; rw [e.orthonormal.2 (by decide), zero_mul]
        · rw [e.orthonormal.2 (Ne.symm hn), mul_zero]
      rw [h0, mul_zero]
    · simp [gFun, Set.indicator_of_notMem hm]
  have hker_le : (⨆ n : ℕ, HSubspace e n).topologicalClosure ≤
      LinearMap.ker (innerSL ℂ G).toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · exact iSup_le hortho
    · exact isClosed_eq (innerSL ℂ G).continuous continuous_const
  have hG_mem : G ∈ (⨆ n : ℕ, HSubspace e n).topologicalClosure := by
    rw [hmain e]; trivial
  have hGG : inner ℂ G G = 0 := hker_le hG_mem
  exact hG_ne (inner_self_eq_zero.mp hGG)

end
