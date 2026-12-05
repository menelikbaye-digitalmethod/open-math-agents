import OMAStatements.S_mo_277491

/-!
Disproof of MathOverflow 277491 (`OMA.S_mo_277491.main`).

Working in `ℝ^1 = EuclideanSpace ℝ (Fin 1)` with smooth positive symmetric weight
`w x = 1 + 1000 / (1 + 100 * (x 0 - 500)^2) + 1000 / (1 + 100 * (x 0 + 500)^2)`,
we take `A = Metric.ball 500 (1 / 20)`, `f = g = 1_A`, and `k = 1_{ball 0 1}`.
Then `μ A ≥ 80` gives `LHS ≥ (μ A)^2 ≥ 6400`, whereas `μ A ≤ 200.1 < 800 ≤ μ (ball 0 400)`
forces `A* ⊆ ball 0 400` with `w ≤ 2` on `ball 0 400` and `k* ≤ k`, so
`RHS ≤ 4 * μ (A*) ≤ 4 * μ A ≤ 800.4 < 6400`.
-/

namespace MO277491

open MeasureTheory Filter Topology OMA.S_mo_277491
open scoped ENNReal

abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

noncomputable def cPt : E1 :=
  WithLp.toLp 2 (fun _ => (500 : ℝ))

@[simp]
lemma cPt_apply (i : Fin 1) : cPt i = 500 := rfl

noncomputable def w (x : E1) : ℝ :=
  1 + 1000 / (1 + 100 * (x 0 - 500) ^ 2) + 1000 / (1 + 100 * (x 0 + 500) ^ 2)

lemma w_continuous : Continuous w := by
  unfold w
  have hcoord : Continuous fun x : E1 => x 0 := PiLp.continuous_apply _ _ 0
  refine (continuous_const.add (continuous_const.div ?_ fun x => by positivity)).add
    (continuous_const.div ?_ fun x => by positivity)
  · exact continuous_const.add (continuous_const.mul ((hcoord.sub continuous_const).pow 2))
  · exact continuous_const.add (continuous_const.mul ((hcoord.add continuous_const).pow 2))

lemma w_pos (x : E1) : 0 < w x := by
  unfold w
  positivity

lemma w_ge_one (x : E1) : 1 ≤ w x := by
  unfold w
  have h1 : 0 ≤ 1000 / (1 + 100 * (x 0 - 500) ^ 2) := by positivity
  have h2 : 0 ≤ 1000 / (1 + 100 * (x 0 + 500) ^ 2) := by positivity
  linarith

lemma w_le_2001 (x : E1) : w x ≤ 2001 := by
  unfold w
  have hd1 : 1 ≤ 1 + 100 * (x 0 - 500) ^ 2 := by
    have : 0 ≤ 100 * (x 0 - 500) ^ 2 := by positivity
    linarith
  have hd2 : 1 ≤ 1 + 100 * (x 0 + 500) ^ 2 := by
    have : 0 ≤ 100 * (x 0 + 500) ^ 2 := by positivity
    linarith
  have h1 : 1000 / (1 + 100 * (x 0 - 500) ^ 2) ≤ 1000 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h2 : 1000 / (1 + 100 * (x 0 + 500) ^ 2) ≤ 1000 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith

noncomputable def μ : Measure E1 :=
  weightedMeasure w

abbrev A : Set E1 :=
  Metric.ball cPt (1 / 20)

abbrev K : Set E1 :=
  Metric.ball 0 1

noncomputable def f : E1 → ℝ :=
  Set.indicator A (fun _ => 1)

noncomputable def kFun : E1 → ℝ :=
  Set.indicator K (fun _ => 1)

lemma volume_ball_E1 (x : E1) {r : ℝ} (_hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (2 * r) := by
  have hb := InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp) x r
  norm_num at hb
  rw [hb, mul_comm, ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma μ_apply {S : Set E1} (hS : MeasurableSet S) :
    μ S = ∫⁻ x in S, ENNReal.ofReal (w x) ∂volume :=
  withDensity_apply _ hS

lemma μ_ge_mul_vol {S : Set E1} (hS : MeasurableSet S) {c : ℝ} (hc : ∀ x ∈ S, c ≤ w x) :
    ENNReal.ofReal c * volume S ≤ μ S := by
  rw [μ_apply hS]
  calc ENNReal.ofReal c * volume S
      = ∫⁻ _x in S, ENNReal.ofReal c ∂volume := (setLIntegral_const S (ENNReal.ofReal c)).symm
    _ ≤ ∫⁻ x in S, ENNReal.ofReal (w x) ∂volume :=
        setLIntegral_mono' hS fun x hx => ENNReal.ofReal_le_ofReal (hc x hx)

lemma μ_le_mul_vol {S : Set E1} (hS : MeasurableSet S) {C : ℝ} (hC : ∀ x ∈ S, w x ≤ C) :
    μ S ≤ ENNReal.ofReal C * volume S := by
  rw [μ_apply hS]
  calc ∫⁻ x in S, ENNReal.ofReal (w x) ∂volume
      ≤ ∫⁻ _x in S, ENNReal.ofReal C ∂volume :=
        setLIntegral_mono' hS fun x hx => ENNReal.ofReal_le_ofReal (hC x hx)
    _ = ENNReal.ofReal C * volume S := setLIntegral_const S (ENNReal.ofReal C)

lemma w_ge_800_on_A {x : E1} (hx : x ∈ A) : 800 ≤ w x := by
  have hdist : dist x cPt < 1 / 20 := hx
  have hcoord : |x 0 - 500| < 1 / 20 := by
    have h1 : |x 0 - 500| = ‖(x - cPt) 0‖ := by simp [Real.norm_eq_abs]
    rw [h1]
    exact (PiLp.norm_apply_le (x - cPt) 0).trans_lt (by simpa [dist_eq_norm] using hdist)
  have hsq : (x 0 - 500) ^ 2 < 1 / 400 := by
    have hlt : |x 0 - 500| ^ 2 < (1 / 20) ^ 2 := by
      nlinarith [abs_nonneg (x 0 - 500)]
    norm_num at hlt
    simpa [sq_abs] using hlt
  have hden : 1 + 100 * (x 0 - 500) ^ 2 < 5 / 4 := by linarith
  have hden_pos : 0 < 1 + 100 * (x 0 - 500) ^ 2 := by positivity
  have hterm1 : 800 ≤ 1000 / (1 + 100 * (x 0 - 500) ^ 2) :=
    (le_div_iff₀ hden_pos).mpr (by linarith)
  have hterm2 : 0 ≤ 1 + 1000 / (1 + 100 * (x 0 + 500) ^ 2) := by positivity
  unfold w
  linarith

lemma w_le_2_on_ball400 {x : E1} (hx : x ∈ Metric.ball (0 : E1) 400) : w x ≤ 2 := by
  have hcoord : |x 0| < 400 := by
    have h1 : |x 0| = ‖x 0‖ := (Real.norm_eq_abs _).symm
    rw [h1]
    exact (PiLp.norm_apply_le x 0).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
  have hb1 : 100 ≤ |x 0 - 500| := by
    have := abs_lt.mp hcoord
    exact le_abs.mpr (Or.inr (by linarith))
  have hb2 : 100 ≤ |x 0 + 500| := by
    have := abs_lt.mp hcoord
    exact le_abs.mpr (Or.inl (by linarith))
  have hsq1 : 10000 ≤ (x 0 - 500) ^ 2 := by
    have : 100 ^ 2 ≤ |x 0 - 500| ^ 2 := by nlinarith
    norm_num at this
    simpa [sq_abs] using this
  have hsq2 : 10000 ≤ (x 0 + 500) ^ 2 := by
    have : 100 ^ 2 ≤ |x 0 + 500| ^ 2 := by nlinarith
    norm_num at this
    simpa [sq_abs] using this
  have hden1 : 1000001 ≤ 1 + 100 * (x 0 - 500) ^ 2 := by linarith
  have hden2 : 1000001 ≤ 1 + 100 * (x 0 + 500) ^ 2 := by linarith
  have ht1 : 1000 / (1 + 100 * (x 0 - 500) ^ 2) ≤ 1 / 2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have ht2 : 1000 / (1 + 100 * (x 0 + 500) ^ 2) ≤ 1 / 2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold w
  linarith

lemma μ_A_ge : ENNReal.ofReal 80 ≤ μ A := by
  have hge := μ_ge_mul_vol (S := A) measurableSet_ball fun x hx => w_ge_800_on_A hx
  rw [volume_ball_E1 cPt (by norm_num), ← ENNReal.ofReal_mul (by norm_num)] at hge
  norm_num at hge
  simpa using hge

lemma μ_A_le : μ A ≤ ENNReal.ofReal (2001 / 10) := by
  have hle := μ_le_mul_vol (S := A) measurableSet_ball fun x _ => w_le_2001 x
  rw [volume_ball_E1 cPt (by norm_num), ← ENNReal.ofReal_mul (by norm_num)] at hle
  norm_num at hle
  exact hle

lemma μ_K_lt_top : μ K < ⊤ := by
  have hle := μ_le_mul_vol (S := K) measurableSet_ball fun x _ => w_le_2001 x
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
    rw [volume_ball_E1 0 (by norm_num)]
    exact ENNReal.ofReal_lt_top))

lemma μ_ball400_ge : ENNReal.ofReal 800 ≤ μ (Metric.ball (0 : E1) 400) := by
  have hge := μ_ge_mul_vol (S := Metric.ball (0 : E1) 400) measurableSet_ball
    fun x _ => w_ge_one x
  rw [volume_ball_E1 0 (by norm_num), ← ENNReal.ofReal_mul (by norm_num)] at hge
  norm_num at hge
  simpa using hge

lemma indicator_ball_measurable (c : E1) (r : ℝ) :
    Measurable (Set.indicator (Metric.ball c r) (fun _ => (1 : ℝ))) :=
  measurable_const.indicator measurableSet_ball

lemma indicator_ball_nonneg (c : E1) (r : ℝ) (x : E1) :
    0 ≤ Set.indicator (Metric.ball c r) (fun _ => (1 : ℝ)) x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x

lemma indicator_ball_tendsto_zero (c : E1) (r : ℝ) :
    Tendsto (Set.indicator (Metric.ball c r) (fun _ => (1 : ℝ))) (cocompact E1) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  have hev : ∀ᶠ x in cocompact E1, x ∉ Metric.closedBall c r :=
    (isCompact_closedBall c r).compl_mem_cocompact
  refine hev.mono fun x hx => ?_
  have hnot : x ∉ Metric.ball c r := fun hmem => hx (Metric.ball_subset_closedBall hmem)
  simp [Set.indicator_of_notMem hnot]

lemma indicator_superlevel_lt_top {S : Set E1} (hμ : μ S < ⊤) (t : ℝ) (ht : 0 < t) :
    μ {y : E1 | t < |Set.indicator S (fun _ => (1 : ℝ)) y|} < ⊤ := by
  refine lt_of_le_of_lt (measure_mono fun y hy => ?_) hμ
  by_contra hnot
  simp [Set.indicator_of_notMem hnot] at hy
  linarith

lemma setStar_empty : setStar μ ∅ = ∅ := by
  unfold setStar
  have hs : sInf {r : ℝ | 0 ≤ r ∧ μ ∅ ≤ μ (Metric.ball 0 r)} = 0 :=
    le_antisymm
      (csInf_le ⟨0, fun _ h => h.1⟩ ⟨le_rfl, by simp⟩)
      (Real.sInf_nonneg fun _ h => h.1)
  rw [hs]
  simp

lemma symmDec_indicator (S : Set E1) (x : E1) :
    symmDec μ (Set.indicator S (fun _ => (1 : ℝ))) x =
      Set.indicator (setStar μ S) (fun _ => (1 : ℝ≥0∞)) x := by
  unfold symmDec
  have hcongr : Set.EqOn
      (fun t : ℝ => Set.indicator (setStar μ {y | t < |Set.indicator S (fun _ => (1 : ℝ)) y|})
        (fun _ => (1 : ℝ≥0∞)) x)
      (Set.indicator (Set.Ioo (0 : ℝ) 1)
        (fun _ => Set.indicator (setStar μ S) (fun _ => (1 : ℝ≥0∞)) x))
      (Set.Ioi (0 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := ht
    by_cases ht1 : t < 1
    · have hsub : {y : E1 | t < |Set.indicator S (fun _ => (1 : ℝ)) y|} = S := by
        ext y
        by_cases hy : y ∈ S
        · simp [hy, ht1]
        · simp [hy, ht0.not_gt]
      simp [Set.mem_Ioo, ht0, ht1, hsub]
    · have hle1 : 1 ≤ t := not_lt.mp ht1
      have hsub : {y : E1 | t < |Set.indicator S (fun _ => (1 : ℝ)) y|} = ∅ := by
        ext y
        by_cases hy : y ∈ S <;> simp [hy] <;> linarith
      simp [Set.mem_Ioo, ht1, hsub, setStar_empty]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
  have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 1 :=
    Set.inter_eq_left.mpr fun _ h => h.1
  rw [hinter, setLIntegral_const, Real.volume_Ioo]
  norm_num

lemma setStar_A_subset : setStar μ A ⊆ Metric.ball (0 : E1) 400 := by
  unfold setStar
  have hle : μ A ≤ μ (Metric.ball (0 : E1) 400) :=
    μ_A_le.trans ((ENNReal.ofReal_le_ofReal (by norm_num)).trans μ_ball400_ge)
  exact Metric.ball_subset_ball (csInf_le ⟨0, fun _ h => h.1⟩ ⟨by norm_num, hle⟩)

lemma μ_setStar_A_le : μ (setStar μ A) ≤ μ A := by
  unfold setStar
  set R : ℝ := sInf {r : ℝ | 0 ≤ r ∧ μ A ≤ μ (Metric.ball 0 r)}
  have hnonempty : {r : ℝ | 0 ≤ r ∧ μ A ≤ μ (Metric.ball 0 r)}.Nonempty :=
    ⟨400, by norm_num, μ_A_le.trans ((ENNReal.ofReal_le_ofReal (by norm_num)).trans μ_ball400_ge)⟩
  have hR_nonneg : 0 ≤ R := Real.sInf_nonneg fun _ h => h.1
  rcases eq_or_lt_of_le hR_nonneg with hR0 | hRpos
  · rw [← hR0, Metric.ball_zero]
    simp
  · let rSeq : ℕ → ℝ := fun k => R * (1 - 1 / ((k : ℝ) + 2))
    have hr_lt : ∀ k : ℕ, rSeq k < R := fun k => by
      dsimp [rSeq]
      have hsub : 1 - 1 / ((k : ℝ) + 2) < 1 := by
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        linarith
      nlinarith
    have hr_nonneg : ∀ k : ℕ, 0 ≤ rSeq k := fun k => by
      dsimp [rSeq]
      have hle : 1 / ((k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      nlinarith
    have hμ_lt : ∀ k : ℕ, μ (Metric.ball 0 (rSeq k)) ≤ μ A := fun k => by
      by_contra hnot
      have hge : μ A ≤ μ (Metric.ball 0 (rSeq k)) := (not_le.mp hnot).le
      have hR_le : R ≤ rSeq k := csInf_le ⟨0, fun _ h => h.1⟩ ⟨hr_nonneg k, hge⟩
      exact (hr_lt k).not_ge hR_le
    have hmono : Monotone fun k : ℕ => Metric.ball (0 : E1) (rSeq k) := by
      intro k₁ k₂ hk
      refine Metric.ball_subset_ball ?_
      dsimp [rSeq]
      have h1 : ((k₁ : ℝ) + 2) ≤ (k₂ : ℝ) + 2 := by gcongr
      have h2 : 1 / ((k₂ : ℝ) + 2) ≤ 1 / ((k₁ : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) h1
      nlinarith
    have hunion : Metric.ball (0 : E1) R = ⋃ k : ℕ, Metric.ball (0 : E1) (rSeq k) := by
      ext y
      simp only [Set.mem_iUnion, Metric.mem_ball]
      constructor
      · intro hy
        have hpos : 0 < (R - dist y 0) / R := div_pos (sub_pos.mpr hy) hRpos
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        refine ⟨k, ?_⟩
        dsimp [rSeq]
        have hk2 : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        have hlt : 1 / ((k : ℝ) + 2) < (R - dist y 0) / R := hk2.trans hk
        have hmul : R * (1 / ((k : ℝ) + 2)) < R - dist y 0 :=
          (lt_div_iff₀' hRpos).mp hlt
        linarith
      · rintro ⟨k, hy⟩
        exact hy.trans (hr_lt k)
    rw [hunion, hmono.measure_iUnion]
    exact iSup_le hμ_lt

lemma setStar_K_subset : setStar μ K ⊆ K := by
  unfold setStar K
  exact Metric.ball_subset_ball (csInf_le ⟨0, fun _ h => h.1⟩ ⟨zero_le_one, le_rfl⟩)

lemma lhs_ge :
    ENNReal.ofReal 6400 ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x * f y * kFun (x - y)) ∂μ ∂μ := by
  have hinner : ∀ x ∈ A, μ A ≤ ∫⁻ y, ENNReal.ofReal (f x * f y * kFun (x - y)) ∂μ := by
    intro x hx
    calc μ A
        = 1 * μ A := (one_mul _).symm
      _ = ∫⁻ _y in A, (1 : ℝ≥0∞) ∂μ := (setLIntegral_const A 1).symm
      _ ≤ ∫⁻ y in A, ENNReal.ofReal (f x * f y * kFun (x - y)) ∂μ := by
          refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
          have hxy_dist : dist (x - y) 0 < 1 := by
            have htri : dist x y ≤ dist x cPt + dist cPt y := dist_triangle x cPt y
            have hx' : dist x cPt < 1 / 20 := hx
            have hy' : dist cPt y < 1 / 20 := by simpa [A, dist_comm] using hy
            have h1 : dist (x - y) 0 = dist x y := by simp [dist_eq_norm]
            linarith
          have hxyK : x - y ∈ K := hxy_dist
          simp [f, kFun, hx, hy, hxyK]
      _ ≤ ∫⁻ y, ENNReal.ofReal (f x * f y * kFun (x - y)) ∂μ :=
          setLIntegral_le_lintegral _ _
  calc ENNReal.ofReal 6400
      = ENNReal.ofReal 80 * ENNReal.ofReal 80 := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          norm_num
    _ ≤ μ A * μ A := mul_le_mul' μ_A_ge μ_A_ge
    _ = ∫⁻ _x in A, μ A ∂μ := (setLIntegral_const A (μ A)).symm
    _ ≤ ∫⁻ x in A, ∫⁻ y, ENNReal.ofReal (f x * f y * kFun (x - y)) ∂μ ∂μ :=
        setLIntegral_mono' measurableSet_ball hinner
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x * f y * kFun (x - y)) ∂μ ∂μ :=
        setLIntegral_le_lintegral _ _

lemma rhs_le :
    ∫⁻ x, ∫⁻ y, symmDec μ f x * symmDec μ f y * symmDec μ kFun (x - y) ∂μ ∂μ ≤
      ENNReal.ofReal (8004 / 10) := by
  have hf_eq : ∀ x, symmDec μ f x = Set.indicator (setStar μ A) (fun _ => (1 : ℝ≥0∞)) x :=
    fun x => symmDec_indicator A x
  have hk_eq : ∀ z, symmDec μ kFun z = Set.indicator (setStar μ K) (fun _ => (1 : ℝ≥0∞)) z :=
    fun z => symmDec_indicator K z
  have hinner : ∀ x : E1,
      ∫⁻ y, symmDec μ f x * symmDec μ f y * symmDec μ kFun (x - y) ∂μ ≤
        Set.indicator (setStar μ A) (fun _ => ENNReal.ofReal 4) x := by
    intro x
    by_cases hx : x ∈ setStar μ A
    · have hpt : ∀ y : E1,
          symmDec μ f x * symmDec μ f y * symmDec μ kFun (x - y) ≤
            Set.indicator (Metric.ball (0 : E1) 400 ∩ Metric.ball x 1) (fun _ => (1 : ℝ≥0∞)) y := by
        intro y
        rw [hf_eq x, hf_eq y, hk_eq (x - y)]
        by_cases hy : y ∈ setStar μ A
        · by_cases hxy : x - y ∈ setStar μ K
          · have hy400 : y ∈ Metric.ball (0 : E1) 400 := setStar_A_subset hy
            have hyx : y ∈ Metric.ball x 1 := by
              have hK : x - y ∈ K := setStar_K_subset hxy
              have hd : dist (x - y) 0 < 1 := hK
              have hd' : dist y x = dist (x - y) 0 := by simp [dist_eq_norm, norm_sub_rev]
              exact hd'.trans_lt hd
            simp [hx, hy, hxy, hy400, hyx]
          · simp [hxy]
        · simp [hy]
      have hball_le : μ (Metric.ball (0 : E1) 400 ∩ Metric.ball x 1) ≤ ENNReal.ofReal 4 := by
        have hm : MeasurableSet (Metric.ball (0 : E1) 400 ∩ Metric.ball x 1) :=
          measurableSet_ball.inter measurableSet_ball
        have hμ := μ_le_mul_vol hm fun y hy => w_le_2_on_ball400 hy.1
        have hv : volume (Metric.ball (0 : E1) 400 ∩ Metric.ball x 1) ≤ ENNReal.ofReal 2 :=
          (measure_mono Set.inter_subset_right).trans
            (by rw [volume_ball_E1 x zero_le_one]; norm_num)
        calc μ (Metric.ball (0 : E1) 400 ∩ Metric.ball x 1)
            ≤ ENNReal.ofReal 2 * volume (Metric.ball (0 : E1) 400 ∩ Metric.ball x 1) := hμ
          _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal 2 := by gcongr
          _ = ENNReal.ofReal 4 := by
              rw [← ENNReal.ofReal_mul (by norm_num)]
              norm_num
      calc ∫⁻ y, symmDec μ f x * symmDec μ f y * symmDec μ kFun (x - y) ∂μ
          ≤ ∫⁻ y, Set.indicator (Metric.ball (0 : E1) 400 ∩ Metric.ball x 1)
              (fun _ => (1 : ℝ≥0∞)) y ∂μ := lintegral_mono hpt
        _ = μ (Metric.ball (0 : E1) 400 ∩ Metric.ball x 1) := by
            rw [lintegral_indicator (measurableSet_ball.inter measurableSet_ball),
                setLIntegral_const, one_mul]
        _ ≤ ENNReal.ofReal 4 := hball_le
        _ = Set.indicator (setStar μ A) (fun _ => ENNReal.ofReal 4) x := by simp [hx]
    · have hzero : ∀ y : E1, symmDec μ f x * symmDec μ f y * symmDec μ kFun (x - y) = 0 := by
        intro y
        rw [hf_eq x]
        simp [hx]
      simp_rw [hzero]
      simp
  have hm_setStar : MeasurableSet (setStar μ A) := measurableSet_ball
  calc ∫⁻ x, ∫⁻ y, symmDec μ f x * symmDec μ f y * symmDec μ kFun (x - y) ∂μ ∂μ
      ≤ ∫⁻ x, Set.indicator (setStar μ A) (fun _ => ENNReal.ofReal 4) x ∂μ :=
        lintegral_mono hinner
    _ = ENNReal.ofReal 4 * μ (setStar μ A) := by
        rw [lintegral_indicator hm_setStar, setLIntegral_const]
    _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal (2001 / 10) := by
        gcongr
        exact μ_setStar_A_le.trans μ_A_le
    _ = ENNReal.ofReal (8004 / 10) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        norm_num

end MO277491

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277491.main) := by
  intro h
  have hineq := h 1 zero_lt_one MO277491.w MO277491.w_continuous MO277491.w_pos
    MO277491.f MO277491.f MO277491.kFun
    (MO277491.indicator_ball_measurable MO277491.cPt (1 / 20))
    (MO277491.indicator_ball_measurable MO277491.cPt (1 / 20))
    (MO277491.indicator_ball_measurable 0 1)
    (MO277491.indicator_ball_nonneg MO277491.cPt (1 / 20))
    (MO277491.indicator_ball_nonneg MO277491.cPt (1 / 20))
    (MO277491.indicator_ball_nonneg 0 1)
    (MO277491.indicator_ball_tendsto_zero MO277491.cPt (1 / 20))
    (MO277491.indicator_ball_tendsto_zero MO277491.cPt (1 / 20))
    (MO277491.indicator_ball_tendsto_zero 0 1)
    (MO277491.indicator_superlevel_lt_top (MO277491.μ_A_le.trans_lt ENNReal.ofReal_lt_top))
    (MO277491.indicator_superlevel_lt_top (MO277491.μ_A_le.trans_lt ENNReal.ofReal_lt_top))
    (MO277491.indicator_superlevel_lt_top MO277491.μ_K_lt_top)
  have hle : ENNReal.ofReal 6400 ≤ ENNReal.ofReal (8004 / 10) :=
    MO277491.lhs_ge.trans (hineq.trans MO277491.rhs_le)
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
  norm_num at hle
