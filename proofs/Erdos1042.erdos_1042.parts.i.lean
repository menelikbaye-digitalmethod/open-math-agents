import FormalConjectures.ErdosProblems.«1042»

/-
The core of this file (namespace E1042P) is adapted from the formalization of Erdős Problem 1042
in https://github.com/plby/lean-proofs (src/latest/ErdosProblems/Erdos1042.lean), credited there
to its formal authors. Informal result: S. Ghosh and K. Ramachandran. The bridge to the
formal-conjectures statement (namespace OMA1042Bridge: ENNReal n-th diameters versus real Fekete
diameters, and counting connected components as a set of subsets versus as a quotient) is new.
-/


open scoped BigOperators ENNReal NNReal Topology
open Filter Metric Polynomial Set Topology
open MeasureTheory

noncomputable section

namespace E1042P

/-! ### Transfinite diameter -/

/-- The product of the mutual distances of an ordered `n`-tuple.  Every
unordered pair occurs exactly once. -/
def q0 {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖

/-- The value of an ordered Fekete `n`-tuple, with the normalization used in
the definition of transfinite diameter.  The exceptional values `n = 0,1`
are set to zero and therefore do not affect the limit. -/
def q10 {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  if 2 ≤ n then
    Real.rpow (q0 z) ((Nat.choose n 2 : ℝ)⁻¹)
  else 0

/-- The `n`-th Fekete diameter of `K`. -/
def q7 (K : Set ℂ) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ z : Fin n → ℂ, (∀ i, z i ∈ K) ∧ r = q10 z}

/-- `K` has transfinite diameter `d`, in exactly the sense of the displayed
limit in Erdős Problem 1042.  Boundedness records that this is a finite real
transfinite diameter; for an unbounded set the classical diameter is infinite. -/
def q8 (K : Set ℂ) (d : ℝ) : Prop :=
  Bornology.IsBounded K ∧ Tendsto (q7 K) atTop (𝓝 d)

lemma q11 {n : ℕ} (z : Fin n → ℂ) :
    0 ≤ q0 z := by
  unfold q0
  positivity

lemma q63 {K : Set ℂ} (hK : Bornology.IsBounded K) (n : ℕ) :
    BddAbove {r : ℝ | ∃ z : Fin n → ℂ, (∀ i, z i ∈ K) ∧ r = q10 z} := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hK
  let B : ℝ := max 1 (2 * C)
  let e : ℝ := (Nat.choose n 2 : ℝ)⁻¹
  refine ⟨Real.rpow (B ^ (n * n)) e, ?_⟩
  rintro r ⟨z, hzK, rfl⟩
  by_cases hn : 2 ≤ n
  · rw [q10, if_pos hn]
    apply Real.rpow_le_rpow (q11 z) ?_ (by positivity)
    calc
      q0 z ≤ ∏ _i : Fin n, B ^ n := by
        apply Finset.prod_le_prod
        · exact fun _ _ ↦ by positivity
        · intro i _
          calc
            ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ≤
                ∏ _j ∈ Finset.Ioi i, B := by
              apply Finset.prod_le_prod
              · exact fun _ _ ↦ norm_nonneg _
              · intro j _
                have hij : ‖z i - z j‖ ≤ ‖z i‖ + ‖z j‖ := norm_sub_le _ _
                have hiC := hC _ (hzK i)
                have hjC := hC _ (hzK j)
                have hBC : 2 * C ≤ B := le_max_right _ _
                linarith
            _ = B ^ (Finset.Ioi i).card := by simp
            _ ≤ B ^ n := by
              apply pow_le_pow_right₀ (le_max_left _ _)
              simpa using Finset.card_le_univ (Finset.Ioi i)
      _ = B ^ (n * n) := by simp [pow_mul]
  · rw [q10, if_neg hn]
    exact Real.rpow_nonneg (by positivity) _

lemma q22 {K : Set ℂ} (hK : Bornology.IsBounded K)
    {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, z i ∈ K) :
    q10 z ≤ q7 K n := by
  apply le_csSup (q63 hK n)
  exact ⟨z, hz, rfl⟩

lemma q92 {K : Set ℂ} {d : ℝ}
    (hdiam : q8 K d) (hd₀ : 0 < d) (hd₁ : d < 1) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ q : ℝ, 0 < q ∧ q < 1 ∧ q7 K m < q := by
  let q : ℝ := (d + 1) / 2
  have hdq : d < q := by dsimp [q]; linarith
  have hq₀ : 0 < q := by dsimp [q]; linarith
  have hq₁ : q < 1 := by dsimp [q]; linarith
  have hevent : ∀ᶠ m in atTop, q7 K m < q :=
    (tendsto_order.1 hdiam.2).2 q hdq
  have hlarge : ∀ᶠ m : ℕ in atTop, 2 ≤ m := eventually_ge_atTop 2
  obtain ⟨m, hm, hmq⟩ := (hlarge.and hevent).exists
  exact ⟨m, hm, q, hq₀, hq₁, hmq⟩

lemma q45
    {K : Set ℂ} (hK : Bornology.IsBounded K) {m : ℕ} (hm : 2 ≤ m)
    {q : ℝ} (hq₀ : 0 < q) (hfd : q7 K m < q)
    (z : Fin m → ℂ) (hz : ∀ i, z i ∈ K) :
    q0 z < q ^ Nat.choose m 2 := by
  have hvalue : q10 z < q :=
    (q22 hK z hz).trans_lt hfd
  rw [q10, if_pos hm] at hvalue
  have hchoose : 0 < (Nat.choose m 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hm
  have h := (Real.rpow_inv_lt_iff_of_pos
    (q11 z) hq₀.le hchoose).mp hvalue
  simpa [Real.rpow_natCast] using h

/-- Mutual-distance product with every distance truncated from below by
`ε`.  At `ε = 0` this is the ordinary Fekete product. -/
def q3 {K : Set ℂ} {m : ℕ} (ε : ℝ)
    (z : Fin m → K) : ℝ :=
  ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, max ‖(z i : ℂ) - z j‖ ε

lemma q84 {K : Set ℂ} {m : ℕ}
    (z : Fin m → K) :
    q3 0 z =
      q0 (fun i ↦ (z i : ℂ)) := by
  simp [q3, q0]

lemma q23 {K : Set ℂ} {m : ℕ} :
    Continuous (fun p : ℝ × (Fin m → K) ↦
      q3 p.1 p.2) := by
  unfold q3
  fun_prop

lemma q72
    {K : Set ℂ} (hK : IsCompact K) {m : ℕ}
    (hzero : ∀ z : Fin m → K, q3 0 z < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : Fin m → K,
      q3 ε z < 1 := by
  let hKcompact : CompactSpace K := isCompact_iff_compactSpace.mp hK
  cases isEmpty_or_nonempty (Fin m → K) with
  | inl hempty =>
      let hempty' := hempty
      exact ⟨1, zero_lt_one, fun z ↦ isEmptyElim z⟩
  | inr hnonempty =>
    let hnonempty' := hnonempty
    let M : ℝ → ℝ := fun ε ↦
      sSup ((fun z : Fin m → K ↦ q3 ε z) '' Set.univ)
    have hMcont : Continuous M := by
      apply isCompact_univ.continuous_sSup
      exact q23
    have hMzero : M 0 < 1 := by
      apply (isCompact_univ.sSup_lt_iff_of_continuous Set.univ_nonempty
        (q23.comp
          (continuous_const.prodMk continuous_id)).continuousOn 1).2
      exact fun z _ ↦ hzero z
    have hopen : IsOpen {ε : ℝ | M ε < 1} :=
      isOpen_lt hMcont continuous_const
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.isOpen_iff.mp hopen 0 hMzero
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    intro z
    have hhalf : M (δ / 2) < 1 := hball (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos hδ]
      have htwo : |(2 : ℝ)| = 2 := by norm_num
      rw [htwo]
      exact half_lt_self hδ)
    exact (le_csSup (isCompact_univ.bddAbove_image
      (q23.comp
        (continuous_const.prodMk continuous_id)).continuousOn)
        (Set.mem_image_of_mem _ (Set.mem_univ z))).trans_lt hhalf

lemma q93
    {K : Set ℂ} (hK : IsCompact K) {m : ℕ} (hm : 2 ≤ m)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hfd : q7 K m < q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : Fin m → K,
      q3 ε z < 1 := by
  apply q72 hK
  intro z
  rw [q84]
  exact (q45 hK.isBounded hm hq₀ hfd
    (fun i ↦ (z i : ℂ)) (fun i ↦ (z i).2)).trans
      (pow_lt_one₀ hq₀.le hq₁ (Nat.choose_pos hm).ne')

/-! ### Regularized logarithmic energy -/

/-- The logarithmic kernel with its diagonal singularity truncated at `ε`. -/
def q2 (ε : ℝ) (z w : ℂ) : ℝ :=
  Real.log (max ‖z - w‖ ε)

lemma q6 {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun p : ℂ × ℂ ↦ q2 ε p.1 p.2) := by
  apply Continuous.log
  · fun_prop
  · intro p
    exact ne_of_gt (hε.trans_le (le_max_right _ _))

lemma q86 {K : Set ℂ} {m : ℕ}
    {ε : ℝ} (hε : 0 < ε) (z : Fin m → K) :
    Real.log (q3 ε z) =
      ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
        q2 ε (z i : ℂ) (z j : ℂ) := by
  unfold q3
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Real.log_prod]
    · rfl
    · intro j _
      exact ne_of_gt (hε.trans_le (le_max_right _ _))
  · intro i _
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
      ne_of_gt (hε.trans_le (le_max_right _ _))

/-- The regularized logarithmic energy of a probability measure. -/
def q30 {K : Set ℂ} (ε : ℝ)
    (μ : MeasureTheory.ProbabilityMeasure K) : ℝ :=
  ∫ p : K × K, q2 ε (p.1 : ℂ) (p.2 : ℂ)
    ∂((μ : Measure K).prod (μ : Measure K))

lemma q37 {K : Set ℂ} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) (μ : MeasureTheory.ProbabilityMeasure K) :
    MeasureTheory.Integrable
      (fun p : K × K ↦ q2 ε (p.1 : ℂ) (p.2 : ℂ))
      ((μ : Measure K).prod (μ : Measure K)) := by
  let hKcompact : CompactSpace K := isCompact_iff_compactSpace.mp hK
  apply Continuous.integrable_of_hasCompactSupport
  · exact q6 hε |>.comp
      (continuous_subtype_val.comp continuous_fst |>.prodMk
        (continuous_subtype_val.comp continuous_snd))
  · exact HasCompactSupport.of_compactSpace _

lemma q58
    {K : Set ℂ} (hK : IsCompact K) {m : ℕ} (_hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε)
    (hprod : ∀ z : Fin m → K, q3 ε z < 1)
    (μ : MeasureTheory.ProbabilityMeasure K) :
    q30 ε μ < 0 := by
  let hKcompact : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let π : Measure (Fin m → K) := Measure.pi fun _ ↦ (μ : Measure K)
  let e : (Fin m → K) → ℝ := fun z ↦
    ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
      q2 ε (z i : ℂ) (z j : ℂ)
  have hecont : Continuous e := by
    dsimp [e]
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (q6 hε).comp
      ((continuous_subtype_val.comp (continuous_apply i)).prodMk
        (continuous_subtype_val.comp (continuous_apply j)))
  have heint : MeasureTheory.Integrable e π := by
    apply Continuous.integrable_of_hasCompactSupport hecont
    exact HasCompactSupport.of_compactSpace _
  have heneg : ∀ z, e z < 0 := by
    intro z
    change (∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
      q2 ε (z i : ℂ) (z j : ℂ)) < 0
    rw [← q86 hε z]
    exact Real.log_neg (by
      unfold q3
      positivity) (hprod z)
  have hintneg : (∫ z, e z ∂π) < 0 := by
    have hsupp : Function.support (fun z ↦ -e z) = Set.univ := by
      ext z
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact neg_ne_zero.mpr (ne_of_lt (heneg z))
    have hpos : 0 < ∫ z, -e z ∂π :=
      (MeasureTheory.integral_pos_iff_support_of_nonneg
        (fun z ↦ neg_nonneg.mpr (heneg z).le) heint.neg).2 (by
          rw [hsupp]
          simp [π])
    have hpos' : 0 < -(∫ z, e z ∂π) := by
      simpa only [MeasureTheory.integral_neg] using hpos
    exact neg_pos.mp hpos'
  by_contra henergy
  have henergy_nonneg : 0 ≤ q30 ε μ := le_of_not_gt henergy
  have hpair (i j : Fin m) (hij : i ≠ j) :
      (∫ z, q2 ε (z i : ℂ) (z j : ℂ) ∂π) =
        q30 ε μ := by
    have hind : ProbabilityTheory.IndepFun (fun z : Fin m → K ↦ z i)
        (fun z : Fin m → K ↦ z j) π :=
      (ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id)
        (fun _ ↦ aemeasurable_id)).indepFun hij
    have hmap : Measure.map (fun z : Fin m → K ↦ (z i, z j)) π =
        (μ : Measure K).prod (μ : Measure K) := by
      rw [hind.map_prod_eq_prod_map_map
          (measurable_pi_apply i).aemeasurable
          (measurable_pi_apply j).aemeasurable,
        (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ (μ : Measure K)) i).map_eq,
        (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ (μ : Measure K)) j).map_eq]
    have hmeas : AEStronglyMeasurable
        (fun p : K × K ↦ q2 ε (p.1 : ℂ) (p.2 : ℂ))
        (Measure.map (fun z : Fin m → K ↦ (z i, z j)) π) := by
      rw [hmap]
      exact (q37 hK hε μ).aestronglyMeasurable
    rw [q30, ← hmap,
      MeasureTheory.integral_map
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable hmeas]
  have hterm (i j : Fin m) : Integrable
      (fun z : Fin m → K ↦ q2 ε (z i : ℂ) (z j : ℂ)) π := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (q6 hε).comp
        ((continuous_subtype_val.comp (continuous_apply i)).prodMk
          (continuous_subtype_val.comp (continuous_apply j)))
    · exact HasCompactSupport.of_compactSpace _
  have hint_nonneg : 0 ≤ ∫ z, e z ∂π := by
    change 0 ≤ ∫ z, (∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
      q2 ε (z i : ℂ) (z j : ℂ)) ∂π
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum (Finset.Ioi i) fun j _ ↦ hterm i j]
    apply Finset.sum_nonneg
    intro i _
    rw [MeasureTheory.integral_finsetSum (Finset.Ioi i) fun j _ ↦ hterm i j]
    apply Finset.sum_nonneg
    intro j hj
    rw [hpair i j (Finset.mem_Ioi.mp hj).ne]
    exact henergy_nonneg
  exact (not_lt_of_ge hint_nonneg) hintneg

/-- The regularized potential generated by `μ` at a point of its support set. -/
def q14 {K : Set ℂ} (ε : ℝ)
    (μ : ProbabilityMeasure K) (x : K) : ℝ :=
  ∫ y : K, q2 ε (x : ℂ) (y : ℂ) ∂(μ : Measure K)

lemma q55
    {K : Set ℂ} (hK : IsCompact K) {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε)
    (hprod : ∀ z : Fin m → K, q3 ε z < 1)
    (μ : ProbabilityMeasure K) :
    ∃ x : K, x ∈ (μ : Measure K).support ∧
      q14 ε μ x < 0 := by
  let hKcompact : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let kernel : K × K → ℝ := fun p ↦
    q2 ε (p.1 : ℂ) (p.2 : ℂ)
  have hkernel : Integrable kernel ((μ : Measure K).prod (μ : Measure K)) := by
    simpa only [kernel] using q37 hK hε μ
  have henergy : q30 ε μ < 0 :=
    q58 hK hm hε hprod μ
  have hiter : (∫ x : K, q14 ε μ x ∂(μ : Measure K)) < 0 := by
    change (∫ x : K, ∫ y : K, kernel (x, y) ∂(μ : Measure K)
      ∂(μ : Measure K)) < 0
    rw [← MeasureTheory.integral_prod kernel hkernel]
    exact henergy
  by_contra h
  push Not at h
  have hsupport : ∀ᵐ x : K ∂(μ : Measure K),
      x ∈ (μ : Measure K).support := Measure.support_mem_ae
  have hae : ∀ᵐ x : K ∂(μ : Measure K),
      0 ≤ q14 ε μ x :=
    hsupport.mono fun x hx ↦ h x hx
  exact (not_lt_of_ge (MeasureTheory.integral_nonneg_of_ae hae)) hiter

/-- Uniform continuity of the truncated kernel in its first variable, uniformly
over the compact set supporting the second variable. -/
lemma q79
    {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) (x : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ ball x r, ∀ y : K,
      q2 ε w (y : ℂ) < q2 ε x (y : ℂ) + a := by
  let hKcompact : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let D : ℂ → ℝ := fun w ↦
    sSup ((fun y : K ↦ q2 ε w (y : ℂ) -
      q2 ε x (y : ℂ)) '' Set.univ)
  have hDcont : Continuous D := by
    apply isCompact_univ.continuous_sSup
    exact ((q6 hε).comp
      (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).sub
      ((q6 hε).comp
        (continuous_const.prodMk
          (continuous_subtype_val.comp continuous_snd)))
  have hDx : D x = 0 := by
    simp [D, hKne.to_subtype]
  have hopen : IsOpen {w : ℂ | D w < a} :=
    isOpen_lt hDcont continuous_const
  have hxopen : x ∈ {w : ℂ | D w < a} := by simpa [hDx] using ha
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hxopen
  refine ⟨r, hr, fun w hw y ↦ ?_⟩
  have hDwa : D w < a := hball hw
  have hyD : q2 ε w (y : ℂ) - q2 ε x (y : ℂ) ≤ D w := by
    change q2 ε w (y : ℂ) - q2 ε x (y : ℂ) ≤
      sSup ((fun t : K ↦ q2 ε w (t : ℂ) -
        q2 ε x (t : ℂ)) '' Set.univ)
    apply le_csSup (isCompact_univ.bddAbove_image
      (((q6 hε).comp
        ((continuous_const : Continuous (fun _ : K ↦ w)).prodMk
          continuous_subtype_val)).sub
        ((q6 hε).comp
          ((continuous_const : Continuous (fun _ : K ↦ x)).prodMk
            continuous_subtype_val))).continuousOn)
    exact Set.mem_image_of_mem _ (Set.mem_univ y)
  linarith

/-! ### Empirical measures of root families -/

/-- The uniform empirical probability measure of a nonempty indexed family. -/
noncomputable def q15 {K : Set ℂ} {n : ℕ} (hn : 0 < n)
    (z : Fin n → K) : ProbabilityMeasure K := by
  let hnnonempty : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let ν : ProbabilityMeasure (Fin n) :=
    ⟨ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)), inferInstance⟩
  exact ν.map (measurable_of_finite z).aemeasurable

lemma q88 {K : Set ℂ} {n : ℕ} (hn : 0 < n)
    (z : Fin n → K) {f : K → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂(q15 hn z : Measure K)) =
      (∑ i, f (z i)) / n := by
  let hnnonempty : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  change (∫ x, f x ∂Measure.map z
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)))) = _
  rw [MeasureTheory.integral_map (measurable_of_finite z).aemeasurable (by
      exact hf.aestronglyMeasurable)]
  have hint : Integrable (fun i ↦ f (z i))
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_of_discreteTopology
    · exact HasCompactSupport.of_compactSpace _
  rw [MeasureTheory.integral_fintype hint]
  simp only [MeasureTheory.measureReal_def, ProbabilityTheory.uniformOn_univ,
    MeasurableSpace.measurableSet_top, Measure.count_singleton', Fintype.card_fin,
    one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [← Finset.mul_sum]
  simp [div_eq_mul_inv, mul_comm]

lemma q97 {K : Set ℂ} {n : ℕ} (hn : 0 < n)
    (z : Fin n → K) {A : Set K} (hA : MeasurableSet A) :
    (q15 hn z : Measure K) A =
      ((z ⁻¹' A).ncard : ℝ≥0∞) / n := by
  let hnnonempty : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  change Measure.map z (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))) A = _
  rw [Measure.map_apply (measurable_of_finite z) hA,
    ProbabilityTheory.uniformOn_univ,
    Measure.count_apply_finite (z ⁻¹' A) (Set.toFinite _)]
  rw [Set.ncard_eq_toFinset_card (z ⁻¹' A)]
  simp

/-- The product of root distances truncated from below by `ε`. -/
def q26 {K : Set ℂ} {n : ℕ} (ε : ℝ)
    (z : Fin n → K) (w : ℂ) : ℝ :=
  ∏ i, max ‖w - (z i : ℂ)‖ ε

lemma q98 {K : Set ℂ} {n : ℕ} {ε : ℝ}
    (hε : 0 < ε) (z : Fin n → K) (w : ℂ) :
    Real.log (q26 ε z w) =
      ∑ i, q2 ε w (z i : ℂ) := by
  unfold q26
  rw [Real.log_prod (fun i _ ↦
    ne_of_gt (hε.trans_le (le_max_right ‖w - (z i : ℂ)‖ ε)))]
  rfl

/-! ### Root polynomials and lemniscates -/

/-- The monic polynomial with the indicated ordered list of roots. -/
def q1 {n : ℕ} (z : Fin n → ℂ) : Polynomial ℂ :=
  ∏ i, (X - C (z i))

/-- The open unit lemniscate of a complex polynomial. -/
def q4 (p : Polynomial ℂ) : Set ℂ :=
  {w | ‖p.eval w‖ < 1}

/-- The number of connected components of the open unit lemniscate. -/
def q17 (p : Polynomial ℂ) : ℕ :=
  Nat.card (ConnectedComponents (q4 p))

lemma q64 (p : Polynomial ℂ) : IsOpen (q4 p) := by
  exact isOpen_lt p.continuous.norm continuous_const

lemma q73 {n : ℕ} (z : Fin n → ℂ) : (q1 z).Monic := by
  simpa [q1] using monic_prod_X_sub_C z Finset.univ

lemma q104 {n : ℕ} (z : Fin n → ℂ) :
    (q1 z).natDegree = n := by
  simp [q1]

lemma q28 {n : ℕ} (z : Fin n → ℂ) (w : ℂ) :
    (q1 z).eval w = ∏ i, (w - z i) := by
  rw [q1, eval_prod]
  simp

lemma q41
    {K : Set ℂ} {n : ℕ} {ε r : ℝ} (hε : 0 < ε)
    (z : Fin n → K) (x : ℂ)
    (hsum : ∀ w ∈ ball x r,
      ∑ i, q2 ε w (z i : ℂ) < 0) :
    ball x r ⊆ q4 (q1 fun i ↦ (z i : ℂ)) := by
  intro w hw
  have hregpos : 0 < q26 ε z w := by
    unfold q26
    exact Finset.prod_pos fun i _ ↦ hε.trans_le (le_max_right _ _)
  have hreglt : q26 ε z w < 1 :=
    (Real.log_neg_iff hregpos).mp (by
      rw [q98 hε]
      exact hsum w hw)
  change ‖(q1 fun i ↦ (z i : ℂ)).eval w‖ < 1
  rw [q28, norm_prod]
  exact (Finset.prod_le_prod (fun i _ ↦ norm_nonneg _)
    (fun i _ ↦ le_max_left _ _)).trans_lt hreglt

lemma q25 {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    z i ∈ q4 (q1 z) := by
  simp [q4, q28, Finset.prod_eq_zero (Finset.mem_univ i)]

/-! The following small namespace contains the inverse-root construction from
the neighboring formalization of Erdős Problem 1048.  Keeping only the lemmas
used below makes this file self-contained without importing that development's
unrelated asymptotic-diameter half. -/

namespace Model

def f (n : ℕ) (r : ℝ) (z : ℂ) : ℂ := z ^ n - (r : ℂ) ^ n

def S (n : ℕ) (r : ℝ) : Set ℂ := {z | ‖f n r z‖ ≤ 1}

noncomputable def q65 (n : ℕ) (k : ℕ) (w : ℂ) : ℂ :=
  (Real.rpow (norm w) (1 / (n : ℝ)) : ℂ) *
    Complex.exp (Complex.I * ((Complex.arg w + 2 * Real.pi * k) / n : ℝ))

lemma q111 {n : ℕ} (hn : n > 0) (k : ℕ) (w : ℂ) :
    (q65 n k w) ^ n = w := by
  unfold q65
  norm_num [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀,
    hn.ne', mul_div_cancel₀, Complex.exp_nat_mul]
  convert Complex.norm_mul_exp_arg_mul_I w using 1
  field_simp
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel (by positivity),
    Real.rpow_one]
  rw [← Complex.exp_nat_mul]
  ring_nf
  norm_num [hn.ne']
  exact Or.inl
    (Complex.exp_eq_exp_iff_exists_int.mpr
      ⟨k, by simp [hn.ne', mul_assoc, mul_comm, mul_left_comm]⟩)

def component (n : ℕ) (r : ℝ) (k : ℕ) : Set ℂ :=
  q65 n k '' closedBall (r ^ n : ℂ) 1

/-- On the open disk tangent to the origin, the same polar inverse q65 is
continuous.  This is the endpoint version needed for `r = 1`. -/
lemma q38 {n : ℕ} (hn : n > 0) (k : ℕ) :
    ContinuousOn (q65 n k) (ball (1 : ℂ) 1) := by
  have h_arg_cont :
      ContinuousOn (fun z : ℂ ↦ Complex.arg z) (ball (1 : ℂ) 1) :=
    Complex.continuousOn_arg.mono Complex.ball_one_subset_slitPlane
  refine ContinuousOn.mul ?_ ?_
  · exact Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.rpow continuous_norm.continuousOn continuousOn_const <| by
        intro x hx
        exact Or.inr <| by positivity)
  · exact Complex.continuous_exp.comp_continuousOn
      (ContinuousOn.mul continuousOn_const <|
        Complex.continuous_ofReal.comp_continuousOn <|
          ContinuousOn.div_const (h_arg_cont.add continuousOn_const) _)

/-- Every nonzero `n`-th root is one of the explicitly indexed polar
branches. -/
lemma q99 {n : ℕ} (hn : n > 0) {z w : ℂ}
    (h_root : z ^ n = w) (hw_ne_zero : w ≠ 0) :
    ∃ k ∈ Finset.range n, z = q65 n k w := by
  obtain ⟨k, hk⟩ :
      ∃ k : ℤ,
        z = (Real.rpow (norm w) (1 / (n : ℝ)) : ℂ) *
          Complex.exp
            (Complex.I * ((Complex.arg w + 2 * Real.pi * k) / n : ℝ)) := by
    obtain ⟨θ, hθ⟩ :
        ∃ θ : ℝ,
          z = (Real.rpow (norm w) (1 / n) : ℂ) *
            Complex.exp (Complex.I * θ) := by
      have h_polar : z = ‖z‖ * Complex.exp (Complex.I * Complex.arg z) := by
        nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I z]
        ring_nf
      norm_num [← h_root, Complex.norm_exp] at *
      exact ⟨Complex.arg z, by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
          mul_inv_cancel₀ (by positivity), Real.rpow_one]
        exact h_polar⟩
    have h_eq : ∃ k : ℤ, n * θ = Complex.arg w + 2 * Real.pi * k := by
      have h_eq :
          Complex.exp (Complex.I * (n * θ)) =
            Complex.exp (Complex.I * Complex.arg w) := by
        have h_exp :
            z ^ n = (Real.rpow (norm w) (1 / n : ℝ)) ^ n *
              Complex.exp (Complex.I * (n * θ)) := by
          rw [hθ, mul_pow, ← Complex.exp_nat_mul]
          ring_nf
        have h_rpow : (Real.rpow (norm w) (1 / n : ℝ)) ^ n = norm w := by
          norm_num [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), hn.ne']
        have h_polar : w = norm w * Complex.exp (Complex.I * Complex.arg w) := by
          nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I w]
          ring_nf
        norm_num [Complex.ext_iff] at *
        norm_cast at *
        aesop
      rw [Complex.exp_eq_exp_iff_exists_int] at h_eq
      obtain ⟨k, hk⟩ := h_eq
      exact ⟨k, by
        norm_num [Complex.ext_iff] at hk
        linarith⟩
    exact h_eq.imp fun k hk ↦ by
      rw [hθ, ← hk]
      push_cast
      ring_nf
      norm_num [hn.ne']
  obtain ⟨q, s, hs⟩ : ∃ q : ℤ, ∃ s : ℕ, s < n ∧ k = q * n + s := by
    exact ⟨k / n, Int.toNat (k % n), by
      linarith [Int.emod_lt_of_pos k (by positivity : 0 < (n : ℤ)),
        Int.emod_nonneg k (by positivity : (n : ℤ) ≠ 0),
        Int.toNat_of_nonneg
          (Int.emod_nonneg k (by positivity : (n : ℤ) ≠ 0))],
      by
        linarith [Int.emod_add_mul_ediv k n,
          Int.toNat_of_nonneg
            (Int.emod_nonneg k (by positivity : (n : ℤ) ≠ 0))]⟩
  refine ⟨s, Finset.mem_range.mpr hs.1, hk.trans ?_⟩
  norm_num [hs.2, q65]
  ring_nf
  norm_num [hn.ne']
  ring_nf
  exact Or.inl (Complex.exp_eq_exp_iff_exists_int.mpr ⟨q, by ring⟩)

/-- Distinct q65 indices below `n` give distinct roots of the same nonzero
point. -/
lemma q70 {n : ℕ} (hn : n > 0) {w : ℂ} (hw : w ≠ 0)
    {k l : ℕ} (hk : k < n) (hl : l < n)
    (h : q65 n k w = q65 n l w) : k = l := by
  have h_exp_eq :
      Complex.exp (Complex.I * ((Complex.arg w + 2 * Real.pi * k) / n)) =
        Complex.exp (Complex.I * ((Complex.arg w + 2 * Real.pi * l) / n)) := by
    unfold q65 at h
    simp +zetaDelta only [one_div, Real.rpow_eq_pow, Complex.ofReal_div,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast, mul_eq_mul_left_iff, Complex.ofReal_eq_zero] at h ⊢
    refine h.resolve_right ?_
    exact ne_of_gt (Real.rpow_pos_of_pos (norm_pos_iff.mpr hw) ((n : ℝ)⁻¹))
  rw [Complex.exp_eq_exp_iff_exists_int] at h_exp_eq
  obtain ⟨m, hm⟩ := h_exp_eq
  rw [Complex.ext_iff] at hm
  simp_all +decide only [gt_iff_lt, ne_eq, Complex.mul_re, Complex.I_re,
    Complex.div_natCast_re, Complex.add_re, Complex.ofReal_re,
    Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.natCast_re, Complex.mul_im, zero_mul, add_zero,
    Complex.natCast_im, Complex.I_im, Complex.div_natCast_im, Complex.add_im,
    zero_div, sub_self, Complex.intCast_re, mul_one, Complex.intCast_im,
    one_mul, zero_add, true_and]
  have hkl : k = l + m * n := by
    exact_mod_cast
      (by
        nlinarith [Real.pi_pos,
          mul_div_cancel₀ (w.arg + 2 * Real.pi * k)
            (by positivity : (n : ℝ) ≠ 0),
          mul_div_cancel₀ (w.arg + 2 * Real.pi * l)
            (by positivity : (n : ℝ) ≠ 0)] :
      (k : ℝ) = l + m * n)
  nlinarith [show m = 0 by nlinarith]

end Model

/-! ### The open model lemniscate -/

/-- The open lemniscate `|z^n-r^n|<1`.  The closed counterpart is
`Model.S`; its inverse-q65 construction is reused below. -/
def q24 (n : ℕ) (r : ℝ) : Set ℂ :=
  {z | ‖Model.f n r z‖ < 1}

/-- The ordered roots used by the model lemniscate. -/
def q9 (n : ℕ) (r : ℝ) (k : Fin n) : ℂ :=
  Model.q65 n k (r ^ n)

lemma q118 {n : ℕ} (hn : 0 < n) (r : ℝ) (k : Fin n) :
    q9 n r k ^ n = (r : ℂ) ^ n := by
  simpa [q9] using Model.q111 hn (k : ℕ) (r ^ n : ℂ)

/-- Polynomial form of the model. -/
def q20 (n : ℕ) (r : ℝ) : Polynomial ℂ :=
  X ^ n - C ((r : ℂ) ^ n)

lemma q39 {n : ℕ} (hn : 0 < n) (r : ℝ) :
    (q20 n r).Monic := by
  exact monic_X_pow_sub_C _ hn.ne'

lemma q100 {n : ℕ} (r : ℝ) :
    (q20 n r).natDegree = n := by
  exact natDegree_X_pow_sub_C

/-! ### The tangent-disk endpoint `r = 1` -/

/-- The `k`-th inverse-root sheet over the open tangent disk `B(1,1)`. -/
def q21 (n k : ℕ) : Set ℂ :=
  Model.q65 n k '' ball (1 : ℂ) 1

lemma q19 {n : ℕ} {z : ℂ}
    (hz : z ∈ q24 n 1) : z ^ n ∈ ball (1 : ℂ) 1 := by
  rw [Metric.mem_ball, Complex.dist_eq]
  simpa [q24, Model.f] using hz

lemma q50 {n : ℕ} (hn : 0 < n) (k : ℕ) :
    q21 n k ⊆ q24 n 1 := by
  rintro z ⟨w, hw, rfl⟩
  change ‖Model.q65 n k w ^ n - ((1 : ℝ) : ℂ) ^ n‖ < 1
  rw [Model.q111 hn]
  simpa [Complex.dist_eq] using hw

lemma q117 {n : ℕ} (hn : 0 < n) :
    q24 n 1 ⊆ ⋃ k ∈ Finset.range n, q21 n k := by
  intro z hz
  have hw : z ^ n ∈ ball (1 : ℂ) 1 := q19 hz
  have hw0 : z ^ n ≠ 0 :=
    Complex.slitPlane_ne_zero (Complex.ball_one_subset_slitPlane hw)
  obtain ⟨k, hk, hzk⟩ := Model.q99 hn rfl hw0
  exact Set.mem_iUnion₂.mpr ⟨k, hk, ⟨z ^ n, hw, hzk.symm⟩⟩

lemma q94 {n : ℕ} (hn : 0 < n) (k : ℕ) :
    IsConnected (q21 n k) := by
  have hball : (ball (1 : ℂ) 1).Nonempty :=
    ⟨1, mem_ball_self (by positivity)⟩
  exact ((convex_ball (1 : ℂ) 1).isConnected hball).image
    (Model.q65 n k) (Model.q38 hn k)

/-- A tangent-disk q65, as an equalizer inside the open lemniscate.  The
equalizer presentation makes relative closedness immediate even though the
disk itself is not compact. -/
def q5 (n k : ℕ) : Set (q24 n 1) :=
  {z | z.1 = Model.q65 n k (z.1 ^ n)}

lemma q29 {n : ℕ} (hn : 0 < n) (k : ℕ)
    (z : q24 n 1) :
    z ∈ q5 n k ↔ z.1 ∈ q21 n k := by
  constructor
  · intro hz
    exact ⟨z.1 ^ n, q19 z.2, hz.symm⟩
  · rintro ⟨w, hw, hwz⟩
    change z.1 = Model.q65 n k (z.1 ^ n)
    have hpow : z.1 ^ n = w := by
      rw [← hwz, Model.q111 hn]
    simpa [hpow] using hwz.symm

lemma q66 {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Continuous (fun z : q24 n 1 ↦ Model.q65 n k (z.1 ^ n)) := by
  exact (Model.q38 hn k).comp_continuous
    (continuous_subtype_val.pow n) fun z ↦ q19 z.2

lemma q34 {n : ℕ} (hn : 0 < n) (k : ℕ) :
    IsClosed (q5 n k) := by
  exact isClosed_eq continuous_subtype_val
    (q66 hn k)

lemma q67 {n : ℕ} (hn : 0 < n) :
    Pairwise (Function.onFun Disjoint
      (fun k : Fin n ↦ q5 n k)) := by
  intro i j hij
  change Disjoint (q5 n i)
    (q5 n j)
  rw [Set.disjoint_left]
  intro z hzi hzj
  have hw0 : z.1 ^ n ≠ 0 := Complex.slitPlane_ne_zero
    (Complex.ball_one_subset_slitPlane (q19 z.2))
  have hij' : (i : ℕ) = j := Model.q70 hn hw0 i.isLt j.isLt
    (hzi.symm.trans hzj)
  exact hij (Fin.ext hij')

lemma q47 {n : ℕ} (hn : 0 < n) :
    ⋃ k : Fin n, q5 n k = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨k, hk, hzk⟩ := Set.mem_iUnion₂.mp (q117 hn z.2)
  exact Set.mem_iUnion.mpr
    ⟨⟨k, Finset.mem_range.mp hk⟩, (q29 hn k z).mpr hzk⟩

lemma q81 {n : ℕ} (hn : 0 < n)
    (k : ℕ) (hk : k < n) : IsOpen (q5 n k) := by
  have hclosed :
      IsClosed (⋃ l ∈ Finset.erase (Finset.range n) k,
        q5 n l) := by
    exact isClosed_biUnion_finset fun l _ ↦ q34 hn l
  have heq :
      (⋃ l ∈ Finset.erase (Finset.range n) k,
          q5 n l) =
        (q5 n k)ᶜ := by
    ext z
    constructor
    · intro hz
      obtain ⟨l, hl, hzl⟩ := Set.mem_iUnion₂.mp hz
      have hlrange : l < n := Finset.mem_range.mp (Finset.mem_of_mem_erase hl)
      have hlne : l ≠ k := (Finset.mem_erase.mp hl).1
      intro hzk
      have hw0 : z.1 ^ n ≠ 0 := Complex.slitPlane_ne_zero
        (Complex.ball_one_subset_slitPlane (q19 z.2))
      exact hlne (Model.q70 hn hw0 hlrange hk
        (hzl.symm.trans hzk))
    · intro hzk
      have hzcover : z ∈ ⋃ l : Fin n, q5 n l := by
        rw [q47 hn]
        exact Set.mem_univ z
      obtain ⟨l, hzl⟩ := Set.mem_iUnion.mp hzcover
      have hlne : (l : ℕ) ≠ k := by
        rintro heq
        apply hzk
        simpa [heq] using hzl
      exact Set.mem_iUnion₂.mpr
        ⟨l, Finset.mem_erase.mpr ⟨hlne, Finset.mem_range.mpr l.isLt⟩, hzl⟩
  rw [← isClosed_compl_iff]
  simpa [← heq] using hclosed

lemma q77 {n : ℕ} (hn : 0 < n) (k : ℕ) :
    IsConnected (q5 n k) := by
  let e : q21 n k → q24 n 1 :=
    fun z ↦ ⟨z.1, q50 hn k z.2⟩
  have himage : e '' Set.univ = q5 n k := by
    ext z
    constructor
    · rintro ⟨w, -, rfl⟩
      exact (q29 hn k _).mpr w.2
    · intro hz
      exact ⟨⟨z.1, (q29 hn k z).mp hz⟩,
        Set.mem_univ _, rfl⟩
  have he : Continuous e := by
    exact Continuous.subtype_mk continuous_subtype_val
      (fun z : q21 n k ↦ q50 hn k z.2)
  let hconnected : ConnectedSpace (q21 n k) :=
    Subtype.connectedSpace (q94 hn k)
  rw [← himage]
  exact (isConnected_univ : IsConnected (Set.univ :
    Set (q21 n k))).image e he.continuousOn

lemma q95 {n : ℕ} (hn : 0 < n) :
    Nat.card (ConnectedComponents (q24 n 1)) = n := by
  let e : ConnectedComponents (q24 n 1) ≃ Fin n :=
    ConnectedComponents.equivOfIsClopenOfIsConnected
      (fun k ↦ ⟨q34 hn k,
        q81 hn k k.isLt⟩)
      (q67 hn)
      (q47 hn)
      (fun k ↦ q77 hn k)
  simpa using Nat.card_congr e

lemma q27 {n : ℕ} (hn : 0 < n) :
    Function.Injective (q9 n 1) := by
  intro i j hij
  apply Fin.ext
  exact Model.q70 hn one_ne_zero i.isLt j.isLt (by
    simpa [q9] using hij)

lemma q31 {n : ℕ} (hn : 0 < n) :
    (q20 n 1).roots =
      (Finset.univ.image (q9 n 1)).val := by
  apply Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
  · intro w hw
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hw
    simp [q20, q118 hn]
  · rw [q100 (1 : ℝ)]
    rw [Finset.card_image_of_injective _ (q27 hn)]
    simp
  · exact (q39 hn 1).ne_zero

lemma q89 {n : ℕ} (hn : 0 < n) :
    q1 (q9 n 1) = q20 n 1 := by
  apply Polynomial.funext
  intro w
  rw [q28,
    (IsAlgClosed.splits (q20 n 1)).eval_eq_prod_roots_of_monic
      (q39 hn 1), q31 hn]
  change (∏ i, (w - q9 n 1 i)) =
    ∏ x ∈ Finset.image (q9 n 1) Finset.univ, (w - x)
  rw [Finset.prod_image (q27 hn).injOn]

lemma q90 {n : ℕ} (hn : 0 < n) :
    q4 (q1 (q9 n 1)) = q24 n 1 := by
  ext w
  simp [q4, q24, q89 hn,
    q20, Model.f]

/-- The roots of `z^n - 1` have exactly `n` open unit-lemniscate
components, including at the tangent endpoint where the closed sheets meet at
the origin. -/
lemma q91 {n : ℕ} (hn : 0 < n) :
    q17 (q1 (q9 n 1)) = n := by
  unfold q17
  rw [q90 hn]
  exact q95 hn

/-! ### Every component contains a root -/

lemma q105 (p : Polynomial ℂ) (_hp : p.Monic)
    (hpdeg : 1 ≤ p.natDegree) : Bornology.IsBounded (q4 p) := by
  have hgrowth : ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → 1 < ‖p.eval z‖ := by
    have htendsto :
        Tendsto (fun z : ℂ ↦ ‖p.eval z‖)
          (Filter.comap (fun z : ℂ ↦ ‖z‖) atTop) atTop := by
      apply_rules [Polynomial.tendsto_norm_atTop]
      · exact Polynomial.natDegree_pos_iff_degree_pos.mp hpdeg
      · exact Filter.tendsto_comap
    have hevent := htendsto.eventually_gt_atTop 1
    rw [Filter.eventually_comap, Filter.eventually_atTop] at hevent
    obtain ⟨R, hR⟩ := hevent
    exact ⟨R, fun z hz ↦ hR _ hz.le _ rfl⟩
  obtain ⟨R, hR⟩ := hgrowth
  rw [isBounded_iff_forall_norm_le]
  exact ⟨R, fun z hz ↦ not_lt.mp fun h ↦
    (not_le_of_gt (hR z h)) (le_of_lt hz)⟩

lemma q48
    {S : Set ℂ} (hS : IsOpen S) {U : Set ℂ}
    (hU : IsPreconnected U) (hUopen : IsOpen U) (hUS : U ⊆ S)
    (hUmax : ∀ V : Set ℂ, IsPreconnected V → IsOpen V → U ⊆ V → V ⊆ S → V = U) :
    frontier U ⊆ Sᶜ := by
  contrapose! hUmax
  obtain ⟨z, hzfront, hzS⟩ : ∃ z, z ∈ frontier U ∧ z ∈ S := by
    grind
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ball z ε ⊆ S :=
    Metric.isOpen_iff.mp hS z hzS
  obtain ⟨w, hwU, hwball⟩ : ∃ w ∈ U, w ∈ ball z ε := by
    exact Exists.elim
      (mem_closure_iff_nhds_basis Metric.nhds_basis_ball |>.1 hzfront.1 ε hε)
      (fun w hw ↦ ⟨w, hw.1, hw.2⟩)
  refine ⟨U ∪ ball z ε, ?_, ?_, Set.subset_union_left,
    Set.union_subset hUS hball, ?_⟩
  · exact hU.union w hwU hwball (convex_ball z ε).isPreconnected
  · exact hUopen.union Metric.isOpen_ball
  · intro heq
    have hzU : z ∈ U := by
      rw [← heq]
      exact Set.mem_union_right U (mem_ball_self hε)
    have hzinterior : z ∈ interior U :=
      mem_interior_iff_mem_nhds.mpr (hUopen.mem_nhds hzU)
    exact hzfront.2 hzinterior

lemma q82 {p : Polynomial ℂ} {U : Set ℂ}
    (hfront : frontier U ⊆ (q4 p)ᶜ) {z : ℂ}
    (hz : z ∈ frontier U) : 1 ≤ ‖p.eval z‖ := by
  have hz' := hfront hz
  simpa [q4] using hz'

lemma q78 {p : Polynomial ℂ} {U : Set ℂ}
    (hnoRoot : ∀ z ∈ U, ¬p.IsRoot z)
    (hfront : frontier U ⊆ (q4 p)ᶜ) :
    ∀ z ∈ closure U, p.eval z ≠ 0 := by
  rw [closure_eq_self_union_frontier]
  intro z hz
  rcases hz with hz | hz
  · exact hnoRoot z hz
  · intro heval
    exact hfront hz (by simp [q4, heval])

lemma q83 {p : Polynomial ℂ} {U : Set ℂ}
    (hne : ∀ z ∈ closure U, p.eval z ≠ 0) :
    DiffContOnCl ℂ (fun z ↦ (p.eval z)⁻¹) U := by
  refine ⟨p.differentiable.differentiableOn.inv ?_, ?_⟩
  · exact fun x hx ↦ hne x (subset_closure hx)
  · exact ContinuousOn.inv₀ p.continuous.continuousOn hne

/-- Every maximal open connected piece of a positive-degree monic unit
lemniscate contains a root. -/
theorem q109 (p : Polynomial ℂ) (hp : p.Monic)
    (hpdeg : 1 ≤ p.natDegree) (U : Set ℂ)
    (hU : IsPreconnected U) (hUopen : IsOpen U)
    (hUS : U ⊆ q4 p) (hUne : U.Nonempty)
    (hUmax : ∀ V : Set ℂ, IsPreconnected V → IsOpen V →
      U ⊆ V → V ⊆ q4 p → V = U) :
    ∃ z ∈ U, p.IsRoot z := by
  by_contra hroot
  have hnoRoot : ∀ z ∈ U, ¬p.IsRoot z := by aesop
  have hfront : frontier U ⊆ (q4 p)ᶜ :=
    q48
      (q64 p) hU hUopen hUS hUmax
  have hne : ∀ z ∈ closure U, p.eval z ≠ 0 :=
    q78 hnoRoot hfront
  have hmax : ∀ z ∈ closure U, ‖(p.eval z)⁻¹‖ ≤ 1 := by
    apply_rules [Complex.norm_le_of_forall_mem_frontier_norm_le]
    · exact (q105 p hp hpdeg).subset hUS
    · exact q83 hne
    · intro z hz
      simpa using inv_le_one_of_one_le₀
        (q82 hfront hz)
  obtain ⟨z, hz⟩ := hUne
  have hzsmall : ‖p.eval z‖ < 1 := hUS hz
  have hzpos : 0 < ‖p.eval z‖ := norm_pos_iff.mpr (hnoRoot z hz)
  exact (not_le_of_gt (one_lt_inv₀ hzpos |>.2 hzsmall))
    (by simpa using hmax z (subset_closure hz))

/-- The component occupied by an indexed root. -/
noncomputable def q18 {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    ConnectedComponents (q4 (q1 z)) :=
  ConnectedComponents.mk ⟨z i, q25 z i⟩

lemma q36 {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) :
    Function.Surjective (q18 z) := by
  intro c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  let U := connectedComponentIn (q4 (q1 z)) x.1
  have hxU : x.1 ∈ U := mem_connectedComponentIn x.2
  obtain ⟨y, hyU, hyroot⟩ := q109
      (q1 z) (q73 z)
      (by rw [q104]; omega) U
      isPreconnected_connectedComponentIn
      (q64 (q1 z)).connectedComponentIn
      (connectedComponentIn_subset _ _) ⟨x.1, hxU⟩ (by
        intro V hV _ hUV hVS
        apply Set.Subset.antisymm
        · exact hV.subset_connectedComponentIn (hUV hxU) hVS
        · exact hUV)
  rw [Polynomial.IsRoot.def] at hyroot
  rw [q28] at hyroot
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hyroot
  refine ⟨i, ?_⟩
  change ConnectedComponents.mk ⟨z i, q25 z i⟩ =
    ConnectedComponents.mk x
  rw [ConnectedComponents.coe_eq_coe']
  dsimp [U] at hyU
  rw [connectedComponentIn_eq_image x.2] at hyU
  obtain ⟨y', hy'comp, hy'eq⟩ := hyU
  have hyval : y'.1 = z i := by
    exact hy'eq.trans (sub_eq_zero.mp hi)
  have hy'sub : y' = ⟨z i, q25 z i⟩ := Subtype.ext hyval
  rw [hy'sub] at hy'comp
  simpa [q18] using hy'comp

lemma q59 {n : ℕ} (z : Fin n → ℂ)
    {B : Set ℂ} (hB : IsConnected B)
    (hBsub : B ⊆ q4 (q1 z))
    {i j : Fin n} (hi : z i ∈ B) (hj : z j ∈ B) :
    q18 z i = q18 z j := by
  let B' : Set (q4 (q1 z)) :=
    Subtype.val ⁻¹' B
  have himage : Subtype.val '' B' = B := by
    apply Set.Subset.antisymm
    · rintro x ⟨x', hx', rfl⟩
      exact hx'
    · intro x hx
      exact ⟨⟨x, hBsub hx⟩, hx, rfl⟩
  have hB' : IsPreconnected B' := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [himage]
    exact hB.isPreconnected
  change ConnectedComponents.mk
      (⟨z i, q25 z i⟩ : q4 (q1 z)) =
    ConnectedComponents.mk
      (⟨z j, q25 z j⟩ : q4 (q1 z))
  rw [ConnectedComponents.coe_eq_coe']
  exact hB'.subset_connectedComponent hj hi

/-- If a nonempty set of indexed roots lies in one connected subset of the
lemniscate, all those indices consume only one component. -/
lemma q35 {n : ℕ} (hn : 0 < n)
    (z : Fin n → ℂ) (A : Finset (Fin n)) (hA : A.Nonempty)
    {B : Set ℂ} (hB : IsConnected B)
    (hBsub : B ⊆ q4 (q1 z))
    (hroots : ∀ i ∈ A, z i ∈ B) :
    q17 (q1 z) ≤ n - A.card + 1 := by
  let i₀ : Fin n := hA.choose
  have hi₀A : i₀ ∈ A := hA.choose_spec
  let g : Option {i : Fin n // i ∉ A} →
      ConnectedComponents (q4 (q1 z))
    | none => q18 z i₀
    | some i => q18 z i.1
  have hg : Function.Surjective g := by
    intro c
    obtain ⟨i, hi⟩ := q36 hn z c
    by_cases hiA : i ∈ A
    · refine ⟨none, ?_⟩
      exact (q59 z hB hBsub
        (hroots i hiA) (hroots i₀ hi₀A)).symm.trans hi
    · exact ⟨some ⟨i, hiA⟩, hi⟩
  unfold q17
  calc
    Nat.card (ConnectedComponents (q4 (q1 z))) ≤
        Nat.card (Option {i : Fin n // i ∉ A}) :=
      Nat.card_le_card_of_surjective g hg
    _ = n - A.card + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option,
        Fintype.card_subtype_compl (fun i : Fin n ↦ i ∈ A),
        Fintype.card_subtype]
      simp

/-! ### The asymptotic component gap -/

lemma q51
    {K : Set ℂ} (hK : IsCompact K) {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε)
    (hprod : ∀ z : Fin m → K, q3 ε z < 1)
    (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) (hn_top : Tendsto n atTop atTop)
    (z : ∀ k, Fin (n k) → K) (μ : ProbabilityMeasure K)
    (hμ : Tendsto (fun k ↦ q15 (hn k) (z k)) atTop (𝓝 μ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      (q17 (q1 fun i ↦ ((z k i : K) : ℂ)) : ℝ) ≤
        (1 - c) * n k := by
  classical
  let hKcompact : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨x, hxsupp, hxpot⟩ :=
    q55 hK hm hε hprod μ
  let a : ℝ := -q14 ε μ x / 4
  have ha : 0 < a := by dsimp [a]; linarith
  obtain ⟨r, hr, hkernelBall⟩ :=
    q79 hK
      (by exact ⟨x, x.2⟩) hε ha (x : ℂ)
  let g := BoundedContinuousFunction.mkOfCompact
    ⟨fun y : K ↦ q2 ε (x : ℂ) (y : ℂ),
      (q6 hε).comp
        (continuous_const.prodMk continuous_subtype_val)⟩
  have hg_tendsto : Tendsto
      (fun k ↦ ∫ y, g y ∂(q15 (hn k) (z k) : Measure K))
      atTop (𝓝 (q14 ε μ x)) := by
    simpa [g, q14] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ g)
  have hpot_event : ∀ᶠ k in atTop,
      (∫ y, g y ∂(q15 (hn k) (z k) : Measure K)) <
        q14 ε μ x / 2 :=
    (tendsto_order.1 hg_tendsto).2 _ (by linarith)
  let G : Set K := {y | (y : ℂ) ∈ ball (x : ℂ) r}
  have hGopen : IsOpen G :=
    Metric.isOpen_ball.preimage continuous_subtype_val
  have hxGnhds : G ∈ 𝓝 x := hGopen.mem_nhds (mem_ball_self hr)
  have hGpos : 0 < (μ : Measure K) G :=
    (Measure.mem_support_iff_forall x).mp hxsupp G hxGnhds
  let b : ℝ≥0∞ := (μ : Measure K) G / 2
  have hbpos : 0 < b := ENNReal.half_pos hGpos.ne'
  have hbtop : b ≠ ∞ := by
    exact (ENNReal.div_lt_top (measure_ne_top μ G)
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)).ne
  have hblt : b < (μ : Measure K) G :=
    ENNReal.half_lt_self hGpos.ne' (measure_ne_top μ G)
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hGopen
  have hmass_event : ∀ᶠ k in atTop,
      b < (q15 (hn k) (z k) : Measure K) G :=
    eventually_lt_of_lt_liminf (hblt.trans_le hport)
  have hbReal : 0 < b.toReal := ENNReal.toReal_pos hbpos.ne' hbtop
  let c : ℝ := b.toReal / 2
  have hc : 0 < c := half_pos hbReal
  obtain ⟨N : ℕ, hN⟩ := exists_nat_ge (1 / c)
  have hn_event : ∀ᶠ k in atTop, N ≤ n k := hn_top (eventually_ge_atTop N)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hpot_event, hmass_event, hn_event] with k hkpot hkmass hkn
  let hnonempty : Nonempty (Fin (n k)) := ⟨⟨0, hn k⟩⟩
  let A : Finset (Fin (n k)) :=
    Finset.univ.filter fun i ↦ ((z k i : K) : ℂ) ∈ ball (x : ℂ) r
  have hAcard : b.toReal * n k < (A.card : ℝ) := by
    have hmeasure :
        (q15 (hn k) (z k) : Measure K) G =
          ((z k ⁻¹' G).ncard : ℝ≥0∞) / n k :=
      q97 (hn k) (z k) hGopen.measurableSet
    have hratio_top : ((z k ⁻¹' G).ncard : ℝ≥0∞) / n k ≠ ∞ := by
      rw [← hmeasure]
      exact measure_ne_top _ _
    have hreal := (ENNReal.toReal_lt_toReal hbtop hratio_top).2 (by
      rwa [hmeasure] at hkmass)
    have hnreal : (0 : ℝ) < n k := by exact_mod_cast hn k
    have hncard : (z k ⁻¹' G).ncard = A.card := by
      have hset : z k ⁻¹' G = (A : Set (Fin (n k))) := by
        ext i
        simp [A, G]
      rw [hset, Set.ncard_coe_finset]
    change b.toReal < (((z k ⁻¹' G).ncard : ℝ≥0∞) / n k).toReal at hreal
    rw [ENNReal.toReal_div, hncard] at hreal
    norm_num at hreal
    have hbformula : b.toReal = ((μ : Measure K) G).toReal / 2 := by
      simp [b]
    rw [← hbformula] at hreal
    exact (lt_div_iff₀ hnreal).mp hreal
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hAe
    have : A.card = 0 := by simp [hAe]
    rw [this, Nat.cast_zero] at hAcard
    exact (not_lt_of_ge (mul_nonneg hbReal.le (by positivity))) hAcard
  have hsumBall : ∀ w ∈ ball (x : ℂ) r,
      ∑ i, q2 ε w ((z k i : K) : ℂ) < 0 := by
    intro w hw
    have hpoint : ∀ i : Fin (n k),
        q2 ε w ((z k i : K) : ℂ) <
          q2 ε (x : ℂ) ((z k i : K) : ℂ) + a :=
      fun i ↦ hkernelBall w hw (z k i)
    have hsumlt :
        (∑ i, q2 ε w ((z k i : K) : ℂ)) <
          ∑ i, (q2 ε (x : ℂ) ((z k i : K) : ℂ) + a) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hpoint i
    have hkpot' :
        (∑ i, q2 ε (x : ℂ) ((z k i : K) : ℂ)) / n k <
          q14 ε μ x / 2 := by
      calc
        _ = ∫ y, q2 ε (x : ℂ) (y : ℂ)
              ∂(q15 (hn k) (z k) : Measure K) :=
          (q88 (hn k) (z k)
            ((q6 hε).comp
              (continuous_const.prodMk continuous_subtype_val))).symm
        _ < _ := by simpa [g] using hkpot
    have hnreal : (0 : ℝ) < n k := by exact_mod_cast hn k
    have hsumx :
        (∑ i, q2 ε (x : ℂ) ((z k i : K) : ℂ)) <
          (q14 ε μ x / 2) * n k :=
      (div_lt_iff₀ hnreal).mp hkpot'
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsumlt
    dsimp [a] at hsumlt
    nlinarith
  have hballsub : ball (x : ℂ) r ⊆
      q4 (q1 fun i ↦ ((z k i : K) : ℂ)) :=
    q41 hε (z k) (x : ℂ) hsumBall
  have hcomp := q35 (hn k)
    (fun i ↦ ((z k i : K) : ℂ)) A hAne
    (Metric.isConnected_ball hr) hballsub (by
      intro i hi
      simpa [A] using (Finset.mem_filter.mp hi).2)
  have hAcard_le : A.card ≤ n k := by simpa using Finset.card_le_univ A
  have hcompR :
      (q17 (q1 fun i ↦ ((z k i : K) : ℂ)) : ℝ) ≤
        n k - A.card + 1 := by
    exact_mod_cast hcomp
  have hlarge : 1 ≤ c * n k := by
    have hcN : 1 / c ≤ n k := hN.trans (by exact_mod_cast hkn)
    calc
      1 = c * (1 / c) := by field_simp
      _ ≤ c * n k := mul_le_mul_of_nonneg_left hcN hc.le
  dsimp [c] at hlarge ⊢
  nlinarith

/-! ### The exact assertions resolved by Ghosh--Ramachandran -/

/-- The asymptotic gap assertion.  This spelling makes the eventual quantifier
explicit: the theorem is not a claim about the finitely many small degrees. -/
def q60 (K : Set ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ z : Fin n → ℂ,
    (∀ i, z i ∈ K) →
      (q17 (q1 z) : ℝ) ≤ (1 - c) * n

theorem q42
    {K : Set ℂ} (hK : IsCompact K) {d : ℝ}
    (hdiam : q8 K d) (hd₀ : 0 < d) (hd₁ : d < 1) :
    q60 K := by
  classical
  obtain ⟨m, hm, q, hq₀, hq₁, hmq⟩ :=
    q92 hdiam hd₀ hd₁
  obtain ⟨ε, hε, hprod⟩ :=
    q93 hK hm hq₀ hq₁ hmq
  by_contra hgap
  have hbad (k : ℕ) :
      ∃ n ≥ k + 1, ∃ z : Fin n → ℂ, (∀ i, z i ∈ K) ∧
        (1 - 1 / (k + 1 : ℝ)) * n <
          (q17 (q1 z) : ℝ) := by
    by_contra hnone
    apply hgap
    refine ⟨1 / (k + 1 : ℝ), by positivity, k + 1, ?_⟩
    intro n hnlarge z hzK
    apply le_of_not_gt
    intro hviol
    apply hnone
    exact ⟨n, hnlarge, z, hzK, hviol⟩
  choose n hnlarge z hzK hzbad using hbad
  have hn : ∀ k, 0 < n k := fun k ↦ lt_of_lt_of_le (by omega) (hnlarge k)
  let zK : ∀ k, Fin (n k) → K := fun k i ↦ ⟨z k i, hzK k i⟩
  have hn_top : Tendsto n atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨N, fun k hk ↦ ?_⟩
    have hklarge := hnlarge k
    omega
  let hKcompact : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨μ, φ, hφmono, hμ⟩ := CompactSpace.tendsto_subseq
    (fun k ↦ q15 (hn k) (zK k))
  have hφtop : Tendsto φ atTop atTop := hφmono.tendsto_atTop
  have hnφtop : Tendsto (fun k ↦ n (φ k)) atTop atTop := hn_top.comp hφtop
  obtain ⟨c, hc, hgood⟩ := q51
    hK hm hε hprod (fun k ↦ n (φ k)) (fun k ↦ hn (φ k)) hnφtop
    (fun k ↦ zK (φ k)) μ hμ
  obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (1 / c)
  have hφlarge : ∀ᶠ k in atTop, N ≤ φ k := hφtop (eventually_ge_atTop N)
  obtain ⟨k, hgoodk, hφk⟩ := (hgood.and hφlarge).exists
  have hdenpos : (0 : ℝ) < φ k + 1 := by positivity
  have hrecip : 1 / (φ k + 1 : ℝ) < c := by
    apply (div_lt_iff₀ hdenpos).2
    have hcInv : c * (1 / c) = 1 := by field_simp
    have hNreal : (1 / c : ℝ) < N := hN
    have hNφ : (N : ℝ) ≤ φ k + 1 := by exact_mod_cast (hφk.trans (Nat.le_add_right _ _))
    nlinarith
  have hnreal : (0 : ℝ) < n (φ k) := by exact_mod_cast hn (φ k)
  have hcoeff :
      (1 - c) * n (φ k) <
        (1 - 1 / (φ k + 1 : ℝ)) * n (φ k) := by
    nlinarith
  exact (not_lt_of_ge hgoodk) (hcoeff.trans (hzbad (φ k)))

/-! ### A capacity-one set with maximal lemniscates -/

/-- The unit circle with one isolated outlier.  The outlier forces circumradius
strictly larger than one but, being finite, does not change the transfinite
diameter.  The latter fact is proved directly below from Vandermonde bounds. -/
def q12 : Set ℂ := sphere (0 : ℂ) 1 ∪ {(2 : ℂ)}

lemma q16 {z : ℂ} :
    z ∈ q12 ↔ ‖z‖ = 1 ∨ z = 2 := by
  simp [q12, or_comm]

lemma q110 : IsClosed q12 :=
  Metric.isClosed_sphere.union isClosed_singleton

lemma q52 {n : ℕ} (z : Fin n → ℂ) :
    q0 z = ‖(Matrix.vandermonde z).det‖ := by
  rw [Matrix.det_vandermonde, norm_prod]
  simp_rw [norm_prod]
  unfold q0
  congr 1
  funext i
  apply Finset.prod_congr rfl
  intro j hj
  rw [norm_sub_rev]

lemma q106 {n : ℕ} (z : Fin n → ℂ)
    (hz : ∀ i, z i ∈ q12) (hinj : Function.Injective z)
    (σ : Equiv.Perm (Fin n)) :
    ‖Equiv.Perm.sign σ • ∏ i, Matrix.vandermonde z (σ i) i‖ ≤
      (2 : ℝ) ^ (n - 1) := by
  have hsign (x : ℂ) : ‖Equiv.Perm.sign σ • x‖ = ‖x‖ := by
    change ‖((Equiv.Perm.sign σ : ℤˣ) : ℤ) • x‖ = ‖x‖
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simp [h]
  rw [hsign, norm_prod]
  simp_rw [Matrix.vandermonde_apply, norm_pow]
  by_cases hout : ∃ i : Fin n, z (σ i) = 2
  · obtain ⟨i₀, hi₀⟩ := hout
    rw [Fintype.prod_eq_mul_prod_compl i₀]
    have hrest :
        ∏ i ∈ ({i₀}ᶜ : Finset (Fin n)), ‖z (σ i)‖ ^ (i : ℕ) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hine : i ≠ i₀ := by simpa using hi
      have hnot : z (σ i) ≠ 2 := by
        intro heq
        have : σ i = σ i₀ := hinj (heq.trans hi₀.symm)
        exact hine (σ.injective this)
      rcases q16.mp (hz (σ i)) with hone | htwo
      · simp [hone]
      · exact (hnot htwo).elim
    rw [hrest, mul_one, hi₀]
    norm_num [Complex.norm_def, Complex.normSq]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · have hone : ∀ i : Fin n, ‖z (σ i)‖ = 1 := by
      intro i
      rcases q16.mp (hz (σ i)) with h | h
      · exact h
      · exact (hout ⟨i, h⟩).elim
    have hprod : ∏ i : Fin n, ‖z (σ i)‖ ^ (i : ℕ) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      rw [hone i, one_pow]
    rw [hprod]
    exact one_le_pow₀ (by norm_num)

lemma q68 {n : ℕ} (z : Fin n → ℂ)
    (hz : ∀ i, z i ∈ q12) :
    ‖(Matrix.vandermonde z).det‖ ≤ (n : ℝ) ^ n * (2 : ℝ) ^ n := by
  by_cases hinj : Function.Injective z
  · rw [Matrix.det_apply]
    calc
      ‖∑ σ : Equiv.Perm (Fin n),
          Equiv.Perm.sign σ • ∏ i, Matrix.vandermonde z (σ i) i‖ ≤
          ∑ _σ : Equiv.Perm (Fin n), (2 : ℝ) ^ (n - 1) := by
            exact norm_sum_le_of_le _ fun σ _ ↦ q106 z hz hinj σ
      _ = (n.factorial : ℝ) * (2 : ℝ) ^ (n - 1) := by
        simp [Fintype.card_perm]
      _ ≤ (n : ℝ) ^ n * (2 : ℝ) ^ n := by
        have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
          exact_mod_cast Nat.factorial_le_pow n
        have hpow : (2 : ℝ) ^ (n - 1) ≤ 2 ^ n := by
          exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)
        exact mul_le_mul hfac hpow (by positivity) (by positivity)
  · have hdet : (Matrix.vandermonde z).det = 0 :=
      Matrix.det_vandermonde_eq_zero_iff.mpr (Function.not_injective_iff.mp hinj)
    rw [hdet, norm_zero]
    positivity

lemma q46 {n : ℕ} (i : Fin n) :
  ‖q9 n 1 i‖ = 1 := by
  simp only [q9, Model.q65]
  rw [norm_mul, Complex.norm_exp]
  norm_num

lemma q96 {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ∏ j ∈ Finset.univ.erase i, ‖q9 n 1 i - q9 n 1 j‖ = n := by
  let p := q20 n 1
  have hi : q9 n 1 i ∈ p.roots := by
    rw [show p = q20 n 1 by rfl, q31 hn]
    simp
  have hder := (IsAlgClosed.splits p).eval_root_derivative
    (q39 hn 1) hi
  have herase :
      ((Finset.univ.image (q9 n 1)).val.erase (q9 n 1 i)) =
        (((Finset.univ.erase i).image (q9 n 1)).val) := by
    exact congrArg Finset.val
      (Finset.image_erase (q27 hn) Finset.univ i).symm
  rw [show p = q20 n 1 by rfl, q31 hn, herase] at hder
  have hnorm := congrArg norm hder
  simp only [q20, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
    Polynomial.derivative_C, sub_zero, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_natCast, norm_pow,
    q46 i, one_pow, mul_one] at hnorm
  change (n : ℝ) = (normHom : ℂ →*₀ ℝ)
    (Multiset.map (fun x ↦ q9 n 1 i - x)
      ((Finset.univ.erase i).image (q9 n 1)).val).prod at hnorm
  rw [map_multiset_prod (normHom : ℂ →*₀ ℝ), Multiset.map_map] at hnorm
  change (n : ℝ) = ∏ x ∈ (Finset.univ.erase i).image (q9 n 1),
    ‖q9 n 1 i - x‖ at hnorm
  rw [Finset.prod_image (q27 hn).injOn] at hnorm
  simpa using hnorm.symm

lemma q61 {n : ℕ} (hn : 0 < n) :
    q0 (q9 n 1) ^ 2 = (n : ℝ) ^ n := by
  let z := q9 n 1
  have hoff := Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag
    (fun i j : Fin n ↦ ‖z i - z j‖)
  calc
    q0 z ^ 2 =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ‖z j - z i‖ * ‖z i - z j‖ := by
      rw [pow_two]
      unfold q0
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      rw [norm_sub_rev]
    _ = ∏ i : Fin n, ∏ j ∈ ({i}ᶜ : Finset (Fin n)), ‖z j - z i‖ := hoff
    _ = ∏ _i : Fin n, (n : ℝ) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hcomp : ({i}ᶜ : Finset (Fin n)) = Finset.univ.erase i := by
        ext j
        simp [Ne, eq_comm]
      rw [hcomp]
      simpa [z, norm_sub_rev] using q96 hn i
    _ = (n : ℝ) ^ n := by simp

lemma q56 {n : ℕ} (hn : 0 < n) :
    1 ≤ q0 (q9 n 1) := by
  have hsq := q61 hn
  have hpow : (1 : ℝ) ≤ (n : ℝ) ^ n := by
    exact one_le_pow₀ (by exact_mod_cast hn)
  have hnonneg := q11 (q9 n 1)
  nlinarith

lemma q80 {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ q10 (q9 n 1) := by
  rw [q10, if_pos hn]
  have hchoose : 0 < (Nat.choose n 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hn
  simpa using Real.rpow_le_rpow
    (by norm_num : (0 : ℝ) ≤ 1)
    (q56 (by omega))
    (inv_nonneg.mpr hchoose.le)

lemma q54 : Bornology.IsBounded q12 := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨2, fun z hz ↦ ?_⟩
  rcases q16.mp hz with h | rfl
  · linarith
  · norm_num

lemma q74 {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ q7 q12 n := by
  apply le_csSup_of_le (q63 q54 n)
    (show q10 (q9 n 1) ∈
      {r : ℝ | ∃ z : Fin n → ℂ, (∀ i, z i ∈ q12) ∧
        r = q10 z} from ⟨q9 n 1, fun i ↦
          q16.mpr (Or.inl
            (q46 i)), rfl⟩)
  exact q80 hn

/-- A convenient explicit upper envelope for the Fekete diameters of
`q12`. -/
def q43 (n : ℕ) : ℝ :=
  Real.rpow (((2 : ℝ) * n) ^ n) ((Nat.choose n 2 : ℝ)⁻¹)

lemma q69 {n : ℕ} (hn : 2 ≤ n) :
    q7 q12 n ≤ q43 n := by
  unfold q7
  apply csSup_le
  · refine ⟨q10 (fun _ : Fin n ↦ (1 : ℂ)), ?_⟩
    exact ⟨fun _ ↦ 1, fun _ ↦ q16.mpr (Or.inl (by simp)), rfl⟩
  · intro b hb
    obtain ⟨z, hzK, rfl⟩ := hb
    rw [q10, if_pos hn]
    unfold q43
    apply Real.rpow_le_rpow (q11 z)
    · calc
        q0 z = ‖(Matrix.vandermonde z).det‖ :=
          q52 z
        _ ≤ (n : ℝ) ^ n * (2 : ℝ) ^ n :=
          q68 z hzK
        _ = ((2 : ℝ) * n) ^ n := by rw [mul_pow]; ring
    · have hchoose : 0 < (Nat.choose n 2 : ℝ) := by
        exact_mod_cast Nat.choose_pos hn
      exact inv_nonneg.mpr hchoose.le

lemma q107 : Tendsto q43 atTop (𝓝 1) := by
  have hx : Tendsto (fun n : ℕ ↦ (2 : ℝ) * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have h := (tendsto_rpow_div_mul_add (4 : ℝ) 1 (-2) zero_ne_one).comp hx
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  unfold q43
  have hrpow :
      Real.rpow (((2 : ℝ) * n) ^ n) ((Nat.choose n 2 : ℝ)⁻¹) =
        Real.rpow ((2 : ℝ) * n) ((n : ℝ) * (Nat.choose n 2 : ℝ)⁻¹) := by
    calc
      _ = Real.rpow (Real.rpow ((2 : ℝ) * n) (n : ℝ))
          ((Nat.choose n 2 : ℝ)⁻¹) := by
            congr 2
            exact (Real.rpow_natCast _ n).symm
      _ = _ := (Real.rpow_mul (by positivity) _ _).symm
  rw [hrpow]
  change Real.rpow ((2 : ℝ) * n) (4 / (1 * ((2 : ℝ) * n) + -2)) =
    Real.rpow ((2 : ℝ) * n) ((n : ℝ) * (Nat.choose n 2 : ℝ)⁻¹)
  apply congrArg (Real.rpow ((2 : ℝ) * n))
  rw [Nat.cast_choose_two]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnm1 : (n : ℝ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  have hnp : (n : ℝ) + -1 ≠ 0 := by
    simpa [sub_eq_add_neg] using hnm1
  field_simp [hn0, hnm1, hnp]
  ring

theorem q71 :
    q8 q12 1 := by
  unfold q8
  refine ⟨q54, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds q107
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact q74 hn
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact q69 hn

lemma q49 :
    ¬ ∃ a : ℂ, q12 ⊆ closedBall a 1 := by
  rintro ⟨a, ha⟩
  have hm : (-1 : ℂ) ∈ q12 := by
    rw [q16]
    left
    norm_num
  have ht : (2 : ℂ) ∈ q12 := by
    rw [q16]
    exact Or.inr rfl
  have hma : dist (-1 : ℂ) a ≤ 1 := by
    simpa [mem_closedBall] using ha hm
  have hta : dist (2 : ℂ) a ≤ 1 := by
    simpa [mem_closedBall] using ha ht
  have htri := dist_triangle (-1 : ℂ) a 2
  have hdist : dist (-1 : ℂ) 2 = 3 := by
    norm_num [Complex.dist_eq, Complex.norm_def, Complex.normSq]
  rw [hdist, dist_comm a 2] at htri
  linarith

/-- A fixed set realizes the maximal possible number of components in
infinitely many degrees. -/
def q32 (K : Set ℂ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧ ∃ z : Fin n → ℂ,
    (∀ i, z i ∈ K) ∧ q17 (q1 z) = n

theorem q44 :
    q32 q12 := by
  intro N
  let n := max N 1
  have hn : 0 < n := by simp [n]
  refine ⟨n, le_max_left N 1, hn, q9 n 1, ?_, ?_⟩
  · intro i
    rw [q16]
    exact Or.inl (q46 i)
  · exact q91 hn

/-! ### The sharp connected-set conclusion -/

lemma q85 {n : ℕ} (z : Fin n → ℂ) (w : ℂ) :
    q0 (Fin.lastCases w z) =
      q0 z * ∏ i : Fin n, ‖z i - w‖ := by
  classical
  let z' : Fin (n + 1) → ℂ := Fin.lastCases w z
  have hIoi (i : Fin n) :
      ∏ j ∈ Finset.Ioi i.castSucc,
          ‖z' i.castSucc - z' j‖ =
        (∏ j ∈ Finset.Ioi i, ‖z i - z j‖) * ‖z i - w‖ := by
    have hs : Finset.Ioi i.castSucc =
        insert (Fin.last n) ((Finset.Ioi i).image Fin.castSucc) := by
      ext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simp
      · simp only [Finset.mem_Ioi, Fin.castSucc_lt_castSucc_iff,
          Fin.finsetImage_castSucc_Ioi, Fin.castSucc_lt_last, Finset.Ioo_insert_right,
          Finset.mem_Ioc, iff_self_and]
        exact fun _ ↦ Fin.le_last _
    rw [hs, Finset.prod_insert]
    · rw [Finset.prod_image (Fin.castSucc_injective n).injOn]
      simp [z', mul_comm]
    · simp
  change q0 z' = _
  unfold q0
  rw [Fin.prod_univ_castSucc]
  have hlast : Finset.Ioi (Fin.last n) = ∅ := by
    ext j
    constructor
    · intro hj
      exact (not_lt_of_ge (Fin.le_last j) (Finset.mem_Ioi.mp hj)).elim
    · intro hj
      simp at hj
  rw [hlast, Finset.prod_empty, mul_one]
  simp_rw [hIoi]
  rw [Finset.prod_mul_distrib]

/-- The Chebyshev minimax inequality in the form needed for the recursive
Fekete construction: a monic polynomial of degree `m` is at least
`2⁻^(m-1)` somewhere on `[-1,1]`. -/
lemma q62 {m : ℕ} (hm : 2 ≤ m)
    (P : ℝ[X]) (hP : P.Monic) (hdeg : P.natDegree = m) :
    ∃ x ∈ Icc (-1 : ℝ) 1, ((2 : ℝ) ^ (m - 1))⁻¹ ≤ |P.eval x| := by
  by_contra h
  push Not at h
  let A : ℝ := (2 : ℝ) ^ (m - 1)
  let Q : ℝ[X] := Polynomial.C A * P
  have hA : 0 < A := by positivity
  have hQdeg : Q.degree ≤ (m : WithBot ℕ) := by
    change (Polynomial.C A * P).degree ≤ (m : WithBot ℕ)
    rw [Polynomial.degree_C_mul hA.ne']
    simpa [hdeg] using (Polynomial.degree_le_natDegree (p := P))
  have hQbnd : ∀ x ∈ Icc (-1 : ℝ) 1, |Q.eval x| ≤ 1 := by
    intro x hx
    have hx' := h x hx
    change |(Polynomial.C A * P).eval x| ≤ 1
    simp only [Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
    rw [abs_of_pos hA]
    exact le_of_lt <| calc
      A * |P.eval x| < A * A⁻¹ := mul_lt_mul_of_pos_left hx' hA
      _ = 1 := mul_inv_cancel₀ hA.ne'
  have hQlead : Q.leadingCoeff = (2 : ℝ) ^ (m - 1) := by
    simpa [Q, A] using hP.leadingCoeff_C_mul ((2 : ℝ) ^ (m - 1))
  have hQT : Q = Polynomial.Chebyshev.T ℝ m :=
    (Polynomial.Chebyshev.leadingCoeff_eq_iff_of_forall_abs_le_one
      hm hQdeg hQbnd).mp hQlead
  have hQone := congrArg (fun R : ℝ[X] ↦ R.eval 1) hQT
  have hAP : A * P.eval 1 = 1 := by
    simpa [Q] using hQone
  have habs := congrArg abs hAP
  have hPeq : |P.eval 1| = A⁻¹ := by
    rw [abs_mul, abs_of_pos hA, abs_one] at habs
    nlinarith [mul_inv_cancel₀ hA.ne']
  have hstrict := h 1 (by simp)
  change |P.eval 1| < A⁻¹ at hstrict
  rw [hPeq] at hstrict
  exact (lt_irrefl _ hstrict)

/-- Recursive real Fekete configurations on `[-1,1]`.  The exponent is the
telescoping sum of the sharp monic minimax constants. -/
lemma q75 (n : ℕ) (hn : 2 ≤ n) :
    ∃ x : Fin n → ℝ,
      (∀ i, x i ∈ Icc (-1 : ℝ) 1) ∧
      ((2 : ℝ) ^ Nat.choose (n - 1) 2)⁻¹ ≤
        q0 (fun i ↦ (x i : ℂ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
      let x : Fin 2 → ℝ := ![-1, 1]
      refine ⟨x, ?_, ?_⟩
      · intro i
        fin_cases i <;> simp [x]
      · norm_num [q0, x, Complex.norm_def, Complex.normSq,
          show Finset.Ioi (1 : Fin 2) = ∅ by decide]
  | succ m hm ih =>
      obtain ⟨x, hx, hV⟩ := ih
      let P : ℝ[X] := ∏ i : Fin m, (Polynomial.X - Polynomial.C (x i))
      have hPmonic : P.Monic := by
        simpa [P] using Polynomial.monic_prod_X_sub_C x Finset.univ
      have hPdeg : P.natDegree = m := by
        simp [P]
      obtain ⟨y, hyI, hy⟩ :=
        q62 hm P hPmonic hPdeg
      let x' : Fin (m + 1) → ℝ := Fin.lastCases y x
      refine ⟨x', ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [x'] using hyI
        · simpa [x'] using hx j
      · have hprod : ((2 : ℝ) ^ (m - 1))⁻¹ ≤
            ∏ i : Fin m, ‖(x i : ℂ) - (y : ℂ)‖ := by
          calc
            ((2 : ℝ) ^ (m - 1))⁻¹ ≤ |P.eval y| := hy
            _ = ∏ i : Fin m, ‖(x i : ℂ) - (y : ℂ)‖ := by
              have hPeval : P.eval y = ∏ i : Fin m, (y - x i) := by
                change Polynomial.eval y (∏ i : Fin m,
                  (Polynomial.X - Polynomial.C (x i))) = _
                have he :=
                  Polynomial.eval_prod (Finset.univ : Finset (Fin m))
                    (fun i ↦ Polynomial.X - Polynomial.C (x i)) y
                rw [he]
                simp
              rw [hPeval, Finset.abs_prod]
              apply Finset.prod_congr rfl
              intro i hi
              rw [show (x i : ℂ) - (y : ℂ) = ((x i - y : ℝ) : ℂ) by norm_num,
                Complex.norm_real]
              exact abs_sub_comm y (x i)
        have hmul :
            ((2 : ℝ) ^ Nat.choose (m - 1) 2)⁻¹ *
                ((2 : ℝ) ^ (m - 1))⁻¹ ≤
              q0 (fun i ↦ (x i : ℂ)) *
                ∏ i : Fin m, ‖(x i : ℂ) - (y : ℂ)‖ :=
          mul_le_mul hV hprod (by positivity)
            (q11 (fun i ↦ (x i : ℂ)))
        have hx'cast : (fun i ↦ (x' i : ℂ)) =
            Fin.lastCases (y : ℂ) (fun i ↦ (x i : ℂ)) := by
          funext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [x']
        rw [hx'cast, q85]
        have hchoose : Nat.choose m 2 = Nat.choose (m - 1) 2 + (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          rw [Nat.choose_succ_succ']
          simp [Nat.add_comm]
        simp only [Nat.add_sub_cancel]
        rw [hchoose, pow_add, mul_inv]
        exact hmul

/-- Signed distance along the oriented line from `a` to `b`. -/
def q13 (a b z : ℂ) : ℝ :=
  (((z - a) * (starRingEnd ℂ) (b - a)).re) / ‖b - a‖

lemma q101 (a b : ℂ) : Continuous (q13 a b) := by
  unfold q13
  fun_prop

lemma q108 {a b : ℂ} : q13 a b a = 0 := by
  simp [q13]

lemma q102 {a b : ℂ} (hab : a ≠ b) :
    q13 a b b = ‖b - a‖ := by
  have hnorm : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
  unfold q13
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change ‖b - a‖ ^ 2 / ‖b - a‖ = ‖b - a‖
  field_simp

lemma q103 {a b : ℂ} (hab : a ≠ b) (z w : ℂ) :
    |q13 a b z - q13 a b w| ≤ ‖z - w‖ := by
  have hD : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hrew : q13 a b z - q13 a b w =
      (((z - w) * (starRingEnd ℂ) (b - a)).re) / ‖b - a‖ := by
    unfold q13
    rw [← sub_div]
    congr 1
    rw [← Complex.sub_re]
    congr 1
    ring
  rw [hrew, abs_div, abs_of_pos hD]
  calc
    |(((z - w) * (starRingEnd ℂ) (b - a)).re)| / ‖b - a‖ ≤
        ‖(z - w) * (starRingEnd ℂ) (b - a)‖ / ‖b - a‖ :=
      div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hD.le
    _ = (‖z - w‖ * ‖b - a‖) / ‖b - a‖ := by
      rw [norm_mul, Complex.norm_conj]
    _ = ‖z - w‖ := by field_simp

lemma q116 (n : ℕ) :
    ∑ i : Fin n, (Finset.Ioi i).card = Nat.choose n 2 := by
  simp_rw [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range]
  rw [Finset.sum_range_reflect (fun i ↦ i) n, Finset.sum_range_id,
    Nat.choose_two_right]

lemma q113 {M : Type*} [CommMonoid M] (n : ℕ) (c : M) :
    (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, c) = c ^ Nat.choose n 2 := by
  simp_rw [Finset.prod_const]
  rw [Finset.prod_pow_eq_pow_sum, q116]

lemma q57 {K : Set ℂ}
    (hK : IsConnected K) {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ z : Fin n → ℂ, (∀ i, z i ∈ K) ∧
      (‖b - a‖ / 4) ^ Nat.choose n 2 ≤ q0 z := by
  let D : ℝ := ‖b - a‖
  have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  obtain ⟨x, hxI, hxV⟩ := q75 n hn
  let t : Fin n → ℝ := fun i ↦ D / 2 * (x i + 1)
  have htI (i : Fin n) : t i ∈ Icc (0 : ℝ) D := by
    rcases hxI i with ⟨hxi0, hxi1⟩
    constructor <;> dsimp [t] <;> nlinarith
  have hIV : Icc (0 : ℝ) D ⊆ q13 a b '' K := by
    have h := hK.isPreconnected.intermediate_value ha hb
      (q101 a b).continuousOn
    simpa [q108, q102 hab, D] using h
  have hex (i : Fin n) : ∃ w ∈ K, q13 a b w = t i := by
    simpa only [mem_image] using hIV (htI i)
  choose z hzK hzcoord using hex
  refine ⟨z, hzK, ?_⟩
  have hpair (i j : Fin n) :
      (D / 2) * ‖(x i : ℂ) - (x j : ℂ)‖ ≤ ‖z i - z j‖ := by
    calc
      (D / 2) * ‖(x i : ℂ) - (x j : ℂ)‖ =
          |(D / 2) * (x i - x j)| := by
        rw [show (x i : ℂ) - (x j : ℂ) = ((x i - x j : ℝ) : ℂ) by norm_num,
          Complex.norm_real, abs_mul, abs_of_pos (by positivity : 0 < D / 2)]
        rw [Real.norm_eq_abs]
      _ = |t i - t j| := by
        congr 1
        simp [t]
        ring
      _ = |q13 a b (z i) - q13 a b (z j)| := by
        rw [hzcoord i, hzcoord j]
      _ ≤ ‖z i - z j‖ := q103 hab _ _
  have hscale :
      (D / 2) ^ Nat.choose n 2 *
          q0 (fun i ↦ (x i : ℂ)) ≤ q0 z := by
    calc
      (D / 2) ^ Nat.choose n 2 *
          q0 (fun i ↦ (x i : ℂ)) =
          (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, D / 2) *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              ‖(x i : ℂ) - (x j : ℂ)‖) := by
        rw [q113]
        rfl
      _ = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ((D / 2) * ‖(x i : ℂ) - (x j : ℂ)‖) := by
        symm
        calc
          _ = ∏ i : Fin n,
              ((∏ _j ∈ Finset.Ioi i, D / 2) *
                ∏ j ∈ Finset.Ioi i, ‖(x i : ℂ) - (x j : ℂ)‖) := by
            apply Finset.prod_congr rfl
            intro i hi
            rw [Finset.prod_mul_distrib]
          _ = _ := by rw [Finset.prod_mul_distrib]
      _ ≤ ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ := by
        apply Finset.prod_le_prod
        · intro i hi
          positivity
        · intro i hi
          apply Finset.prod_le_prod
          · intro j hj
            positivity
          · intro j hj
            exact hpair i j
      _ = q0 z := rfl
  have hbase :
      (D / 2) ^ Nat.choose n 2 *
          (((2 : ℝ) ^ Nat.choose (n - 1) 2)⁻¹) ≤
        q0 z :=
    (mul_le_mul_of_nonneg_left hxV (by positivity)).trans hscale
  have hpow :
      (D / 4) ^ Nat.choose n 2 ≤
        (D / 2) ^ Nat.choose n 2 *
          (((2 : ℝ) ^ Nat.choose (n - 1) 2)⁻¹) := by
    have hE : Nat.choose (n - 1) 2 ≤ Nat.choose n 2 :=
      Nat.choose_le_choose 2 (Nat.sub_le n 1)
    have htwo :
        ((2 : ℝ) ^ Nat.choose (n - 1) 2) ≤
          (2 : ℝ) ^ Nat.choose n 2 := by
      exact pow_le_pow_right₀ (by norm_num) hE
    have hinv :
        ((2 : ℝ) ^ Nat.choose n 2)⁻¹ ≤
          ((2 : ℝ) ^ Nat.choose (n - 1) 2)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).2 htwo
    calc
      (D / 4) ^ Nat.choose n 2 =
          (D / 2) ^ Nat.choose n 2 *
            ((2 : ℝ) ^ Nat.choose n 2)⁻¹ := by
        rw [show D / 4 = (D / 2) / 2 by ring, div_pow, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv (by positivity)
  exact hpow.trans hbase

lemma q87 {K : Set ℂ} (hK : IsCompact K)
    (hconn : IsConnected K) {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b)
    {n : ℕ} (hn : 2 ≤ n) :
    ‖b - a‖ / 4 ≤ q7 K n := by
  obtain ⟨z, hzK, hzV⟩ :=
    q57 hconn ha hb hab n hn
  have hC : Nat.choose n 2 ≠ 0 := Nat.choose_ne_zero hn
  have hq : 0 ≤ ‖b - a‖ / 4 := by positivity
  have hvalue : ‖b - a‖ / 4 ≤ q10 z := by
    rw [q10, if_pos hn]
    calc
      ‖b - a‖ / 4 =
          Real.rpow ((‖b - a‖ / 4) ^ Nat.choose n 2)
            ((Nat.choose n 2 : ℝ)⁻¹) := by
        symm
        exact Real.pow_rpow_inv_natCast hq hC
      _ ≤ Real.rpow (q0 z)
          ((Nat.choose n 2 : ℝ)⁻¹) := by
        apply Real.rpow_le_rpow (pow_nonneg hq _) hzV
        positivity
  exact hvalue.trans (q22 hK.isBounded z hzK)

/-- Pólya's sharp continuum inequality in the exact Fekete-limit language
used in the statement: every chord has length at most four times capacity. -/
theorem q76 {K : Set ℂ} (hK : IsCompact K)
    (hconn : IsConnected K) {d : ℝ} (hd : q8 K d)
    {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) :
    ‖b - a‖ ≤ 4 * d := by
  have hevent0 : ∀ᶠ n : ℕ in atTop, 0 ≤ q7 K n := by
    filter_upwards with n
    let z : Fin n → ℂ := fun _ ↦ a
    have hzvalue : 0 ≤ q10 z := by
      unfold q10
      split
      · exact Real.rpow_nonneg (q11 z) _
      · exact le_rfl
    exact hzvalue.trans
      (q22 hK.isBounded z (fun _ ↦ ha))
  have hd0 : 0 ≤ d := ge_of_tendsto hd.2 hevent0
  by_cases hab : a = b
  · simp [hab, hd0]
  have hevent : ∀ᶠ n : ℕ in atTop, ‖b - a‖ / 4 ≤ q7 K n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact q87 hK hconn ha hb hab hn
  have hquarter : ‖b - a‖ / 4 ≤ d := ge_of_tendsto hd.2 hevent
  linarith

lemma q40
    {n : ℕ} (z : Fin n → ℂ)
    (hp : ∀ i j, ‖z i - z j‖ ≤ 1) (i₀ i : Fin n) :
    segment ℝ (z i₀) (z i) ⊆ q4 (q1 z) := by
  intro w hw
  rw [segment_eq_image] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  have hfactor (k : Fin n) :
      ‖(1 - t) • z i₀ + t • z i - z k‖ ≤ 1 := by
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    calc
      ‖(1 - t) • z i₀ + t • z i - z k‖ =
          ‖(1 - t) • (z i₀ - z k) + t • (z i - z k)‖ := by
        congr 1
        module
      _ ≤ ‖(1 - t) • (z i₀ - z k)‖ + ‖t • (z i - z k)‖ :=
        norm_add_le _ _
      _ = (1 - t) * ‖z i₀ - z k‖ + t * ‖z i - z k‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ht1, abs_of_nonneg ht0]
      _ ≤ (1 - t) * 1 + t * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hp i₀ k) ht1)
          (mul_le_mul_of_nonneg_left (hp i k) ht0)
      _ = 1 := by ring
  change ‖(q1 z).eval ((1 - t) • z i₀ + t • z i)‖ < 1
  rw [q28, Complex.norm_prod]
  obtain ⟨k, hku, hklt⟩ : ∃ k ∈ (Finset.univ : Finset (Fin n)),
      ‖(1 - t) • z i₀ + t • z i - z k‖ < 1 := by
    by_cases htlt : t < 1
    · refine ⟨i₀, Finset.mem_univ _, ?_⟩
      have ht0 : 0 ≤ t := ht.1
      calc
        ‖(1 - t) • z i₀ + t • z i - z i₀‖ = ‖t • (z i - z i₀)‖ := by
          congr 1
          module
        _ = t * ‖z i - z i₀‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
        _ ≤ t := by simpa using mul_le_mul_of_nonneg_left (hp i i₀) ht0
        _ < 1 := htlt
    · have htone : t = 1 := le_antisymm ht.2 (not_lt.mp htlt)
      refine ⟨i, Finset.mem_univ _, ?_⟩
      simp [htone]
  have herase :
      (∏ j ∈ (Finset.univ : Finset (Fin n)).erase k,
        ‖(1 - t) • z i₀ + t • z i - z j‖) ≤ 1 := by
    apply Finset.prod_le_one
    · intro j hj
      positivity
    · intro j hj
      exact hfactor j
  calc
    (∏ j : Fin n, ‖(1 - t) • z i₀ + t • z i - z j‖) =
        (∏ j ∈ (Finset.univ : Finset (Fin n)).erase k,
          ‖(1 - t) • z i₀ + t • z i - z j‖) *
          ‖(1 - t) • z i₀ + t • z i - z k‖ :=
      (Finset.prod_erase_mul Finset.univ _ hku).symm
    _ ≤ 1 * ‖(1 - t) • z i₀ + t • z i - z k‖ :=
      mul_le_mul_of_nonneg_right herase (norm_nonneg _)
    _ < 1 * 1 := mul_lt_mul_of_pos_left hklt zero_lt_one
    _ = 1 := one_mul 1

theorem q53 {n : ℕ} (hn : 0 < n)
    (z : Fin n → ℂ) (hp : ∀ i j, ‖z i - z j‖ ≤ 1) :
    q17 (q1 z) = 1 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let hnonempty : Nonempty (Fin n) := ⟨i₀⟩
  let B : Set ℂ := ⋃ i : Fin n, segment ℝ (z i₀) (z i)
  have hBconn : IsConnected B := by
    dsimp [B]
    apply IsConnected.iUnion_of_reflTransGen
    · intro i
      exact (convex_segment (z i₀) (z i)).isConnected
        ⟨z i₀, left_mem_segment ℝ _ _⟩
    · intro i j
      apply Relation.ReflTransGen.single
      exact ⟨z i₀, left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  have hBsub : B ⊆ q4 (q1 z) := by
    intro w hw
    simp only [B, mem_iUnion] at hw
    obtain ⟨i, hi⟩ := hw
    exact q40 z hp i₀ i hi
  have hroots : ∀ i ∈ (Finset.univ : Finset (Fin n)), z i ∈ B := by
    intro i hi
    exact mem_iUnion.mpr ⟨i, right_mem_segment ℝ _ _⟩
  have hupper := q35 hn z Finset.univ
    Finset.univ_nonempty hBconn hBsub hroots
  have hfinite : Finite (ConnectedComponents (q4 (q1 z))) :=
    Finite.of_surjective (q18 z) (q36 hn z)
  have hnonempty : Nonempty (ConnectedComponents (q4 (q1 z))) :=
    ⟨q18 z i₀⟩
  have hpos : 0 < q17 (q1 z) := by
    exact Nat.card_pos
  simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, zero_add] at hupper
  omega

theorem q33
    {K : Set ℂ} (hK : IsCompact K) (hconn : IsConnected K)
    {d : ℝ} (hd : q8 K d) (hdq : d ≤ 1 / 4)
    {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (hzK : ∀ i, z i ∈ K) :
    q17 (q1 z) = 1 := by
  apply q53 hn z
  intro i j
  calc
    ‖z i - z j‖ ≤ 4 * d :=
      q76 hK hconn hd (hzK j) (hzK i)
    _ ≤ 1 := by norm_num at hdq ⊢; linarith

/-- Complete formal resolution of Erdős Problem 1042. -/
theorem erdos_1042 : ((∃ K : Set ℂ,
    IsClosed K ∧
    E1042P.q8 K 1 ∧
    (¬ ∃ a : ℂ, K ⊆ Metric.closedBall a 1) ∧
    E1042P.q32 K) ∧
(∀ K : Set ℂ, IsClosed K →
    ∀ d : ℝ, E1042P.q8 K d → 0 < d → d < 1 →
      E1042P.q60 K) ∧
(∀ K : Set ℂ, IsClosed K → IsConnected K →
    ∀ d : ℝ, E1042P.q8 K d → d ≤ 1 / 4 →
      ∀ n : ℕ, 0 < n → ∀ z : Fin n → ℂ, (∀ i, z i ∈ K) →
        E1042P.q17 (E1042P.q1 z) = 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨q12, q110,
      q71,
      q49,
      q44⟩
  · intro K hK d hd hd0 hd1
    have hcompact : IsCompact K :=
      isCompact_iff_isClosed_bounded.mpr ⟨hK, hd.1⟩
    exact q42
      hcompact hd hd0 hd1
  · intro K hK hconn d hd hdq n hn z hzK
    have hcompact : IsCompact K :=
      isCompact_iff_isClosed_bounded.mpr ⟨hK, hd.1⟩
    exact q33
      hcompact hconn hd hdq hn z hzK


end E1042P

namespace OMA1042Bridge

open Filter Polynomial Erdos1047
open scoped ENNReal Topology

theorem q121 {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, edist (z i) (z j)) ^ (1 / ((n.choose 2 : ℕ) : ℝ)) =
      ENNReal.ofReal (E1042P.q10 z) := by
  have hp : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, edist (z i) (z j) =
      ENNReal.ofReal (E1042P.q0 z) := by
    unfold E1042P.q0
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => norm_nonneg _)]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [edist_dist, dist_eq_norm]
  rw [hp, E1042P.q10, if_pos hn,
    ENNReal.ofReal_rpow_of_nonneg (E1042P.q11 z) (by positivity),
    one_div]
  rfl

theorem q119 {K : Set ℂ} (hK : Bornology.IsBounded K) (hne : K.Nonempty)
    {n : ℕ} (hn : 2 ≤ n) :
    Erdos1042.nthDiameter K n = ENNReal.ofReal (E1042P.q7 K n) := by
  unfold Erdos1042.nthDiameter
  simp_rw [q121 hn]
  apply le_antisymm
  · apply iSup₂_le
    intro z hz
    exact ENNReal.ofReal_le_ofReal (E1042P.q22 hK z hz)
  · set M := ⨆ z : Fin n → ℂ, ⨆ _ : ∀ i, z i ∈ K, ENNReal.ofReal (E1042P.q10 z)
    by_cases hM : M = ⊤
    · rw [hM]
      exact le_top
    have hle : ∀ z : Fin n → ℂ, (∀ i, z i ∈ K) → E1042P.q10 z ≤ M.toReal := by
      intro z hz
      have h1 : ENNReal.ofReal (E1042P.q10 z) ≤ M :=
        le_iSup₂ (f := fun z (_ : ∀ i, z i ∈ K) => ENNReal.ofReal (E1042P.q10 z)) z hz
      exact (ENNReal.ofReal_le_iff_le_toReal hM).1 h1
    obtain ⟨a, ha⟩ := hne
    have hS : E1042P.q7 K n ≤ M.toReal := by
      unfold E1042P.q7
      refine csSup_le ?_ ?_
      · exact ⟨E1042P.q10 (fun _ : Fin n => a), fun _ => a, fun _ => ha, rfl⟩
      · rintro r ⟨z, hz, rfl⟩
        exact hle z hz
    calc ENNReal.ofReal (E1042P.q7 K n) ≤ ENNReal.ofReal M.toReal :=
          ENNReal.ofReal_le_ofReal hS
      _ = M := ENNReal.ofReal_toReal hM

theorem q114 {K : Set ℂ} (hK : E1042P.q8 K 1)
    (hne : K.Nonempty) : Erdos1042.transfiniteDiameter K = 1 := by
  unfold Erdos1042.transfiniteDiameter
  have hev : (fun n => Erdos1042.nthDiameter K n) =ᶠ[atTop]
      (fun n => ENNReal.ofReal (E1042P.q7 K n)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact q119 hK.1 hne hn
  rw [Filter.limsup_congr hev]
  have ht : Tendsto (fun n => ENNReal.ofReal (E1042P.q7 K n)) atTop (𝓝 1) := by
    have := ENNReal.tendsto_ofReal hK.2
    rwa [ENNReal.ofReal_one] at this
  exact ht.limsup_eq

theorem q120 (s : Set ℂ) :
    Nat.card (ConnectedComponents s) = (componentsIn s).ncard := by
  rw [← Nat.card_coe_set_eq]
  let g : s → componentsIn s := fun x => ⟨connectedComponentIn s x, x, x.2, rfl⟩
  have hg : ∀ x y : s, g x = g y ↔ connectedComponent x = connectedComponent y := by
    intro x y
    constructor
    · intro h
      have h' : connectedComponentIn s x = connectedComponentIn s y := congrArg Subtype.val h
      rw [connectedComponentIn_eq_image x.2, connectedComponentIn_eq_image y.2] at h'
      exact Set.image_injective.2 Subtype.val_injective h'
    · intro h
      apply Subtype.ext
      show connectedComponentIn s x = connectedComponentIn s y
      rw [connectedComponentIn_eq_image x.2, connectedComponentIn_eq_image y.2]
      exact congrArg _ h
  let G : ConnectedComponents s → componentsIn s :=
    Quotient.lift g (fun a b hab => (hg a b).2 hab)
  apply Nat.card_eq_of_bijective G
  constructor
  · intro c d hcd
    induction c using Quotient.inductionOn
    induction d using Quotient.inductionOn
    exact Quotient.sound ((hg _ _).1 hcd)
  · rintro ⟨t, z, hz, rfl⟩
    exact ⟨Quotient.mk _ ⟨z, hz⟩, rfl⟩

theorem q115 {K : Set ℂ} {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, z i ∈ K) :
    Erdos1042.MonicWithRootsIn K n (E1042P.q1 z) := by
  have hmon := E1042P.q73 z
  refine ⟨hmon, ?_, ?_⟩
  · unfold E1042P.q1
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (z i))]
    simp
  · intro w hw
    rw [Polynomial.mem_roots hmon.ne_zero, Polynomial.IsRoot.def] at hw
    unfold E1042P.q1 at hw
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hw
    obtain ⟨i, _, hi⟩ := hw
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
    rw [hi]
    exact hz i

theorem bridge : type_of% @Erdos1042.erdos_1042.parts.i := by
  obtain ⟨⟨K, hKc, hKd, hKball, hKmany⟩, _, _⟩ := E1042P.erdos_1042
  have hne : K.Nonempty := by
    obtain ⟨n, _, _, z, hz, _⟩ := hKmany 1
    exact ⟨z ⟨0, by omega⟩, hz _⟩
  refine ⟨K, hKc, q114 hKd hne, ?_, ?_⟩
  · intro c hc
    exact hKball ⟨c, hc⟩
  · rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, _, z, hz, hcount⟩ := hKmany N
    refine ⟨n, hn, E1042P.q1 z, q115 z hz, ?_⟩
    unfold Erdos1042.numComponents
    rw [← q120]
    exact hcount

end OMA1042Bridge

theorem OMA.solution : type_of% @Erdos1042.erdos_1042.parts.i := OMA1042Bridge.bridge
