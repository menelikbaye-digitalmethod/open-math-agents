import OMAStatements.S_mo_235386

private abbrev X : Type := (ℕ × ℕ) →₀ ℝ

private noncomputable def φ₁ (r : ℝ) : ℝ := Real.sqrt |r|

private noncomputable def φ₂ (r : ℝ) : ℝ := |r|

private lemma φ₁_zero : φ₁ 0 = 0 := by simp [φ₁]

private lemma φ₁_nonneg (r : ℝ) : 0 ≤ φ₁ r := Real.sqrt_nonneg _

private lemma φ₁_eq_zero {r : ℝ} (h : φ₁ r = 0) : r = 0 := by
  have hsq : |r| = 0 := (Real.sqrt_eq_zero (abs_nonneg r)).mp h
  exact abs_eq_zero.mp hsq

private lemma φ₁_neg (r : ℝ) : φ₁ (-r) = φ₁ r := by simp [φ₁]

private lemma φ₁_tri (r s : ℝ) : φ₁ (r + s) ≤ φ₁ r + φ₁ s := by
  unfold φ₁
  have h1 : |r + s| ≤ |r| + |s| := abs_add_le r s
  have h2 : Real.sqrt |r + s| ≤ Real.sqrt (|r| + |s|) := Real.sqrt_le_sqrt h1
  have h3 : Real.sqrt (|r| + |s|) ≤ Real.sqrt |r| + Real.sqrt |s| := by
    rw [Real.sqrt_le_left (by positivity)]
    have ha := Real.sq_sqrt (abs_nonneg r)
    have hb := Real.sq_sqrt (abs_nonneg s)
    nlinarith [Real.sqrt_nonneg |r|, Real.sqrt_nonneg |s|]
  exact h2.trans h3

private lemma φ₁_mul (a b : ℝ) : φ₁ (a * b) = φ₁ a * φ₁ b := by
  simp [φ₁, abs_mul, Real.sqrt_mul (abs_nonneg a)]

private lemma φ₁_cont0 : Filter.Tendsto φ₁ (nhds (0 : ℝ)) (nhds 0) := by
  have h : Continuous φ₁ := continuous_abs.sqrt
  simpa [φ₁_zero] using (h.continuousAt (x := (0 : ℝ))).tendsto

private lemma φ₂_zero : φ₂ 0 = 0 := by simp [φ₂]
private lemma φ₂_nonneg (r : ℝ) : 0 ≤ φ₂ r := abs_nonneg r
private lemma φ₂_eq_zero {r : ℝ} (h : φ₂ r = 0) : r = 0 := abs_eq_zero.mp h
private lemma φ₂_neg (r : ℝ) : φ₂ (-r) = φ₂ r := abs_neg r
private lemma φ₂_tri (r s : ℝ) : φ₂ (r + s) ≤ φ₂ r + φ₂ s := abs_add_le r s
private lemma φ₂_mul (a b : ℝ) : φ₂ (a * b) = φ₂ a * φ₂ b := abs_mul a b
private lemma φ₂_cont0 : Filter.Tendsto φ₂ (nhds (0 : ℝ)) (nhds 0) := by
  have h : Continuous φ₂ := continuous_abs
  simpa [φ₂_zero] using (h.continuousAt (x := (0 : ℝ))).tendsto

private noncomputable def finsuppDist (φ : ℝ → ℝ) (x y : X) : ℝ :=
  (x - y).sum fun _ v => φ v

private lemma finsuppDist_nonneg {φ : ℝ → ℝ} (hnn : ∀ r, 0 ≤ φ r) (x y : X) :
    0 ≤ finsuppDist φ x y :=
  Finsupp.sum_nonneg fun _ _ => hnn _

private lemma finsuppDist_self {φ : ℝ → ℝ} (x : X) : finsuppDist φ x x = 0 := by
  simp [finsuppDist]

private lemma finsuppDist_comm {φ : ℝ → ℝ} (h0 : φ 0 = 0) (hneg : ∀ r, φ (-r) = φ r)
    (x y : X) : finsuppDist φ x y = finsuppDist φ y x := by
  unfold finsuppDist
  let s := (x - y).support ∪ (y - x).support
  rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun _ _ => h0),
    Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (fun _ _ => h0)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hsub : (y - x) p = -((x - y) p) := by simp
  rw [hsub, hneg]

private lemma finsuppDist_triangle {φ : ℝ → ℝ} (h0 : φ 0 = 0)
    (htri : ∀ r s, φ (r + s) ≤ φ r + φ s) (x y z : X) :
    finsuppDist φ x z ≤ finsuppDist φ x y + finsuppDist φ y z := by
  unfold finsuppDist
  let s := (x - z).support ∪ (x - y).support ∪ (y - z).support
  have hs1 : (x - z).support ⊆ s := Finset.subset_union_left.trans Finset.subset_union_left
  have hs2 : (x - y).support ⊆ s := Finset.subset_union_right.trans Finset.subset_union_left
  have hs3 : (y - z).support ⊆ s := Finset.subset_union_right
  rw [Finsupp.sum_of_support_subset _ hs1 _ (fun _ _ => h0),
    Finsupp.sum_of_support_subset _ hs2 _ (fun _ _ => h0),
    Finsupp.sum_of_support_subset _ hs3 _ (fun _ _ => h0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have hadd : (x - z) p = (x - y) p + (y - z) p := by simp
  rw [hadd]
  exact htri _ _

private lemma finsuppDist_eq_zero {φ : ℝ → ℝ} (hnn : ∀ r, 0 ≤ φ r)
    (heq0 : ∀ {r}, φ r = 0 → r = 0) {x y : X} (h : finsuppDist φ x y = 0) : x = y := by
  unfold finsuppDist at h
  rw [Finsupp.sum, Finset.sum_eq_zero_iff_of_nonneg (fun p _ => hnn _)] at h
  refine sub_eq_zero.mp (Finsupp.ext fun p => ?_)
  by_cases hp : p ∈ (x - y).support
  · exact heq0 (h p hp)
  · simpa [Finsupp.notMem_support_iff] using hp

private structure MetricBox where
  ms : MetricSpace X

private noncomputable def mkMetricBox (φ : ℝ → ℝ) (h0 : φ 0 = 0) (hnn : ∀ r, 0 ≤ φ r)
    (heq0 : ∀ {r}, φ r = 0 → r = 0) (hneg : ∀ r, φ (-r) = φ r)
    (htri : ∀ r s, φ (r + s) ≤ φ r + φ s) : MetricBox where
  ms :=
    { dist := finsuppDist φ
      dist_self := finsuppDist_self
      dist_comm := finsuppDist_comm h0 hneg
      dist_triangle := finsuppDist_triangle h0 htri
      eq_of_dist_eq_zero := finsuppDist_eq_zero hnn heq0 }

private lemma finsuppDist_add_le {φ : ℝ → ℝ} (h0 : φ 0 = 0)
    (htri : ∀ r s, φ (r + s) ≤ φ r + φ s) (x₁ x₂ y₁ y₂ : X) :
    finsuppDist φ (x₁ + y₁) (x₂ + y₂) ≤ finsuppDist φ x₁ x₂ + finsuppDist φ y₁ y₂ := by
  have hrew : ∀ a b : X, finsuppDist φ a b = finsuppDist φ (a - b) 0 := fun a b => by
    simp [finsuppDist]
  rw [hrew (x₁ + y₁) (x₂ + y₂), show x₁ + y₁ - (x₂ + y₂) = (x₁ - x₂) + (y₁ - y₂) by abel]
  have htri2 := finsuppDist_triangle h0 htri ((x₁ - x₂) + (y₁ - y₂)) (y₁ - y₂) 0
  have hdiff : ((x₁ - x₂) + (y₁ - y₂)) - (y₁ - y₂) = x₁ - x₂ := by abel
  have h1 : finsuppDist φ ((x₁ - x₂) + (y₁ - y₂)) (y₁ - y₂) = finsuppDist φ x₁ x₂ := by
    rw [hrew, hdiff, hrew x₁ x₂]
  have h2 : finsuppDist φ (y₁ - y₂) 0 = finsuppDist φ y₁ y₂ := (hrew y₁ y₂).symm
  linarith

private lemma finsuppDist_smul_zero {φ : ℝ → ℝ} (h0 : φ 0 = 0)
    (hmul : ∀ a b, φ (a * b) = φ a * φ b) (r : ℝ) (x : X) :
    finsuppDist φ (r • x) 0 = φ r * finsuppDist φ x 0 := by
  unfold finsuppDist
  simp only [sub_zero]
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (fun _ _ => h0),
    Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [Finsupp.coe_smul, hmul]

private lemma mkMetricBox_tvs (φ : ℝ → ℝ) (h0 : φ 0 = 0) (hnn : ∀ r, 0 ≤ φ r)
    (heq0 : ∀ {r}, φ r = 0 → r = 0) (hneg : ∀ r, φ (-r) = φ r)
    (htri : ∀ r s, φ (r + s) ≤ φ r + φ s) (hmul : ∀ a b, φ (a * b) = φ a * φ b)
    (hcont0 : Filter.Tendsto φ (nhds (0 : ℝ)) (nhds 0)) :
    let m : MetricSpace X := (mkMetricBox φ h0 hnn heq0 hneg htri).ms
    let τ : TopologicalSpace X := m.toUniformSpace.toTopologicalSpace
    @IsTopologicalAddGroup X τ _ ∧ @ContinuousAdd X τ _ ∧ @ContinuousSMul ℝ X _ _ τ := by
  intro m τ
  let : MetricSpace X := m
  have hadd : ContinuousAdd X := by
    refine ⟨Metric.continuous_iff.mpr fun p ε hε => ?_⟩
    refine ⟨ε / 2, half_pos hε, fun q hq => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hq
    have hq1 : finsuppDist φ q.1 p.1 < ε / 2 := hq.1
    have hq2 : finsuppDist φ q.2 p.2 < ε / 2 := hq.2
    change finsuppDist φ (q.1 + q.2) (p.1 + p.2) < ε
    exact (finsuppDist_add_le h0 htri q.1 p.1 q.2 p.2).trans_lt (by linarith)
  have hneg_cont : ContinuousNeg X := by
    refine ⟨Metric.continuous_iff.mpr fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩⟩
    change finsuppDist φ (-y) (-x) < ε
    have heq : finsuppDist φ (-y) (-x) = finsuppDist φ y x := by
      rw [finsuppDist_comm h0 hneg (-y) (-x)]
      simp [finsuppDist]
      congr 1
      abel
    rw [heq]
    exact hy
  have htag : IsTopologicalAddGroup X := ⟨⟩
  have hsmul : ContinuousSMul ℝ X := by
    refine ⟨Metric.continuous_iff.mpr fun p ε hε => ?_⟩
    rcases p with ⟨r₀, x₀⟩
    have hη : 0 < min 1 (ε / (2 * (finsuppDist φ x₀ 0 + 1))) :=
      lt_min one_pos (div_pos hε (by positivity [finsuppDist_nonneg hnn x₀ 0]))
    obtain ⟨δ₁, hδ₁, hφδ⟩ := Metric.tendsto_nhds_nhds.mp hcont0 _ hη
    let δ := min δ₁ (ε / (2 * (φ r₀ + 2)))
    have hδ : 0 < δ := lt_min hδ₁ (div_pos hε (by positivity [hnn r₀]))
    refine ⟨δ, hδ, fun q hq => ?_⟩
    rcases q with ⟨r, x⟩
    rw [Prod.dist_eq, max_lt_iff] at hq
    have hr_lt : dist r r₀ < δ₁ := lt_of_lt_of_le hq.1 (min_le_left _ _)
    have hx_dist : finsuppDist φ x x₀ < ε / (2 * (φ r₀ + 2)) :=
      lt_of_lt_of_le hq.2 (min_le_right _ _)
    have hdiff_dist : dist (r - r₀) 0 < δ₁ := by
      simpa [Real.dist_eq] using hr_lt
    have hφ_diff : φ (r - r₀) < min 1 (ε / (2 * (finsuppDist φ x₀ 0 + 1))) := by
      have := hφδ hdiff_dist
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hnn _)] at this
    have hφ_lt1 : φ (r - r₀) < 1 := lt_of_lt_of_le hφ_diff (min_le_left _ _)
    have hφ_lt2 : φ (r - r₀) < ε / (2 * (finsuppDist φ x₀ 0 + 1)) :=
      lt_of_lt_of_le hφ_diff (min_le_right _ _)
    have hφr_le : φ r ≤ φ r₀ + 1 := by
      have := htri r₀ (r - r₀)
      rw [add_sub_cancel] at this
      linarith
    change finsuppDist φ (r • x) (r₀ • x₀) < ε
    have htri_d : finsuppDist φ (r • x) (r₀ • x₀) ≤
        finsuppDist φ (r • x) (r • x₀) + finsuppDist φ (r • x₀) (r₀ • x₀) :=
      finsuppDist_triangle h0 htri _ _ _
    have h1_eq : finsuppDist φ (r • x) (r • x₀) = φ r * finsuppDist φ x x₀ := by
      have hrew : ∀ a b : X, finsuppDist φ a b = finsuppDist φ (a - b) 0 := fun a b => by
        simp [finsuppDist]
      rw [hrew, ← smul_sub, finsuppDist_smul_zero h0 hmul, ← hrew]
    have h2_eq : finsuppDist φ (r • x₀) (r₀ • x₀) = φ (r - r₀) * finsuppDist φ x₀ 0 := by
      have hrew : ∀ a b : X, finsuppDist φ a b = finsuppDist φ (a - b) 0 := fun a b => by
        simp [finsuppDist]
      rw [hrew, ← sub_smul, finsuppDist_smul_zero h0 hmul]
    have hd1 : finsuppDist φ (r • x) (r • x₀) < ε / 2 := by
      rw [h1_eq]
      have hle : φ r * finsuppDist φ x x₀ ≤ (φ r₀ + 1) * finsuppDist φ x x₀ :=
        mul_le_mul_of_nonneg_right hφr_le (finsuppDist_nonneg hnn x x₀)
      have hlt : (φ r₀ + 1) * finsuppDist φ x x₀ < (φ r₀ + 1) * (ε / (2 * (φ r₀ + 2))) :=
        mul_lt_mul_of_pos_left hx_dist (by positivity [hnn r₀])
      have hle2 : (φ r₀ + 1) * (ε / (2 * (φ r₀ + 2))) ≤ ε / 2 := by
        have hp : 0 < φ r₀ + 2 := by positivity [hnn r₀]
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [hε, hnn r₀]
      exact (hle.trans_lt hlt).trans_le hle2
    have hd2 : finsuppDist φ (r • x₀) (r₀ • x₀) < ε / 2 := by
      rw [h2_eq]
      have hdx0 : 0 ≤ finsuppDist φ x₀ 0 := finsuppDist_nonneg hnn x₀ 0
      rcases eq_or_lt_of_le hdx0 with h0x | hpx
      · rw [← h0x, mul_zero]
        exact half_pos hε
      · have hlt : φ (r - r₀) * finsuppDist φ x₀ 0 <
            (ε / (2 * (finsuppDist φ x₀ 0 + 1))) * finsuppDist φ x₀ 0 :=
          mul_lt_mul_of_pos_right hφ_lt2 hpx
        have hle2 : (ε / (2 * (finsuppDist φ x₀ 0 + 1))) * finsuppDist φ x₀ 0 ≤ ε / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith [hε]
        exact hlt.trans_le hle2
    linarith
  exact ⟨htag, hadd, hsmul⟩

private noncomputable def c (k : ℕ) : X :=
  ∑ i ∈ Finset.range ((k + 1) ^ 2), ((1 : ℝ) / ((k + 1 : ℝ) ^ 3)) • Finsupp.single (k, i) 1

private lemma c_apply (k j i : ℕ) :
    c k (j, i) = if j = k ∧ i < (k + 1) ^ 2 then (1 : ℝ) / ((k + 1 : ℝ) ^ 3) else 0 := by
  unfold c
  rw [Finsupp.finsetSum_apply]
  by_cases h : j = k ∧ i < (k + 1) ^ 2
  · rw [if_pos h]
    rcases h with ⟨rfl, hi⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · simp
    · intro a _ hai
      simp [hai]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hne : (k, a) ≠ (j, i) := by
      intro heq
      apply h
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨rfl, Finset.mem_range.mp ha⟩
    simp [hne]

private lemma finsuppDist_φ₁_single (p : ℕ × ℕ) (t : ℝ) :
    finsuppDist φ₁ (t • Finsupp.single p (1 : ℝ)) 0 = Real.sqrt |t| := by
  rw [finsuppDist_smul_zero φ₁_zero φ₁_mul]
  have h1 : finsuppDist φ₁ (Finsupp.single p (1 : ℝ)) 0 = 1 := by
    simp [finsuppDist, φ₁]
  rw [h1, mul_one, φ₁]

private lemma finsuppDist_φ₂_c (k : ℕ) :
    finsuppDist φ₂ (c k) 0 = 1 / ((k : ℝ) + 1) := by
  unfold finsuppDist
  simp only [sub_zero]
  have hsub : (c k).support ⊆ Finset.image (fun i => (k, i)) (Finset.range ((k + 1) ^ 2)) := by
    intro p hp
    rcases p with ⟨j, i⟩
    rw [Finsupp.mem_support_iff, c_apply] at hp
    split_ifs at hp with h
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr h.2, by rw [h.1]⟩
    · contradiction
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => φ₂_zero)]
  rw [Finset.sum_image (by intro a _ b _ hab; exact (Prod.mk.inj hab).2)]
  have hterm : ∀ i ∈ Finset.range ((k + 1) ^ 2),
      φ₂ (c k (k, i)) = (1 : ℝ) / ((k + 1 : ℝ) ^ 3) := by
    intro i hi
    rw [c_apply, if_pos ⟨rfl, Finset.mem_range.mp hi⟩]
    unfold φ₂
    rw [abs_of_nonneg (by positivity)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private lemma finsuppDist_ge_one_isClosed :
    let m := (mkMetricBox φ₁ φ₁_zero φ₁_nonneg φ₁_eq_zero φ₁_neg φ₁_tri).ms
    @IsClosed X m.toUniformSpace.toTopologicalSpace {z : X | 1 ≤ finsuppDist φ₁ z 0} := by
  intro m
  let : MetricSpace X := m
  exact isClosed_le continuous_const (continuous_dist.comp (continuous_id.prodMk continuous_const))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235386.main) := by
  intro hmain
  let b1 : MetricBox := mkMetricBox φ₁ φ₁_zero φ₁_nonneg φ₁_eq_zero φ₁_neg φ₁_tri
  let b2 : MetricBox := mkMetricBox φ₂ φ₂_zero φ₂_nonneg φ₂_eq_zero φ₂_neg φ₂_tri
  let τ₁ : TopologicalSpace X := b1.ms.toUniformSpace.toTopologicalSpace
  let τ₂ : TopologicalSpace X := b2.ms.toUniformSpace.toTopologicalSpace
  have ht2₁ : @T2Space X τ₁ := by
    let : MetricSpace X := b1.ms
    exact inferInstance
  have ht2₂ : @T2Space X τ₂ := by
    let : MetricSpace X := b2.ms
    exact inferInstance
  have htvs₁ := mkMetricBox_tvs φ₁ φ₁_zero φ₁_nonneg φ₁_eq_zero φ₁_neg φ₁_tri φ₁_mul φ₁_cont0
  have htvs₂ := mkMetricBox_tvs φ₂ φ₂_zero φ₂_nonneg φ₂_eq_zero φ₂_neg φ₂_tri φ₂_mul φ₂_cont0
  have hid_cont : @Continuous X X τ₁ τ₂ id := by
    rw [@continuous_iff_continuousAt X X τ₁ τ₂ id]
    intro x₀
    rw [@Metric.continuousAt_iff X X b1.ms.toPseudoMetricSpace b2.ms.toPseudoMetricSpace id x₀]
    intro ε hε
    let δ := min ε 1
    refine ⟨δ, lt_min hε one_pos, fun x hx => ?_⟩
    change finsuppDist φ₁ x x₀ < δ at hx
    change finsuppDist φ₂ x x₀ < ε
    have hle1 : finsuppDist φ₁ x x₀ ≤ 1 := hx.le.trans (min_le_right _ _)
    have hle_ε : finsuppDist φ₁ x x₀ < ε := lt_of_lt_of_le hx (min_le_left _ _)
    have hcomp : finsuppDist φ₂ x x₀ ≤ finsuppDist φ₁ x x₀ := by
      unfold finsuppDist
      rw [Finsupp.sum, Finsupp.sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hsqrt_le : φ₁ ((x - x₀) p) ≤ 1 := by
        have hsingle : φ₁ ((x - x₀) p) ≤ ∑ q ∈ (x - x₀).support, φ₁ ((x - x₀) q) :=
          Finset.single_le_sum (fun q _ => φ₁_nonneg _) hp
        exact hsingle.trans hle1
      unfold φ₁ at hsqrt_le
      unfold φ₁ φ₂
      have hsq : |(x - x₀) p| = (Real.sqrt |(x - x₀) p|) ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
      nth_rw 1 [hsq]
      nlinarith [Real.sqrt_nonneg |(x - x₀) p|]
    exact hcomp.trans_lt hle_ε
  have hdual : ∀ f : X →ₗ[ℝ] ℝ, @Continuous X ℝ τ₁ _ f ↔ @Continuous X ℝ τ₂ _ f := by
    intro f
    constructor
    · intro hf
      have h0 : @ContinuousAt X ℝ τ₁ _ f 0 :=
        @Continuous.continuousAt X ℝ τ₁ _ f 0 hf
      obtain ⟨δ, hδ, hδ_ball⟩ :=
        (@Metric.continuousAt_iff X ℝ b1.ms.toPseudoMetricSpace _ f 0).mp h0 1 one_pos
      have hbound : ∀ p : ℕ × ℕ, |f (Finsupp.single p 1)| ≤ 4 / δ ^ 2 := by
        intro p
        let t : ℝ := (δ / 2) ^ 2
        have ht_pos : 0 < t := by positivity
        have hmem : @dist X b1.ms.toPseudoMetricSpace.toDist (t • Finsupp.single p (1 : ℝ)) 0 < δ := by
          change finsuppDist φ₁ (t • Finsupp.single p (1 : ℝ)) 0 < δ
          rw [finsuppDist_φ₁_single, abs_of_pos ht_pos, Real.sqrt_sq (by positivity)]
          linarith
        have hlt1 : |f (t • Finsupp.single p (1 : ℝ))| < 1 := by
          simpa [Real.dist_eq] using hδ_ball hmem
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos ht_pos] at hlt1
        rw [le_div_iff₀ (sq_pos_of_pos hδ)]
        have h4 : 4 * t = δ ^ 2 := by dsimp [t]; ring
        nlinarith
      let M : ℝ := 4 / δ ^ 2
      have hM : 0 ≤ M := by positivity
      have hcont2 : @Continuous X ℝ τ₂ _ f := by
        let : MetricSpace X := b2.ms
        refine Metric.continuous_iff.mpr fun x₀ ε hε => ?_
        refine ⟨ε / (M + 1), div_pos hε (by positivity), fun x hx => ?_⟩
        change finsuppDist φ₂ x x₀ < ε / (M + 1) at hx
        have hfx : f x - f x₀ =
            ∑ p ∈ (x - x₀).support, (x - x₀) p * f (Finsupp.single p 1) := by
          rw [← map_sub]
          conv_lhs => rw [← Finsupp.sum_single (x - x₀)]
          rw [Finsupp.sum, map_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
        have habs : |f x - f x₀| ≤ M * finsuppDist φ₂ x x₀ := by
          rw [hfx]
          calc |∑ p ∈ (x - x₀).support, (x - x₀) p * f (Finsupp.single p 1)|
              ≤ ∑ p ∈ (x - x₀).support, |(x - x₀) p * f (Finsupp.single p 1)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ p ∈ (x - x₀).support, |(x - x₀) p| * M := by
                refine Finset.sum_le_sum fun p _ => ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hbound p) (abs_nonneg _)
            _ = M * finsuppDist φ₂ x x₀ := by
                rw [← Finset.sum_mul, mul_comm]
                rfl
        rw [Real.dist_eq]
        calc |f x - f x₀|
            ≤ M * finsuppDist φ₂ x x₀ := habs
          _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hx.le hM
          _ < ε := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
              nlinarith
      exact hcont2
    · intro hf
      refine (@continuous_def X ℝ τ₁ _).mpr fun U hU => ?_
      exact (@Continuous.isOpen_preimage X X τ₁ τ₂ id hid_cont) (f ⁻¹' U)
        ((@Continuous.isOpen_preimage X ℝ τ₂ _ f hf) U hU)
  let C : Set X := @closure X τ₁ (convexHull ℝ (Set.range c))
  have hC_conv : Convex ℝ C := by
    let : TopologicalSpace X := τ₁
    have : IsTopologicalAddGroup X := htvs₁.1
    have : ContinuousAdd X := htvs₁.2.1
    have : ContinuousSMul ℝ X := htvs₁.2.2
    exact (convex_convexHull ℝ (Set.range c)).closure
  have hC_closed1 : @IsClosed X τ₁ C := by
    let : TopologicalSpace X := τ₁
    exact isClosed_closure
  have h_iff := hmain X τ₁ τ₂ ht2₁ ht2₂ htvs₁.1 htvs₁.2.2 htvs₂.1 htvs₂.2.2 hdual C hC_conv
  have hC_closed2 : @IsClosed X τ₂ C := h_iff.mp hC_closed1
  have hdist_ge_one : ∀ z ∈ convexHull ℝ (Set.range c), 1 ≤ finsuppDist φ₁ z 0 := by
    intro z hz
    obtain ⟨ι, _, w, y, hw0, hw1, hy, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hz
    let k_of : ι → ℕ := fun i => Classical.choose (hy i)
    have hk_of : ∀ i, c (k_of i) = y i := fun i => Classical.choose_spec (hy i)
    let K : Finset ℕ := Finset.univ.image k_of
    let W : ℕ → ℝ := fun k => ∑ i ∈ Finset.univ.filter (fun i => k_of i = k), w i
    have hW0 : ∀ k, 0 ≤ W k := fun k => Finset.sum_nonneg fun i _ => hw0 i
    have hW1 : ∑ k ∈ K, W k = 1 := by
      rw [← hw1]
      exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := K) (g := k_of)
        (fun i _ => Finset.mem_image_of_mem k_of (Finset.mem_univ i)) w
    have hz_eq : ∑ i, w i • y i = ∑ k ∈ K, W k • c k := by
      have h1 : ∑ i, w i • y i = ∑ i, w i • c (k_of i) :=
        Finset.sum_congr rfl fun i _ => by rw [hk_of]
      rw [h1]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := K) (g := k_of)
        (fun i _ => Finset.mem_image_of_mem k_of (Finset.mem_univ i)) (fun i => w i • c (k_of i))
      rw [← hfib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 : ∑ i ∈ Finset.univ.filter (fun i => k_of i = k), w i • c (k_of i) =
          ∑ i ∈ Finset.univ.filter (fun i => k_of i = k), w i • c k :=
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      rw [h2, ← Finset.sum_smul]
    rw [hz_eq]
    let S : Finset (ℕ × ℕ) :=
      K.biUnion fun k => (Finset.range ((k + 1) ^ 2)).image fun i => (k, i)
    have hsup : (∑ k ∈ K, W k • c k).support ⊆ S := by
      intro p hp
      rcases p with ⟨j, i⟩
      rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hp
      by_contra hnot
      apply hp
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, c_apply]
      split_ifs with hji
      · exfalso
        apply hnot
        exact Finset.mem_biUnion.mpr ⟨k, hk,
          Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hji.2, by rw [hji.1]⟩⟩
      · ring
    have hval : ∀ k ∈ K, ∀ i ∈ Finset.range ((k + 1) ^ 2),
        (∑ k' ∈ K, W k' • c k') (k, i) = W k / ((k + 1 : ℝ) ^ 3) := by
      intro k hk i hi
      rw [Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single_of_mem k hk]
      · simp [c_apply, Finset.mem_range.mp hi]
        ring
      · intro k' _ hk'k
        simp [c_apply, hk'k.symm]
    unfold finsuppDist
    simp only [sub_zero]
    rw [Finsupp.sum_of_support_subset _ hsup _ (fun _ _ => φ₁_zero)]
    have hdisj : Set.PairwiseDisjoint (↑K : Set ℕ)
        fun k => (Finset.range ((k + 1) ^ 2)).image fun i => (k, i) := by
      intro k₁ _ k₂ _ hk12
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨i₂, _, heq⟩
      exact hk12 (Prod.mk.inj heq).1.symm
    rw [Finset.sum_biUnion hdisj]
    have hsum_eq : ∑ k ∈ K, ∑ x ∈ (Finset.range ((k + 1) ^ 2)).image fun i => (k, i),
          φ₁ ((∑ k' ∈ K, W k' • c k') x) =
        ∑ k ∈ K, ∑ i ∈ Finset.range ((k + 1) ^ 2),
          φ₁ ((∑ k' ∈ K, W k' • c k') (k, i)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      exact Finset.sum_image fun a _ b _ hab => (Prod.mk.inj hab).2
    rw [hsum_eq]
    calc (1 : ℝ) = ∑ k ∈ K, W k := hW1.symm
      _ ≤ ∑ k ∈ K, ∑ i ∈ Finset.range ((k + 1) ^ 2),
            φ₁ ((∑ k' ∈ K, W k' • c k') (k, i)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hterm : ∀ i ∈ Finset.range ((k + 1) ^ 2),
              φ₁ ((∑ k' ∈ K, W k' • c k') (k, i)) =
                Real.sqrt (W k) / ((k + 1 : ℝ) * Real.sqrt ((k : ℝ) + 1)) := by
            intro i hi
            rw [hval k hk i hi]
            unfold φ₁
            have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            rw [abs_of_nonneg (div_nonneg (hW0 k) (by positivity)),
              Real.sqrt_div (hW0 k), show ((k + 1 : ℝ) ^ 3) = (k + 1) ^ 2 * (k + 1) by ring,
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hkpos.le]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hWle1 : W k ≤ 1 := by
            rw [← hW1]
            exact Finset.single_le_sum (fun j _ => hW0 j) hk
          have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hsqk : 1 ≤ Real.sqrt ((k : ℝ) + 1) := by
            nth_rw 1 [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt (by linarith)
          have hsqW : W k ≤ Real.sqrt (W k) := by
            have h := Real.le_sqrt_of_sq_le (show (W k) ^ 2 ≤ W k by nlinarith [hW0 k])
            exact h
          have hcalc : (((k + 1) ^ 2 : ℕ) : ℝ) *
              (Real.sqrt (W k) / ((k + 1 : ℝ) * Real.sqrt ((k : ℝ) + 1))) =
                Real.sqrt ((k : ℝ) + 1) * Real.sqrt (W k) := by
            push_cast
            have hsr : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hkpos).ne'
            have hsr2 : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 :=
              Real.mul_self_sqrt hkpos.le
            field_simp
            nlinarith
          rw [hcalc]
          calc W k ≤ 1 * Real.sqrt (W k) := by linarith
            _ ≤ Real.sqrt ((k : ℝ) + 1) * Real.sqrt (W k) :=
                mul_le_mul_of_nonneg_right hsqk (Real.sqrt_nonneg _)
  have h0_not_mem : (0 : X) ∉ C := by
    intro h0C
    let S_closed : Set X := {z : X | 1 ≤ finsuppDist φ₁ z 0}
    have hS_closed : @IsClosed X τ₁ S_closed := finsuppDist_ge_one_isClosed
    have hC_sub : C ⊆ S_closed := by
      let : TopologicalSpace X := τ₁
      exact closure_minimal hdist_ge_one hS_closed
    have h1 : (1 : ℝ) ≤ finsuppDist φ₁ 0 0 := hC_sub h0C
    rw [finsuppDist_self] at h1
    linarith
  have hc_tendsto : Filter.Tendsto c Filter.atTop (@nhds X τ₂ 0) := by
    let : MetricSpace X := b2.ms
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K, fun k hk => ?_⟩
    change finsuppDist φ₂ (c k) 0 < ε
    rw [finsuppDist_φ₂_c]
    have hKpos : (0 : ℝ) < (K : ℝ) := lt_trans (one_div_pos.mpr hε) hK
    have hk_r : (K : ℝ) < (k : ℝ) + 1 := by
      have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    calc (1 : ℝ) / ((k : ℝ) + 1) < 1 / (K : ℝ) :=
          one_div_lt_one_div_of_lt hKpos hk_r
      _ < ε := (div_lt_iff₀ hKpos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hK)
  have h0_mem : (0 : X) ∈ C := by
    let : TopologicalSpace X := τ₂
    refine hC_closed2.mem_of_tendsto hc_tendsto (Filter.Eventually.of_forall fun k => ?_)
    let : TopologicalSpace X := τ₁
    exact subset_closure (subset_convexHull ℝ (Set.range c) ⟨k, rfl⟩)
  exact h0_not_mem h0_mem
