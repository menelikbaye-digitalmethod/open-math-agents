import OMAStatements.S_mo_371502

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Mo371502Disproof

open OMA.S_mo_371502

/-! ### Step 1: A null dense `G_δ` subset `A ⊆ (0, 1)` -/

private noncomputable def q : ℕ → ℝ :=
  fun j => ((exists_surjective_nat ℚ).choose j : ℝ)

private lemma exists_q_eq (r : ℚ) : ∃ j : ℕ, q j = (r : ℝ) := by
  obtain ⟨j, hj⟩ := (exists_surjective_nat ℚ).choose_spec r
  exact ⟨j, by simp [q, hj]⟩

private noncomputable def V' (m : ℕ) : Set ℝ :=
  ⋃ j : ℕ, Set.Ioo (q j - (1 / 4 : ℝ) ^ (m + j + 2)) (q j + (1 / 4 : ℝ) ^ (m + j + 2))

private noncomputable def V (m : ℕ) : Set ℝ :=
  Set.Ioo (0 : ℝ) 1 ∩ V' m

private noncomputable def A : Set ℝ :=
  ⋂ m : ℕ, V m

private lemma isOpen_V' (m : ℕ) : IsOpen (V' m) :=
  isOpen_iUnion fun _ => isOpen_Ioo

private lemma isOpen_V (m : ℕ) : IsOpen (V m) :=
  isOpen_Ioo.inter (isOpen_V' m)

private lemma measurableSet_V (m : ℕ) : MeasurableSet (V m) :=
  (isOpen_V m).measurableSet

private lemma dense_V' (m : ℕ) : Dense (V' m) := by
  refine Rat.denseRange_cast.mono ?_
  rintro _ ⟨r, rfl⟩
  obtain ⟨j, hj⟩ := exists_q_eq r
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ (m + j + 2) := by positivity
  rw [hj]
  constructor <;> linarith

private lemma ofReal_quarter : ENNReal.ofReal (1 / 4 : ℝ) = (1 / 4 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
  norm_num

private lemma inv_one_sub_quarter : (1 - (1 / 4 : ℝ≥0∞))⁻¹ = 4 / 3 := by
  have hsub : (1 : ℝ≥0∞) - 1 / 4 = 3 / 4 := by
    rw [← ofReal_quarter, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [hsub, ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]

private lemma volume_V_le (m : ℕ) : volume (V m) ≤ (1 / 4 : ℝ≥0∞) ^ m := by
  have h1 : volume (V m) ≤ volume (V' m) := measure_mono Set.inter_subset_right
  have h2 : volume (V' m) ≤ ∑' j : ℕ,
      volume (Set.Ioo (q j - (1 / 4 : ℝ) ^ (m + j + 2)) (q j + (1 / 4 : ℝ) ^ (m + j + 2))) :=
    measure_iUnion_le _
  have hterm : ∀ j : ℕ,
      volume (Set.Ioo (q j - (1 / 4 : ℝ) ^ (m + j + 2)) (q j + (1 / 4 : ℝ) ^ (m + j + 2))) =
        (2 * (1 / 4 : ℝ≥0∞) ^ (m + 2)) * (1 / 4 : ℝ≥0∞) ^ j := by
    intro j
    rw [Real.volume_Ioo]
    have hsub : q j + (1 / 4 : ℝ) ^ (m + j + 2) - (q j - (1 / 4 : ℝ) ^ (m + j + 2)) =
        2 * (1 / 4 : ℝ) ^ (m + j + 2) := by ring
    rw [hsub, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), ofReal_quarter]
    have h2eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    rw [h2eq]
    have hexp : m + j + 2 = (m + 2) + j := by omega
    rw [hexp, pow_add, mul_assoc]
  calc
    volume (V m) ≤ ∑' j : ℕ,
        volume (Set.Ioo (q j - (1 / 4 : ℝ) ^ (m + j + 2)) (q j + (1 / 4 : ℝ) ^ (m + j + 2))) :=
      h1.trans h2
    _ = ∑' j : ℕ, (2 * (1 / 4 : ℝ≥0∞) ^ (m + 2)) * (1 / 4 : ℝ≥0∞) ^ j := by
      congr 1; ext j; exact hterm j
    _ = (2 * (1 / 4 : ℝ≥0∞) ^ (m + 2)) * ∑' j : ℕ, (1 / 4 : ℝ≥0∞) ^ j :=
      ENNReal.tsum_mul_left
    _ = (2 * (1 / 4 : ℝ≥0∞) ^ (m + 2)) * (1 - (1 / 4 : ℝ≥0∞))⁻¹ := by
      rw [ENNReal.tsum_geometric]
    _ = (1 / 4 : ℝ≥0∞) ^ m * (2 * (1 / 4 : ℝ≥0∞) ^ 2 * (1 - (1 / 4 : ℝ≥0∞))⁻¹) := by
      rw [pow_add]; ring
    _ ≤ (1 / 4 : ℝ≥0∞) ^ m * 1 := by
      gcongr
      rw [inv_one_sub_quarter, ← ENNReal.ofReal_ofNat 2, ← ofReal_quarter,
        ← ENNReal.ofReal_pow (by norm_num),
        show (4 / 3 : ℝ≥0∞) = ENNReal.ofReal (4 / 3 : ℝ) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    _ = (1 / 4 : ℝ≥0∞) ^ m := mul_one _

private lemma A_subset_Ioo : A ⊆ Set.Ioo (0 : ℝ) 1 :=
  (Set.iInter_subset V 0).trans Set.inter_subset_left

private lemma volume_A : volume A = 0 := by
  have hle : volume A ≤ 0 := by
    refine ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ≥0∞)) ?_) ?_
    · rw [show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) from ofReal_quarter.symm]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
    · exact Eventually.of_forall fun m =>
        (measure_mono (Set.iInter_subset V m)).trans (volume_V_le m)
  exact nonpos_iff_eq_zero.mp hle

/-! ### Step 2: Countable dense sequence `x` in `(0, 1) \ A` -/

private lemma nonempty_Ioo_diff_A {u v : ℝ} (huv : u < v) : (Set.Ioo u v \ A).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
  have hle : volume (Set.Ioo u v) ≤ volume A := measure_mono hne
  rw [volume_A, Real.volume_Ioo] at hle
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (v - u) :=
    ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
  exact not_lt_of_ge hle hpos

private noncomputable def enumRatPair : ℕ → ℚ × ℚ :=
  (exists_surjective_nat (ℚ × ℚ)).choose

private noncomputable def x (n : ℕ) : ℝ :=
  if h : (0 : ℝ) ≤ (enumRatPair n).1 ∧ ((enumRatPair n).1 : ℝ) < (enumRatPair n).2 ∧
      ((enumRatPair n).2 : ℝ) ≤ 1 then
    (nonempty_Ioo_diff_A h.2.1).choose
  else
    (nonempty_Ioo_diff_A (by norm_num : (0 : ℝ) < 1)).choose

private lemma x_mem_Ioo_diff_A (n : ℕ) : x n ∈ Set.Ioo (0 : ℝ) 1 \ A := by
  unfold x
  split_ifs with h
  · have hmem := (nonempty_Ioo_diff_A h.2.1).choose_spec
    exact ⟨⟨lt_of_le_of_lt h.1 hmem.1.1, lt_of_lt_of_le hmem.1.2 h.2.2⟩, hmem.2⟩
  · exact (nonempty_Ioo_diff_A (by norm_num : (0 : ℝ) < 1)).choose_spec

private lemma x_mem_Ioo (n : ℕ) : x n ∈ Set.Ioo (0 : ℝ) 1 :=
  (x_mem_Ioo_diff_A n).1

private lemma x_not_mem_A (n : ℕ) : x n ∉ A :=
  (x_mem_Ioo_diff_A n).2

private lemma exists_x_mem_Ioo {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ n : ℕ, x n ∈ Set.Ioo u v := by
  obtain ⟨r₁, hur₁, hr₁v⟩ := exists_rat_btwn huv
  obtain ⟨r₂, hr₁r₂, hr₂v⟩ := exists_rat_btwn hr₁v
  obtain ⟨n, hn⟩ := (exists_surjective_nat (ℚ × ℚ)).choose_spec (r₁, r₂)
  have hn' : enumRatPair n = (r₁, r₂) := hn
  refine ⟨n, ?_⟩
  have hcond : (0 : ℝ) ≤ (enumRatPair n).1 ∧ ((enumRatPair n).1 : ℝ) < (enumRatPair n).2 ∧
      ((enumRatPair n).2 : ℝ) ≤ 1 := by
    rw [hn']
    exact ⟨by linarith, hr₁r₂, by linarith⟩
  have hx : x n = (nonempty_Ioo_diff_A hcond.2.1).choose := dif_pos hcond
  rw [hx]
  have hmem := (nonempty_Ioo_diff_A hcond.2.1).choose_spec.1
  have h1 : (r₁ : ℝ) = ((enumRatPair n).1 : ℝ) := by rw [hn']
  have h2 : ((enumRatPair n).2 : ℝ) = (r₂ : ℝ) := by rw [hn']
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private noncomputable def D : Set ℝ := Set.range x

private lemma countable_D : D.Countable := Set.countable_range x

private lemma volume_D : volume D = 0 := countable_D.measure_zero volume

private lemma measurableSet_D : MeasurableSet D := countable_D.measurableSet

/-! ### Step 3: Dyadic annuli `Ann n k` and local density-1 sets `S n` -/

private lemma exists_dyadic_band {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) ≤ t ∧ t < (1 / 2 : ℝ) ^ k := by
  classical
  have htend : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ m ≤ t := by
    have hev := htend.eventually (Iio_mem_nhds ht0)
    obtain ⟨m, hm⟩ := hev.exists
    exact ⟨m, le_of_lt hm⟩
  let m := Nat.find hex
  have hm_spec : (1 / 2 : ℝ) ^ m ≤ t := Nat.find_spec hex
  have hm_ne : m ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hm_spec
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  refine ⟨k, ?_, ?_⟩
  · rw [hk] at hm_spec
    exact hm_spec
  · have hlt : k < m := by omega
    exact not_le.mp (Nat.find_min hex hlt)

private noncomputable def Ann (n k : ℕ) : Set ℝ :=
  {y ∈ Set.Ioo (0 : ℝ) 1 | (1 / 2 : ℝ) ^ (k + 1) ≤ |y - x n| ∧ |y - x n| < (1 / 2 : ℝ) ^ k}

private lemma measurableSet_Ann (n k : ℕ) : MeasurableSet (Ann n k) := by
  have hcont : Continuous (fun y : ℝ => |y - x n|) :=
    continuous_abs.comp (continuous_id.sub continuous_const)
  have h1 : MeasurableSet {y : ℝ | (1 / 2 : ℝ) ^ (k + 1) ≤ |y - x n|} :=
    measurableSet_le measurable_const hcont.measurable
  have h2 : MeasurableSet {y : ℝ | |y - x n| < (1 / 2 : ℝ) ^ k} :=
    measurableSet_lt hcont.measurable measurable_const
  exact measurableSet_Ioo.inter (h1.inter h2)

private noncomputable def S (n : ℕ) : Set ℝ :=
  {x n} ∪ ⋃ k : ℕ, (Ann n k \ V k)

private lemma measurableSet_S (n : ℕ) : MeasurableSet (S n) :=
  (measurableSet_singleton _).union
    (MeasurableSet.iUnion fun k => (measurableSet_Ann n k).diff (measurableSet_V k))

private lemma density_bound_diff_S {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hsub : Set.Icc (x n - ε) (x n + ε) ⊆ Set.Ioo (0 : ℝ) 1) :
    (volume (Set.Icc (x n - ε) (x n + ε) \ S n)).toReal / (2 * ε) ≤ (8 / 3 : ℝ) * ε := by
  have hε1 : ε < 1 := by
    have hL := hsub (Set.left_mem_Icc.mpr (by linarith : x n - ε ≤ x n + ε))
    have hR := hsub (Set.right_mem_Icc.mpr (by linarith : x n - ε ≤ x n + ε))
    linarith [hL.1, hR.2]
  obtain ⟨k₀, hk₀_le, hk₀_lt⟩ := exists_dyadic_band hε hε1
  have hcov : Set.Icc (x n - ε) (x n + ε) \ S n ⊆ ⋃ j : ℕ, V (k₀ + j) := by
    intro y hy
    rcases hy with ⟨hyIcc, hyS⟩
    have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 := hsub hyIcc
    have hyne : y ≠ x n := by
      intro hEq
      exact hyS (Or.inl hEq)
    have hdist0 : 0 < |y - x n| := abs_pos.mpr (sub_ne_zero.mpr hyne)
    have hdistε : |y - x n| ≤ ε := abs_sub_le_iff.mpr ⟨by linarith [hyIcc.2], by linarith [hyIcc.1]⟩
    have hdist1 : |y - x n| < 1 := lt_of_le_of_lt hdistε hε1
    obtain ⟨k, hk_le, hk_lt⟩ := exists_dyadic_band hdist0 hdist1
    have hyAnn : y ∈ Ann n k := ⟨hyIoo, hk_le, hk_lt⟩
    have hyV : y ∈ V k := by
      by_contra hnotV
      exact hyS (Or.inr (Set.mem_iUnion.mpr ⟨k, hyAnn, hnotV⟩))
    have hk_ge : k₀ ≤ k := by
      by_contra hlt
      push Not at hlt
      have hk1 : k + 1 ≤ k₀ := hlt
      have hpow : (1 / 2 : ℝ) ^ k₀ ≤ (1 / 2 : ℝ) ^ (k + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
      linarith
    refine Set.mem_iUnion.mpr ⟨k - k₀, ?_⟩
    rwa [Nat.add_sub_cancel' hk_ge]
  have hvol_le : volume (Set.Icc (x n - ε) (x n + ε) \ S n) ≤
      (4 / 3 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) ^ k₀ := by
    calc
      volume (Set.Icc (x n - ε) (x n + ε) \ S n) ≤ volume (⋃ j : ℕ, V (k₀ + j)) :=
        measure_mono hcov
      _ ≤ ∑' j : ℕ, volume (V (k₀ + j)) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, (1 / 4 : ℝ≥0∞) ^ (k₀ + j) := ENNReal.tsum_le_tsum fun j => volume_V_le (k₀ + j)
      _ = ∑' j : ℕ, (1 / 4 : ℝ≥0∞) ^ k₀ * (1 / 4 : ℝ≥0∞) ^ j := by
        congr 1; ext j; rw [pow_add]
      _ = (1 / 4 : ℝ≥0∞) ^ k₀ * ∑' j : ℕ, (1 / 4 : ℝ≥0∞) ^ j := ENNReal.tsum_mul_left
      _ = (1 / 4 : ℝ≥0∞) ^ k₀ * (1 - (1 / 4 : ℝ≥0∞))⁻¹ := by rw [ENNReal.tsum_geometric]
      _ = (4 / 3 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) ^ k₀ := by
        rw [inv_one_sub_quarter, mul_comm]
  have hfourthirds : (4 / 3 : ℝ≥0∞) = ENNReal.ofReal (4 / 3 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hvol_ofReal : (4 / 3 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) ^ k₀ =
      ENNReal.ofReal ((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ k₀) := by
    rw [hfourthirds, ← ofReal_quarter, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
  rw [hvol_ofReal] at hvol_le
  have htoReal : (volume (Set.Icc (x n - ε) (x n + ε) \ S n)).toReal ≤
      (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ k₀ := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hpow_le : (1 / 4 : ℝ) ^ k₀ ≤ 4 * ε ^ 2 := by
    have hsq : ((1 / 2 : ℝ) ^ (k₀ + 1)) ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (by positivity) hk₀_le 2
    have heq : (1 / 4 : ℝ) ^ k₀ = 4 * ((1 / 2 : ℝ) ^ (k₀ + 1)) ^ 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
      have h2 : (1 / 2 : ℝ) ^ ((k₀ + 1) * 2) = (1 / 2 : ℝ) ^ (2 * k₀) * (1 / 2 : ℝ) ^ 2 := by
        rw [← pow_add]
        congr 1
        omega
      rw [h2]
      ring
    linarith
  have hnum : (volume (Set.Icc (x n - ε) (x n + ε) \ S n)).toReal ≤ (16 / 3 : ℝ) * ε ^ 2 := by
    linarith
  rw [div_le_iff₀ (by positivity : 0 < 2 * ε)]
  nlinarith

private lemma exists_open_nhd_disjoint_S {a : ℝ} (ha : a ∈ A) (n : ℕ) :
    ∃ W : Set ℝ, IsOpen W ∧ a ∈ W ∧ W ⊆ Set.Ioo (0 : ℝ) 1 ∧ Disjoint W (S n) := by
  have hne : a ≠ x n := fun hEq => x_not_mem_A n (hEq ▸ ha)
  set r : ℝ := |a - x n| / 2
  have hr : 0 < r := by
    dsimp [r]
    exact half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have htend : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨K, hK⟩ := (htend.eventually (Iio_mem_nhds hr)).exists
  refine ⟨Set.Ioo (a - r) (a + r) ∩ Set.Ioo (0 : ℝ) 1 ∩ ⋂ k ∈ Finset.range K, V k,
    ?_, ?_, ?_, ?_⟩
  · exact (isOpen_Ioo.inter isOpen_Ioo).inter
      (isOpen_biInter_finset fun k _ => isOpen_V k)
  · refine ⟨⟨⟨by linarith, by linarith⟩, A_subset_Ioo ha⟩, ?_⟩
    exact Set.mem_iInter₂.mpr fun k _ => Set.mem_iInter.mp ha k
  · exact Set.inter_subset_left.trans Set.inter_subset_right
  · rw [Set.disjoint_left]
    intro y hyW hyS
    have hyIoo : y ∈ Set.Ioo (a - r) (a + r) := hyW.1.1
    have hya : |y - a| < r := abs_sub_lt_iff.mpr ⟨by linarith [hyIoo.2], by linarith [hyIoo.1]⟩
    have hyx : r < |y - x n| := by
      have htri : |a - x n| ≤ |a - y| + |y - x n| := abs_sub_le a y (x n)
      rw [abs_sub_comm a y] at htri
      have h2r : |a - x n| = 2 * r := by dsimp [r]; ring
      linarith
    rcases hyS with hyEq | hyU
    · rw [Set.mem_singleton_iff] at hyEq
      rw [hyEq, sub_self, abs_zero] at hyx
      linarith
    · rcases Set.mem_iUnion.mp hyU with ⟨k, hyAnn, hyNotV⟩
      by_cases hk : k < K
      · exact hyNotV (Set.mem_iInter₂.mp hyW.2 k (Finset.mem_range.mpr hk))
      · push Not at hk
        have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ K :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        have hdist : |y - x n| < (1 / 2 : ℝ) ^ k := hyAnn.2.2
        linarith

/-! ### Step 4: Decreasing Borel density neighborhoods `B n` of `A` -/

private noncomputable def E (n : ℕ) : Set ℝ :=
  Set.Ioo (0 : ℝ) 1 \ (S n ∪ D)

private noncomputable def B (n : ℕ) : Set ℝ :=
  ⋂ j ∈ Finset.range (n + 1), E j

private lemma measurableSet_E (n : ℕ) : MeasurableSet (E n) :=
  measurableSet_Ioo.diff ((measurableSet_S n).union measurableSet_D)

private lemma measurableSet_B (n : ℕ) : MeasurableSet (B n) :=
  MeasurableSet.biInter (Finset.countable_toSet _) fun j _ => measurableSet_E j

private lemma B_subset_Ioo (n : ℕ) : B n ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro y hy
  have hy0 : y ∈ E 0 := Set.mem_iInter₂.mp hy 0 (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  exact hy0.1

private lemma isDensityNhd_B (n : ℕ) : IsDensityNhd (B n) A := by
  refine ⟨measurableSet_B n, B_subset_Ioo n, fun a ha => ?_⟩
  choose W hWopen hWa hWsub hWdisj using fun j : ℕ => exists_open_nhd_disjoint_S ha j
  let W0 : Set ℝ := ⋂ j ∈ Finset.range (n + 1), W j
  have hW0_open : IsOpen W0 := isOpen_biInter_finset fun j _ => hWopen j
  have hW0_mem : a ∈ W0 := Set.mem_iInter₂.mpr fun j _ => hWa j
  have hW0_diff : W0 \ D ⊆ B n := by
    intro y ⟨hyW0, hyD⟩
    refine Set.mem_iInter₂.mpr fun j hj => ?_
    have hyWj : y ∈ W j := Set.mem_iInter₂.mp hyW0 j hj
    refine ⟨hWsub j hyWj, ?_⟩
    rintro (hyS | hyD')
    · exact Set.disjoint_left.mp (hWdisj j) hyWj hyS
    · exact hyD hyD'
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW0_open a hW0_mem
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (volume (B n ∩ Set.Icc (a - ε) (a + ε))).toReal / (2 * ε) = 1 := by
    filter_upwards [Ioo_mem_nhdsGT hr] with ε ⟨hε0, hεr⟩
    have hIcc_sub : Set.Icc (a - ε) (a + ε) ⊆ W0 := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_le_of_lt
        (abs_sub_le_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩) hεr
    have hsub1 : Set.Icc (a - ε) (a + ε) \ D ⊆ B n ∩ Set.Icc (a - ε) (a + ε) := by
      intro y ⟨hyIcc, hyD⟩
      exact ⟨hW0_diff ⟨hIcc_sub hyIcc, hyD⟩, hyIcc⟩
    have hvol_eq : volume (B n ∩ Set.Icc (a - ε) (a + ε)) = volume (Set.Icc (a - ε) (a + ε)) := by
      apply le_antisymm
      · exact measure_mono Set.inter_subset_right
      · rw [← measure_sdiff_null volume_D (s := Set.Icc (a - ε) (a + ε))]
        exact measure_mono hsub1
    rw [hvol_eq, Real.volume_Icc]
    have hsub2 : a + ε - (a - ε) = 2 * ε := by ring
    rw [hsub2, ENNReal.toReal_ofReal (by positivity)]
    exact div_self (by positivity)
  exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

/-! ### Step 5: Baire Category contradiction for any compact selection `K n ⊆ B n` -/

private lemma no_compact_selection
    (K : ℕ → Set ℝ)
    (hK : ∀ n, IsCompact (K n) ∧ K n ⊆ B n)
    (hKU : IsDensityNhd (⋃ n, K n) A) : False := by
  let KU : Set ℝ := ⋃ n, K n
  let U : ℕ → Set ℝ := fun k =>
    {y ∈ Set.Ioo (0 : ℝ) 1 | ∃ ε : ℝ, 0 < ε ∧ ε < 1 / ((k : ℝ) + 1) ∧
      (volume (KU ∩ Set.Icc (y - ε) (y + ε))).toReal / (2 * ε) < 1 / 2}
  have hx_mem_U : ∀ n k, x n ∈ U k := by
    intro n k
    refine ⟨x_mem_Ioo n, ?_⟩
    let F : Set ℝ := ⋃ j ∈ Finset.range n, K j
    have hF_closed : IsClosed F :=
      isClosed_biUnion_finset fun j _ => (hK j).1.isClosed
    have hx_not_F : x n ∉ F := by
      intro hxF
      rcases Set.mem_iUnion₂.mp hxF with ⟨j, _, hxj⟩
      have hxBj : x n ∈ B j := (hK j).2 hxj
      have hxE0 : x n ∈ E 0 := Set.mem_iInter₂.mp hxBj 0 (Finset.mem_range.mpr (Nat.zero_lt_succ j))
      exact hxE0.2 (Or.inr ⟨n, rfl⟩)
    have hopen : IsOpen (Set.Ioo (0 : ℝ) 1 ∩ Fᶜ) := isOpen_Ioo.inter hF_closed.isOpen_compl
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (x n) ⟨x_mem_Ioo n, hx_not_F⟩
    let ε : ℝ := min (δ / 2) (min (1 / (2 * ((k : ℝ) + 1))) (1 / 8))
    have hε_pos : 0 < ε := by
      dsimp [ε]
      positivity
    have hε_lt_δ : ε < δ := by
      have : ε ≤ δ / 2 := min_le_left _ _
      linarith
    have hε_lt_k : ε < 1 / ((k : ℝ) + 1) := by
      have h1 : ε ≤ 1 / (2 * ((k : ℝ) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : 1 / (2 * ((k : ℝ) + 1)) < 1 / ((k : ℝ) + 1) := by
        apply one_div_lt_one_div_of_lt (by positivity)
        linarith
      exact lt_of_le_of_lt h1 h2
    have hε_le_eighth : ε ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
    have hIcc_ball : Set.Icc (x n - ε) (x n + ε) ⊆ Metric.ball (x n) δ := by
      intro y hy
      rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_le_of_lt
        (abs_sub_le_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩) hε_lt_δ
    have hIcc_Ioo : Set.Icc (x n - ε) (x n + ε) ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun y hy => (hball (hIcc_ball hy)).1
    have hKU_sub : KU ∩ Set.Icc (x n - ε) (x n + ε) ⊆ Set.Icc (x n - ε) (x n + ε) \ S n := by
      intro y ⟨hyKU, hyIcc⟩
      refine ⟨hyIcc, ?_⟩
      rcases Set.mem_iUnion.mp hyKU with ⟨m, hym⟩
      have hnm : n ≤ m := by
        by_contra hlt
        push Not at hlt
        have hyF : y ∈ F := Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hlt, hym⟩
        exact (hball (hIcc_ball hyIcc)).2 hyF
      have hyBm : y ∈ B m := (hK m).2 hym
      have hyEn : y ∈ E n := Set.mem_iInter₂.mp hyBm n (Finset.mem_range.mpr (Nat.lt_succ_of_le hnm))
      exact fun hyS => hyEn.2 (Or.inl hyS)
    have hfin : volume (Set.Icc (x n - ε) (x n + ε) \ S n) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono Set.sdiff_subset)
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hmono : (volume (KU ∩ Set.Icc (x n - ε) (x n + ε))).toReal ≤
        (volume (Set.Icc (x n - ε) (x n + ε) \ S n)).toReal :=
      ENNReal.toReal_mono hfin (measure_mono hKU_sub)
    have hbd := density_bound_diff_S hε_pos hIcc_Ioo
    refine ⟨ε, hε_pos, hε_lt_k, ?_⟩
    have hdiv : (volume (KU ∩ Set.Icc (x n - ε) (x n + ε))).toReal / (2 * ε) ≤
        (volume (Set.Icc (x n - ε) (x n + ε) \ S n)).toReal / (2 * ε) :=
      div_le_div_of_nonneg_right hmono (by positivity)
    linarith
  have hU_open : ∀ k, IsOpen (U k) := by
    intro k
    rw [Metric.isOpen_iff]
    intro y ⟨hyIoo, ε, hε0, hεk, hratio⟩
    set R : ℝ := (volume (KU ∩ Set.Icc (y - ε) (y + ε))).toReal / (2 * ε)
    set gap : ℝ := 1 / 2 - R
    have hgap : 0 < gap := sub_pos.mpr hratio
    set η : ℝ := min (min y (1 - y)) (gap * ε / 2)
    have hη : 0 < η := by
      dsimp [η]
      refine lt_min (lt_min hyIoo.1 (sub_pos.mpr hyIoo.2)) (by positivity)
    refine ⟨η, hη, fun y' hy' => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy'
    have hy'Ioo : y' ∈ Set.Ioo (0 : ℝ) 1 := by
      have h1 : |y' - y| < y := lt_of_lt_of_le hy' ((min_le_left _ _).trans (min_le_left _ _))
      have h2 : |y' - y| < 1 - y := lt_of_lt_of_le hy' ((min_le_left _ _).trans (min_le_right _ _))
      rw [abs_sub_lt_iff] at h1 h2
      exact ⟨by linarith, by linarith⟩
    refine ⟨hy'Ioo, ε, hε0, hεk, ?_⟩
    set d : ℝ := |y' - y|
    have hsub : KU ∩ Set.Icc (y' - ε) (y' + ε) ⊆
        (KU ∩ Set.Icc (y - ε) (y + ε)) ∪
          Set.Icc (y - ε - d) (y - ε) ∪
          Set.Icc (y + ε) (y + ε + d) := by
      intro z ⟨hzKU, hz1, hz2⟩
      have hdy : -d ≤ y' - y ∧ y' - y ≤ d := abs_le.mp le_rfl
      by_cases hL : z < y - ε
      · exact Or.inl (Or.inr ⟨by linarith, le_of_lt hL⟩)
      · by_cases hR : y + ε < z
        · exact Or.inr ⟨le_of_lt hR, by linarith⟩
        · exact Or.inl (Or.inl ⟨hzKU, not_lt.mp hL, not_lt.mp hR⟩)
    have hvol_le : volume (KU ∩ Set.Icc (y' - ε) (y' + ε)) ≤
        volume (KU ∩ Set.Icc (y - ε) (y + ε)) +
          volume (Set.Icc (y - ε - d) (y - ε)) +
          volume (Set.Icc (y + ε) (y + ε + d)) := by
      calc
        volume (KU ∩ Set.Icc (y' - ε) (y' + ε))
            ≤ volume ((KU ∩ Set.Icc (y - ε) (y + ε)) ∪
                Set.Icc (y - ε - d) (y - ε) ∪
                Set.Icc (y + ε) (y + ε + d)) := measure_mono hsub
        _ ≤ volume ((KU ∩ Set.Icc (y - ε) (y + ε)) ∪ Set.Icc (y - ε - d) (y - ε)) +
              volume (Set.Icc (y + ε) (y + ε + d)) := measure_union_le _ _
        _ ≤ volume (KU ∩ Set.Icc (y - ε) (y + ε)) +
              volume (Set.Icc (y - ε - d) (y - ε)) +
              volume (Set.Icc (y + ε) (y + ε + d)) := add_le_add (measure_union_le _ _) le_rfl
    have hfin1 : volume (KU ∩ Set.Icc (y - ε) (y + ε)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_right)
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hvolL : volume (Set.Icc (y - ε - d) (y - ε)) = ENNReal.ofReal d := by
      rw [Real.volume_Icc]; congr 1; ring
    have hvolR : volume (Set.Icc (y + ε) (y + ε + d)) = ENNReal.ofReal d := by
      rw [Real.volume_Icc]; congr 1; ring
    rw [hvolL, hvolR] at hvol_le
    have hfin_rhs : volume (KU ∩ Set.Icc (y - ε) (y + ε)) + ENNReal.ofReal d + ENNReal.ofReal d ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin1, ENNReal.ofReal_ne_top⟩,
        ENNReal.ofReal_ne_top⟩
    have htoReal : (volume (KU ∩ Set.Icc (y' - ε) (y' + ε))).toReal ≤
        (volume (KU ∩ Set.Icc (y - ε) (y + ε))).toReal + 2 * d := by
      have h1 := ENNReal.toReal_mono hfin_rhs hvol_le
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin1, ENNReal.ofReal_ne_top⟩)
            ENNReal.ofReal_ne_top,
          ENNReal.toReal_add hfin1 ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (abs_nonneg _)] at h1
      linarith
    have hd_lt : d < gap * ε / 2 := lt_of_lt_of_le hy' (min_le_right _ _)
    have hdiv : (volume (KU ∩ Set.Icc (y' - ε) (y' + ε))).toReal / (2 * ε) ≤ R + d / ε := by
      have h1 := div_le_div_of_nonneg_right htoReal (by positivity : 0 ≤ 2 * ε)
      have h2 : ((volume (KU ∩ Set.Icc (y - ε) (y + ε))).toReal + 2 * d) / (2 * ε) = R + d / ε := by
        dsimp [R]
        rw [add_div]
        congr 1
        field_simp
      linarith
    have hd_div : d / ε < gap / 2 := by
      rw [div_lt_iff₀ hε0]
      linarith
    have : R + gap = 1 / 2 := by dsimp [gap]; ring
    linarith
  let G : ℕ → Set ℝ := fun i =>
    if i % 2 = 0 then V' (i / 2) else U (i / 2) ∪ (Set.Icc (0 : ℝ) 1)ᶜ
  have hG_open : ∀ i, IsOpen (G i) := by
    intro i
    dsimp [G]
    split_ifs
    · exact isOpen_V' _
    · exact (hU_open _).union isClosed_Icc.isOpen_compl
  have hG_dense : ∀ i, Dense (G i) := by
    intro i
    dsimp [G]
    split_ifs
    · exact dense_V' _
    · rw [Metric.dense_iff]
      intro z r hr
      by_cases hz0 : z ≤ 0
      · refine ⟨z - r / 2, ?_, Or.inr ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq]
          have : |z - r / 2 - z| = r / 2 := by
            rw [show z - r / 2 - z = -(r / 2) by ring, abs_neg, abs_of_pos (half_pos hr)]
          linarith
        · intro hzIcc; linarith [hzIcc.1]
      · by_cases hz1 : 1 ≤ z
        · refine ⟨z + r / 2, ?_, Or.inr ?_⟩
          · rw [Metric.mem_ball, Real.dist_eq]
            have : |z + r / 2 - z| = r / 2 := by
              rw [show z + r / 2 - z = r / 2 by ring, abs_of_pos (half_pos hr)]
            linarith
          · intro hzIcc; linarith [hzIcc.2]
        · push Not at hz0 hz1
          let u : ℝ := max 0 (z - r)
          let v : ℝ := min 1 (z + r)
          have hu : 0 ≤ u := le_max_left _ _
          have hv : v ≤ 1 := min_le_left _ _
          have huv : u < v := by
            dsimp [u, v]
            exact max_lt (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))
          obtain ⟨n, hxn⟩ := exists_x_mem_Ioo hu huv hv
          refine ⟨x n, ?_, Or.inl (hx_mem_U n _)⟩
          rw [Metric.mem_ball, Real.dist_eq]
          have hxnL : z - r < x n := lt_of_le_of_lt (le_max_right _ _) hxn.1
          have hxnR : x n < z + r := lt_of_lt_of_le hxn.2 (min_le_right _ _)
          exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hdense : Dense (⋂ i, G i) := dense_iInter_of_isOpen hG_open hG_dense
  obtain ⟨a, haIoo, haG⟩ := hdense.inter_open_nonempty (Set.Ioo (0 : ℝ) 1) isOpen_Ioo
    ⟨1 / 2, by norm_num, by norm_num⟩
  have haA : a ∈ A := by
    refine Set.mem_iInter.mpr fun m => ⟨haIoo, ?_⟩
    have hm : a ∈ G (2 * m) := Set.mem_iInter.mp haG (2 * m)
    have hmod : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
    have hdiv : (2 * m) / 2 = m := Nat.mul_div_right m (by norm_num)
    simpa [G, hmod, hdiv] using hm
  have haU : ∀ k, a ∈ U k := by
    intro k
    have hk : a ∈ G (2 * k + 1) := Set.mem_iInter.mp haG (2 * k + 1)
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    have hmem : a ∈ U k ∪ (Set.Icc (0 : ℝ) 1)ᶜ := by simpa [G, hmod, hdiv] using hk
    rcases hmem with h | h
    · exact h
    · exact False.elim (h ⟨le_of_lt haIoo.1, le_of_lt haIoo.2⟩)
  have htend := hKU.2.2 a haA
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (1 / 2 : ℝ) < (volume (KU ∩ Set.Icc (a - ε) (a + ε))).toReal / (2 * ε) :=
    htend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨_, ε, hε0, hεk, hlt⟩ := haU k
  have hgt : (1 / 2 : ℝ) < (volume (KU ∩ Set.Icc (a - ε) (a + ε))).toReal / (2 * ε) := by
    have hεδ : ε < δ := lt_trans hεk hk
    apply hball
    · rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact hεδ
    · exact hε0
  linarith

end Mo371502Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371502.main) := by
  intro hmain
  obtain ⟨K, hK, hKU⟩ := hmain
    Mo371502Disproof.A
    Mo371502Disproof.B
    Mo371502Disproof.A_subset_Ioo
    Mo371502Disproof.volume_A
    Mo371502Disproof.isDensityNhd_B
  exact Mo371502Disproof.no_compact_selection K hK hKU
