import OMAStatements.S_mo_413695

/-!
# Disproof of mo-413695

We refute `OMA.S_mo_413695.main` using the Rademacher orthonormal sequence in
`L²(0, 1; L²(B(0, 1)))` (`n = 1`, `T = 1`, `Ω = Metric.ball 0 1 ⊆ ℝ¹`).
Let `c ∈ L²(Ω)` be a unit vector and set `u_k(t) = r_k(t) • c`, where
`r_k(t) = (-1)^{⌊2^k t⌋}`. Since `(r_k)` is orthonormal in `L²(0, 1)`, `(u_k)` is
orthonormal in `L²(0, 1; L²(Ω))`; by Riesz representation and Bessel's inequality,
`u_k ⇀ 0` weakly in `L²(0, 1; L²(Ω))`. However, for any subsequence `(u_{φ k})` and a.e.
`t ∈ (0, 1)`, pairing with `c` gives `⟪c, u_{φ k}(t)⟫ = r_{φ k}(t) ∈ {±1}`, which never
converges to `0`, contradicting `u_{φ k}(t) ⇀ 0`.
-/

namespace OMA.S_mo_413695.Disproof

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

private noncomputable def rademacherFun (n : ℕ) (t : ℝ) : ℝ :=
  if Nat.floor ((2 : ℝ) ^ n * t) % 2 = 0 then 1 else -1

private noncomputable abbrev μ : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma prob_μ : IsProbabilityMeasure μ :=
  ⟨by simp [μ, Real.volume_Ioo]⟩

private def dyadic (k m : ℕ) : Set ℝ :=
  Set.Ioo ((m : ℝ) / (2 : ℝ) ^ k) (((m : ℝ) + 1) / (2 : ℝ) ^ k)

private lemma measurableSet_dyadic (k m : ℕ) : MeasurableSet (dyadic k m) :=
  measurableSet_Ioo

private lemma dyadic_subset_Ioo {k m : ℕ} (hm : m < 2 ^ k) :
    dyadic k m ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro t ⟨h1, h2⟩
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hm1 : ((m : ℝ) + 1) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.succ_le_of_lt hm)
  refine ⟨lt_of_le_of_lt (by positivity) h1, lt_of_lt_of_le h2 ?_⟩
  exact (div_le_one hpow).mpr hm1

private lemma dyadic_disjoint {k m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (dyadic k m₁) (dyadic k m₂) := by
  rw [Set.disjoint_left]
  intro t h1 h2
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((m₁ : ℝ) + 1) / (2 : ℝ) ^ k ≤ (m₂ : ℝ) / (2 : ℝ) ^ k := by
      gcongr
      exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [h1.2, h2.1]
  · have hle : ((m₂ : ℝ) + 1) / (2 : ℝ) ^ k ≤ (m₁ : ℝ) / (2 : ℝ) ^ k := by
      gcongr
      exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [h2.2, h1.1]

private lemma volume_dyadic (k m : ℕ) :
    volume (dyadic k m) = ENNReal.ofReal (1 / (2 : ℝ) ^ k) := by
  rw [dyadic, Real.volume_Ioo]
  congr 1
  ring

private lemma μ_dyadic {k m : ℕ} (hm : m < 2 ^ k) :
    μ (dyadic k m) = ENNReal.ofReal (1 / (2 : ℝ) ^ k) := by
  change (volume.restrict (Set.Ioo (0 : ℝ) 1)) (dyadic k m) = _
  rw [Measure.restrict_apply (measurableSet_dyadic k m),
    Set.inter_eq_left.mpr (dyadic_subset_Ioo hm), volume_dyadic]

private lemma μ_restrict_dyadic {k m : ℕ} (hm : m < 2 ^ k) :
    μ.restrict (dyadic k m) = volume.restrict (dyadic k m) :=
  Measure.restrict_restrict_of_subset (dyadic_subset_Ioo hm)

private lemma μ_biUnion_dyadic_compl (k : ℕ) :
    μ (⋃ m ∈ Finset.range (2 ^ k), dyadic k m)ᶜ = 0 := by
  have : IsProbabilityMeasure μ := prob_μ
  have hmeas : MeasurableSet (⋃ m ∈ Finset.range (2 ^ k), dyadic k m) :=
    Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Ioo)
  have hpair : (↑(Finset.range (2 ^ k)) : Set ℕ).Pairwise (Function.onFun Disjoint (dyadic k)) :=
    fun _ _ _ _ hne => dyadic_disjoint hne
  have hval : μ (⋃ m ∈ Finset.range (2 ^ k), dyadic k m) = 1 := by
    rw [measure_biUnion_finset hpair (fun _ _ => measurableSet_Ioo)]
    have hsum : ∑ m ∈ Finset.range (2 ^ k), μ (dyadic k m) =
        ∑ _ ∈ Finset.range (2 ^ k), ENNReal.ofReal (1 / (2 : ℝ) ^ k) :=
      Finset.sum_congr rfl (fun m hm => μ_dyadic (Finset.mem_range.mp hm))
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    have h1 : ((2 ^ k : ℕ) : ℝ) * (1 / (2 : ℝ) ^ k) = 1 := by
      push_cast
      have : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp
    rw [h1, ENNReal.ofReal_one]
  rw [measure_compl hmeas (measure_ne_top μ _), measure_univ, hval, tsub_self]

private lemma integral_eq_sum_dyadic (k : ℕ) {h : ℝ → ℝ} (hh : Integrable h μ) :
    ∫ t, h t ∂μ = ∑ m ∈ Finset.range (2 ^ k), ∫ t in dyadic k m, h t ∂volume := by
  have hcompl : ∀ᵐ t ∂μ, t ∉ (⋃ m ∈ Finset.range (2 ^ k), dyadic k m) → h t = 0 := by
    have hae : ∀ᵐ t ∂μ, t ∈ (⋃ m ∈ Finset.range (2 ^ k), dyadic k m) := by
      rw [ae_iff]
      exact μ_biUnion_dyadic_compl k
    exact hae.mono (fun t ht hnot => absurd ht hnot)
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hcompl]
  have hpair : (↑(Finset.range (2 ^ k)) : Set ℕ).Pairwise (Function.onFun Disjoint (dyadic k)) :=
    fun _ _ _ _ hne => dyadic_disjoint hne
  rw [integral_biUnion_finset _ (fun m _ => measurableSet_dyadic k m) hpair
    (fun _ _ => hh.integrableOn)]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [μ_restrict_dyadic (Finset.mem_range.mp hm)]

private lemma floor_mul_dyadic {k m j : ℕ} (hjk : j ≤ k) {t : ℝ} (ht : t ∈ dyadic k m) :
    Nat.floor ((2 : ℝ) ^ j * t) = m / 2 ^ (k - j) := by
  set d := k - j
  set q := m / 2 ^ d
  have hpow_split : (2 : ℝ) ^ k = (2 : ℝ) ^ j * (2 : ℝ) ^ d := by
    rw [← pow_add, Nat.add_sub_of_le hjk]
  have hpowj : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hpowd : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hq_le : (q : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ d := by
    rw [le_div_iff₀ hpowd]
    have hnat : q * 2 ^ d ≤ m := Nat.div_mul_le_self m (2 ^ d)
    exact_mod_cast hnat
  have hm_lt : ((m : ℝ) + 1) / (2 : ℝ) ^ d ≤ (q : ℝ) + 1 := by
    rw [div_le_iff₀ hpowd]
    have hnat : m + 1 ≤ (q + 1) * 2 ^ d := by
      have hdiv : 2 ^ d * q + m % 2 ^ d = m := Nat.div_add_mod m (2 ^ d)
      have hmod : m % 2 ^ d < 2 ^ d := Nat.mod_lt m (by positivity)
      have hmul : (q + 1) * 2 ^ d = 2 ^ d * q + 2 ^ d := by ring
      omega
    exact_mod_cast hnat
  have h1 : (q : ℝ) < (2 : ℝ) ^ j * t := by
    calc
      (q : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ d := hq_le
      _ = (2 : ℝ) ^ j * ((m : ℝ) / (2 : ℝ) ^ k) := by rw [hpow_split]; field_simp
      _ < (2 : ℝ) ^ j * t := mul_lt_mul_of_pos_left ht.1 hpowj
  have h2 : (2 : ℝ) ^ j * t < (q : ℝ) + 1 := by
    calc
      (2 : ℝ) ^ j * t < (2 : ℝ) ^ j * (((m : ℝ) + 1) / (2 : ℝ) ^ k) :=
        mul_lt_mul_of_pos_left ht.2 hpowj
      _ = ((m : ℝ) + 1) / (2 : ℝ) ^ d := by rw [hpow_split]; field_simp
      _ ≤ (q : ℝ) + 1 := hm_lt
  exact (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) q])).mpr ⟨le_of_lt h1, h2⟩

private lemma rademacherFun_eq_on_dyadic {k m j : ℕ} (hjk : j ≤ k) {t : ℝ} (ht : t ∈ dyadic k m) :
    rademacherFun j t = if (m / 2 ^ (k - j)) % 2 = 0 then 1 else -1 := by
  simp only [rademacherFun, floor_mul_dyadic hjk ht]

private lemma rademacherFun_eq_on_dyadic_self (k m : ℕ) {t : ℝ} (ht : t ∈ dyadic k m) :
    rademacherFun k t = if m % 2 = 0 then 1 else -1 := by
  simpa using rademacherFun_eq_on_dyadic (le_refl k) ht

private lemma rademacherFun_sq (n : ℕ) (t : ℝ) : rademacherFun n t * rademacherFun n t = 1 := by
  unfold rademacherFun
  split_ifs <;> norm_num

private lemma abs_rademacherFun (n : ℕ) (t : ℝ) : |rademacherFun n t| = 1 := by
  unfold rademacherFun
  split_ifs <;> norm_num

private lemma measurable_rademacherFun (n : ℕ) : Measurable (rademacherFun n) :=
  (measurable_of_countable (fun k : ℕ => if k % 2 = 0 then (1 : ℝ) else -1)).comp
    (Measurable.nat_floor (measurable_const.mul measurable_id))

private lemma integrable_of_bounded_measurable {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ}
    (hb : ∀ t, ‖h t‖ ≤ C) : Integrable h μ := by
  have : IsProbabilityMeasure μ := prob_μ
  exact (MemLp.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hb)).integrable le_rfl

private lemma integral_mul_rademacher_eq_zero {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ}
    (hg_int : Integrable (fun t => g t * rademacherFun N t) μ)
    (hg_const : ∀ m < 2 ^ (N - 1), ∃ c : ℝ, ∀ t ∈ dyadic (N - 1) m, g t = c) :
    ∫ t, g t * rademacherFun N t ∂μ = 0 := by
  rw [integral_eq_sum_dyadic N hg_int]
  have h2N : 2 ^ N = 2 ^ (N - 1) * 2 := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
  rw [h2N]
  have hpair : ∀ K : ℕ, ∀ f : ℕ → ℝ,
      ∑ m ∈ Finset.range (K * 2), f m = ∑ l ∈ Finset.range K, (f (2 * l) + f (2 * l + 1)) := by
    intro K f
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.succ_mul, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have h1 : K * 2 = 2 * K := Nat.mul_comm K 2
      rw [h1]
      ring
  rw [hpair]
  refine Finset.sum_eq_zero (fun l hl => ?_)
  have hl_lt : l < 2 ^ (N - 1) := Finset.mem_range.mp hl
  rcases hg_const l hl_lt with ⟨c, hc⟩
  have hsub0 : dyadic N (2 * l) ⊆ dyadic (N - 1) l := by
    intro t ⟨h1, h2⟩
    have hpow : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
    constructor
    · have : ((2 * l : ℕ) : ℝ) / (2 : ℝ) ^ N = (l : ℝ) / (2 : ℝ) ^ (N - 1) := by
        rw [hpow]; push_cast; field_simp
      linarith
    · have : (((2 * l : ℕ) : ℝ) + 1) / (2 : ℝ) ^ N ≤ ((l : ℝ) + 1) / (2 : ℝ) ^ (N - 1) := by
        rw [hpow]; push_cast
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (N - 1) := by positivity
        rw [div_le_div_iff₀ (by positivity) hpos]
        nlinarith
      linarith
  have hsub1 : dyadic N (2 * l + 1) ⊆ dyadic (N - 1) l := by
    intro t ⟨h1, h2⟩
    have hpow : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
    constructor
    · have : (l : ℝ) / (2 : ℝ) ^ (N - 1) ≤ (((2 * l + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ N := by
        rw [hpow]; push_cast
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (N - 1) := by positivity
        rw [div_le_div_iff₀ hpos (by positivity)]
        nlinarith
      linarith
    · have : (((2 * l + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ N = ((l : ℝ) + 1) / (2 : ℝ) ^ (N - 1) := by
        rw [hpow]; push_cast; field_simp; ring
      linarith
  have hi0 : ∫ t in dyadic N (2 * l), g t * rademacherFun N t ∂volume =
      (volume (dyadic N (2 * l))).toReal * c := by
    have heq : Set.EqOn (fun t => g t * rademacherFun N t) (fun _ => c) (dyadic N (2 * l)) := by
      intro t ht
      dsimp only
      rw [hc t (hsub0 ht), rademacherFun_eq_on_dyadic_self N (2 * l) ht]
      simp
    rw [setIntegral_congr_fun (measurableSet_dyadic N (2 * l)) heq, setIntegral_const, smul_eq_mul,
      Measure.real]
  have hi1 : ∫ t in dyadic N (2 * l + 1), g t * rademacherFun N t ∂volume =
      (volume (dyadic N (2 * l + 1))).toReal * (-c) := by
    have heq : Set.EqOn (fun t => g t * rademacherFun N t) (fun _ => -c) (dyadic N (2 * l + 1)) := by
      intro t ht
      dsimp only
      rw [hc t (hsub1 ht), rademacherFun_eq_on_dyadic_self N (2 * l + 1) ht]
      simp
    rw [setIntegral_congr_fun (measurableSet_dyadic N (2 * l + 1)) heq, setIntegral_const,
      smul_eq_mul, Measure.real]
  rw [hi0, hi1, volume_dyadic, volume_dyadic]
  ring

private lemma integral_rademacher_mul (i j : ℕ) :
    ∫ t, rademacherFun i t * rademacherFun j t ∂μ = if i = j then 1 else 0 := by
  have : IsProbabilityMeasure μ := prob_μ
  have hint : Integrable (fun t => rademacherFun i t * rademacherFun j t) μ :=
    integrable_of_bounded_measurable
      ((measurable_rademacherFun i).mul (measurable_rademacherFun j))
      (C := 1) (fun t => by simp only [Real.norm_eq_abs, abs_mul, abs_rademacherFun, mul_one, le_refl])
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, rademacherFun_sq, integral_const, probReal_univ, one_smul]
  · simp only [hij, ↓reduceIte]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine integral_mul_rademacher_eq_zero (by omega) hint (fun m _ => ?_)
      refine ⟨if (m / 2 ^ (j - 1 - i)) % 2 = 0 then 1 else -1, fun t ht => ?_⟩
      exact rademacherFun_eq_on_dyadic (by omega) ht
    · have hcomm : (fun t => rademacherFun i t * rademacherFun j t) =
          fun t => rademacherFun j t * rademacherFun i t := funext (fun t => mul_comm _ _)
      rw [hcomm]
      have hint' : Integrable (fun t => rademacherFun j t * rademacherFun i t) μ := by
        rwa [← hcomm]
      refine integral_mul_rademacher_eq_zero (by omega) hint' (fun m _ => ?_)
      refine ⟨if (m / 2 ^ (i - 1 - j)) % 2 = 0 then 1 else -1, fun t ht => ?_⟩
      exact rademacherFun_eq_on_dyadic (by omega) ht

theorem refute_main : ¬ (type_of% @OMA.S_mo_413695.main) := by
  intro hmain
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_ball
  have hΩ_ne : Ω.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict Ω
  have hν_pos : 0 < ν Set.univ := by
    dsimp only [ν]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hΩ_open.measure_pos volume hΩ_ne
  have hν_fin : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_ball_lt_top⟩
  let c0 : SpaceL2 Ω := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
  have hc0_ne : c0 ≠ 0 := by
    intro hc0
    have hc0_ae : (c0 : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[ν] 0 := by
      rw [hc0]
      exact Lp.coeFn_zero ℝ 2 ν
    have h1 : (fun _ : EuclideanSpace ℝ (Fin 1) => (1 : ℝ)) =ᵐ[ν] 0 :=
      (MemLp.coeFn_toLp (memLp_const (1 : ℝ) (μ := ν) (p := 2))).symm.trans hc0_ae
    have hbot : ∀ᵐ x ∂ν, False := h1.mono (fun _ hx => one_ne_zero hx)
    have hzero : ν Set.univ = 0 := by
      simpa using ae_iff.mp hbot
    exact (ne_of_gt hν_pos) hzero
  let c : SpaceL2 Ω := (‖c0‖)⁻¹ • c0
  have hc_norm : ‖c‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc0_ne)]
  have hc_inner : ⟪c, c⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hc_norm, one_pow]
  have hμ_prob : IsProbabilityMeasure μ := prob_μ
  let uFun (k : ℕ) (t : ℝ) : SpaceL2 Ω := rademacherFun k t • c
  have hu_memLp : ∀ k : ℕ, MemLp (uFun k) 2 μ := by
    intro k
    refine MemLp.of_bound ((measurable_rademacherFun k).aestronglyMeasurable.smul_const c) 1
      (Eventually.of_forall (fun t => ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_rademacherFun, one_mul, hc_norm]
  let u (k : ℕ) : TimeSpaceL2 (1 : ℝ) Ω := (hu_memLp k).toLp (uFun k)
  have hu_ae : ∀ k : ℕ, (u k : ℝ → SpaceL2 Ω) =ᵐ[μ] uFun k :=
    fun k => MemLp.coeFn_toLp (hu_memLp k)
  have hu_orth : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [L2.inner_def]
    have hae : (fun t => ⟪(u i : ℝ → SpaceL2 Ω) t, (u j : ℝ → SpaceL2 Ω) t⟫_ℝ) =ᵐ[μ]
        fun t => rademacherFun i t * rademacherFun j t := by
      filter_upwards [hu_ae i, hu_ae j] with t hi hj
      rw [hi, hj, inner_smul_left, inner_smul_right, hc_inner]
      simp [mul_one]
    rw [integral_congr_ae hae, integral_rademacher_mul]
  have hu_weak : Tendsto (fun k => toWeakSpace ℝ (TimeSpaceL2 (1 : ℝ) Ω) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (TimeSpaceL2 (1 : ℝ) Ω) 0)) := by
    have hinj : Function.Injective (topDualPairing ℝ (TimeSpaceL2 (1 : ℝ) Ω)).flip := by
      intro x y hxy
      by_contra hne
      have h0 := DFunLike.congr_fun hxy (InnerProductSpace.toDualMap ℝ (TimeSpaceL2 (1 : ℝ) Ω) (x - y))
      simp only [LinearMap.flip_apply, topDualPairing_apply, InnerProductSpace.toDualMap_apply_apply] at h0
      have hsq : ‖x - y‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_right, sub_eq_zero]
        exact h0
      exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
    refine (WeakBilin.tendsto_iff_forall_eval_tendsto
      (topDualPairing ℝ (TimeSpaceL2 (1 : ℝ) Ω)).flip hinj).mpr ?_
    intro ℓ
    let y : TimeSpaceL2 (1 : ℝ) Ω := (InnerProductSpace.toDual ℝ (TimeSpaceL2 (1 : ℝ) Ω)).symm ℓ
    have hsum : Summable (fun k => ‖⟪u k, y⟫_ℝ‖ ^ 2) := hu_orth.inner_products_summable y
    have hsq0 : Tendsto (fun k => ‖⟪u k, y⟫_ℝ‖ ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
    have hnorm0 : Tendsto (fun k => ‖⟪u k, y⟫_ℝ‖) atTop (𝓝 0) := by
      have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr (fun k => by
        dsimp only [Function.comp_apply]
        exact Real.sqrt_sq (norm_nonneg _))
    have hinner0 : Tendsto (fun k => ⟪u k, y⟫_ℝ) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
    have hℓ_eq : (fun k => (topDualPairing ℝ (TimeSpaceL2 (1 : ℝ) Ω)).flip
        (toWeakSpace ℝ (TimeSpaceL2 (1 : ℝ) Ω) (u k)) ℓ) = fun k => ⟪u k, y⟫_ℝ := by
      ext k
      change ℓ (u k) = ⟪u k, y⟫_ℝ
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), real_inner_comm]
    have hℓ0 : (topDualPairing ℝ (TimeSpaceL2 (1 : ℝ) Ω)).flip
        (toWeakSpace ℝ (TimeSpaceL2 (1 : ℝ) Ω) 0) ℓ = 0 := by
      change ℓ 0 = 0
      exact map_zero ℓ
    change Tendsto (fun k => (topDualPairing ℝ (TimeSpaceL2 (1 : ℝ) Ω)).flip
        (toWeakSpace ℝ (TimeSpaceL2 (1 : ℝ) Ω) (u k)) ℓ) atTop
      (𝓝 ((topDualPairing ℝ (TimeSpaceL2 (1 : ℝ) Ω)).flip
        (toWeakSpace ℝ (TimeSpaceL2 (1 : ℝ) Ω) 0) ℓ))
    rw [hℓ_eq, hℓ0]
    exact hinner0
  obtain ⟨φ, _, hφ_ae⟩ := hmain 1 le_rfl Ω hΩ_open hΩ_bdd hΩ_ne 1 zero_lt_one u 0 hu_weak
  have hae_u : ∀ᵐ t ∂μ, ∀ k : ℕ, (u (φ k) : ℝ → SpaceL2 Ω) t = uFun (φ k) t :=
    ae_all_iff.mpr (fun k => hu_ae (φ k))
  have hae_zero : ∀ᵐ t ∂μ, ((0 : TimeSpaceL2 (1 : ℝ) Ω) : ℝ → SpaceL2 Ω) t = 0 :=
    Lp.coeFn_zero (SpaceL2 Ω) 2 μ
  obtain ⟨t0, ht0_weak, ht0_u, ht0_zero⟩ := (hφ_ae.and (hae_u.and hae_zero)).exists
  have ht0_pair : Tendsto (fun k => (InnerProductSpace.toDualMap ℝ (SpaceL2 Ω) c)
      ((u (φ k) : ℝ → SpaceL2 Ω) t0)) atTop
      (𝓝 ((InnerProductSpace.toDualMap ℝ (SpaceL2 Ω) c)
        (((0 : TimeSpaceL2 (1 : ℝ) Ω) : ℝ → SpaceL2 Ω) t0))) := by
    have hcont := (WeakBilin.eval_continuous (topDualPairing ℝ (SpaceL2 Ω)).flip
      (InnerProductSpace.toDualMap ℝ (SpaceL2 Ω) c)).tendsto
        (toWeakSpace ℝ (SpaceL2 Ω) (((0 : TimeSpaceL2 (1 : ℝ) Ω) : ℝ → SpaceL2 Ω) t0))
    exact hcont.comp ht0_weak
  have heval_k : (fun k => (InnerProductSpace.toDualMap ℝ (SpaceL2 Ω) c)
      ((u (φ k) : ℝ → SpaceL2 Ω) t0)) = fun k => rademacherFun (φ k) t0 := by
    ext k
    rw [InnerProductSpace.toDualMap_apply_apply, ht0_u k]
    dsimp only [uFun]
    rw [inner_smul_right, hc_inner, mul_one]
  have heval_0 : (InnerProductSpace.toDualMap ℝ (SpaceL2 Ω) c)
      (((0 : TimeSpaceL2 (1 : ℝ) Ω) : ℝ → SpaceL2 Ω) t0) = 0 := by
    rw [InnerProductSpace.toDualMap_apply_apply, ht0_zero, inner_zero_right]
  rw [heval_k, heval_0] at ht0_pair
  have habs : Tendsto (fun k => |rademacherFun (φ k) t0|) atTop (𝓝 |(0 : ℝ)|) :=
    continuous_abs.continuousAt.tendsto.comp ht0_pair
  simp only [abs_rademacherFun, abs_zero] at habs
  have h10 : (1 : ℝ) = 0 := tendsto_const_nhds_iff.mp habs
  norm_num at h10

end OMA.S_mo_413695.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_413695.main) :=
  OMA.S_mo_413695.Disproof.refute_main
