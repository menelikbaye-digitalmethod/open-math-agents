import OMAStatements.S_mo_482389

/-!
# Proof of mo-482389

We prove that `sInf {supportMeasure f | f ∈ rademacherSpan ∧ ‖f‖ = 1} = 1 / 2` in `L¹(0, 1)`.

1. **Upper bound**: `f = rademacher 0 + rademacher 1` equals `2 * χ_{(0, 1/2)}` a.e. on `(0, 1)`,
   hence belongs to `rademacherSpan` with `‖f‖ = 1` and `supportMeasure f = 1 / 2`.
2. **Orthogonality and elementary Khintchine bound**: Using dyadic interval decomposition,
   we prove 2-way and 4-way Rademacher orthogonality (`∫ r_i r_j = δ_{ij}` and
   `∫ r_a r_b r_c r_d = 1` iff the indices pair up). For any finite linear combination
   `p = ∑ c_n r_n`, this yields `∫ p² = ∑ c_n²` and `∫ p⁴ ≤ 3 (∑ c_n²)²`. Integrating the
   elementary polynomial inequality `3 x² ≤ 2 λ x + λ⁻² x⁴` (`x ≥ 0, λ > 0`) at `λ = √(3 ∫ p²)`
   gives `∑ c_n² ≤ 3 (∫ |p|)²`.
3. **Nonzero Fourier coefficient**: For `f ∈ rademacherSpan` with `‖f‖ = 1`, approximating `f`
   by finite combinations `q_j → f` in `L¹` and applying the Khintchine bound to `q_l - q_j` shows
   `∃ k, coeff k f ≠ 0`.
4. **Dyadic reflection lower bound**: Let `k` be the least index with `coeff k f ≠ 0`. On each
   dyadic interval `J_m = (m / 2^k, (m + 1) / 2^k)` (`m < 2^k`), the measure-preserving reflection
   `σ_m(t) = (2m + 1) / 2^k - t` fixes `r_n` for `n ≤ k` and negates `r_n` a.e. for `n > k`.
   Passing `q_j(t) + q_j(σ_m(t))` to the `L¹(J_m)` limit yields
   `f(t) + f(σ_m(t)) = 2 * coeff k f * r_k(t) ≠ 0` a.e. on `J_m`, forcing
   `μ(J_m ∩ {f ≠ 0}) ≥ 2^{-(k + 1)}`. Summing over `m < 2^k` yields `supportMeasure f ≥ 1 / 2`.
-/

namespace OMA.S_mo_482389.Proof

open MeasureTheory Filter Topology
open scoped ENNReal

private noncomputable abbrev μ : Measure ℝ := unitIntervalMeasure

private lemma prob_μ : IsProbabilityMeasure μ :=
  ⟨by simp [unitIntervalMeasure, Real.volume_Ioo]⟩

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

private lemma rademacher_coeFn_ae (n : ℕ) : (rademacher n : ℝ → ℝ) =ᵐ[μ] rademacherFun n := by
  have : IsProbabilityMeasure μ := prob_μ
  exact MemLp.coeFn_toLp _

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
      (fun t => by rw [Real.norm_eq_abs, abs_mul, abs_rademacherFun, abs_rademacherFun, mul_one])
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

private lemma integral_rademacher_four (a b c d : ℕ) :
    ∫ t, rademacherFun a t * rademacherFun b t * rademacherFun c t * rademacherFun d t ∂μ =
      if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    have hrew : (fun t => rademacherFun a t * rademacherFun a t * rademacherFun c t * rademacherFun d t) =
        fun t => rademacherFun c t * rademacherFun d t := by
      funext t; rw [rademacherFun_sq, one_mul]
    rw [hrew, integral_rademacher_mul]
    by_cases hcd : c = d
    · simp [hcd]
    · simp [hcd]; omega
  · by_cases hac : a = c
    · subst hac
      have hrew : (fun t => rademacherFun a t * rademacherFun b t * rademacherFun a t * rademacherFun d t) =
          fun t => rademacherFun b t * rademacherFun d t := by
        funext t
        calc
          rademacherFun a t * rademacherFun b t * rademacherFun a t * rademacherFun d t
              = (rademacherFun a t * rademacherFun a t) * (rademacherFun b t * rademacherFun d t) := by ring
          _ = rademacherFun b t * rademacherFun d t := by rw [rademacherFun_sq, one_mul]
      rw [hrew, integral_rademacher_mul]
      by_cases hbd : b = d
      · simp [hab, hbd]
      · simp [hab, hbd]; omega
    · by_cases had : a = d
      · subst had
        have hrew : (fun t => rademacherFun a t * rademacherFun b t * rademacherFun c t * rademacherFun a t) =
            fun t => rademacherFun b t * rademacherFun c t := by
          funext t
          calc
            rademacherFun a t * rademacherFun b t * rademacherFun c t * rademacherFun a t
                = (rademacherFun a t * rademacherFun a t) * (rademacherFun b t * rademacherFun c t) := by ring
            _ = rademacherFun b t * rademacherFun c t := by rw [rademacherFun_sq, one_mul]
        rw [hrew, integral_rademacher_mul]
        by_cases hbc : b = c <;> simp [hab, hac, hbc]
      · simp only [hab, hac, had, false_and, or_self, ↓reduceIte]
        by_cases hbc : b = c
        · subst hbc
          have hrew : (fun t => rademacherFun a t * rademacherFun b t * rademacherFun b t * rademacherFun d t) =
              fun t => rademacherFun a t * rademacherFun d t := by
            funext t
            calc
              rademacherFun a t * rademacherFun b t * rademacherFun b t * rademacherFun d t
                  = (rademacherFun b t * rademacherFun b t) * (rademacherFun a t * rademacherFun d t) := by ring
              _ = rademacherFun a t * rademacherFun d t := by rw [rademacherFun_sq, one_mul]
          rw [hrew, integral_rademacher_mul]
          simp [had]
        · by_cases hbd : b = d
          · subst hbd
            have hrew : (fun t => rademacherFun a t * rademacherFun b t * rademacherFun c t * rademacherFun b t) =
                fun t => rademacherFun a t * rademacherFun c t := by
              funext t
              calc
                rademacherFun a t * rademacherFun b t * rademacherFun c t * rademacherFun b t
                    = (rademacherFun b t * rademacherFun b t) * (rademacherFun a t * rademacherFun c t) := by ring
                _ = rademacherFun a t * rademacherFun c t := by rw [rademacherFun_sq, one_mul]
            rw [hrew, integral_rademacher_mul]
            simp [hac]
          · by_cases hcd : c = d
            · subst hcd
              have hrew : (fun t => rademacherFun a t * rademacherFun b t * rademacherFun c t * rademacherFun c t) =
                  fun t => rademacherFun a t * rademacherFun b t := by
                funext t
                calc
                  rademacherFun a t * rademacherFun b t * rademacherFun c t * rademacherFun c t
                      = (rademacherFun c t * rademacherFun c t) * (rademacherFun a t * rademacherFun b t) := by ring
                  _ = rademacherFun a t * rademacherFun b t := by rw [rademacherFun_sq, one_mul]
              rw [hrew, integral_rademacher_mul]
              simp [hab]
            · -- All four indices a, b, c, d are pairwise distinct; pick the maximum M >= 1
              have hmax_case : ∀ x y z M : ℕ, x < M → y < M → z < M →
                  ∫ t, (rademacherFun x t * rademacherFun y t * rademacherFun z t) * rademacherFun M t ∂μ = 0 := by
                intro x y z M hx hy hz
                have hint : Integrable (fun t => (rademacherFun x t * rademacherFun y t * rademacherFun z t) *
                    rademacherFun M t) μ :=
                  integrable_of_bounded_measurable
                    ((((measurable_rademacherFun x).mul (measurable_rademacherFun y)).mul
                      (measurable_rademacherFun z)).mul (measurable_rademacherFun M))
                    (C := 1) (fun t => by
                      simp only [Real.norm_eq_abs, abs_mul, abs_rademacherFun, mul_one, le_refl])
                refine integral_mul_rademacher_eq_zero (by omega) hint (fun m _ => ?_)
                refine ⟨(if (m / 2 ^ (M - 1 - x)) % 2 = 0 then 1 else -1) *
                  (if (m / 2 ^ (M - 1 - y)) % 2 = 0 then 1 else -1) *
                  (if (m / 2 ^ (M - 1 - z)) % 2 = 0 then 1 else -1), fun t ht => ?_⟩
                rw [rademacherFun_eq_on_dyadic (by omega) ht,
                  rademacherFun_eq_on_dyadic (by omega) ht,
                  rademacherFun_eq_on_dyadic (by omega) ht]
              rcases le_total a b with hab' | hba' <;> rcases le_total c d with hcd' | hdc'
              · rcases le_total b d with hbd' | hdb'
                · exact hmax_case a b c d (by omega) (by omega) (by omega)
                · have hrew : (fun t => rademacherFun a t * rademacherFun b t * rademacherFun c t * rademacherFun d t) =
                      fun t => (rademacherFun a t * rademacherFun c t * rademacherFun d t) * rademacherFun b t := by
                    funext t; ring
                  rw [hrew]; exact hmax_case a c d b (by omega) (by omega) (by omega)
              · rcases le_total b c with hbc' | hcb'
                · have hrew : (fun t => rademacherFun a t * rademacherFun b t * rademacherFun c t * rademacherFun d t) =
                      fun t => (rademacherFun a t * rademacherFun b t * rademacherFun d t) * rademacherFun c t := by
                    funext t; ring
                  rw [hrew]; exact hmax_case a b d c (by omega) (by omega) (by omega)
                · have hrew : (fun t => rademacherFun a t * rademacherFun b t * rademacherFun c t * rademacherFun d t) =
                      fun t => (rademacherFun a t * rademacherFun c t * rademacherFun d t) * rademacherFun b t := by
                    funext t; ring
                  rw [hrew]; exact hmax_case a c d b (by omega) (by omega) (by omega)
              · rcases le_total a d with had' | hda'
                · exact hmax_case a b c d (by omega) (by omega) (by omega)
                · have hrew : (fun t => rademacherFun a t * rademacherFun b t * rademacherFun c t * rademacherFun d t) =
                      fun t => (rademacherFun b t * rademacherFun c t * rademacherFun d t) * rademacherFun a t := by
                    funext t; ring
                  rw [hrew]; exact hmax_case b c d a (by omega) (by omega) (by omega)
              · rcases le_total a c with hac' | hca'
                · have hrew : (fun t => rademacherFun a t * rademacherFun b t * rademacherFun c t * rademacherFun d t) =
                      fun t => (rademacherFun a t * rademacherFun b t * rademacherFun d t) * rademacherFun c t := by
                    funext t; ring
                  rw [hrew]; exact hmax_case a b d c (by omega) (by omega) (by omega)
                · have hrew : (fun t => rademacherFun a t * rademacherFun b t * rademacherFun c t * rademacherFun d t) =
                      fun t => (rademacherFun b t * rademacherFun c t * rademacherFun d t) * rademacherFun a t := by
                    funext t; ring
                  rw [hrew]; exact hmax_case b c d a (by omega) (by omega) (by omega)

private lemma integrable_lincomb (F : Finset ℕ) (c : ℕ → ℝ) (m : ℕ) :
    Integrable (fun t => (∑ n ∈ F, c n * rademacherFun n t) ^ m) μ := by
  have hm : Measurable (fun t => (∑ n ∈ F, c n * rademacherFun n t) ^ m) :=
    (Finset.measurable_sum F (fun n _ => measurable_const.mul (measurable_rademacherFun n))).pow_const m
  refine integrable_of_bounded_measurable hm (C := (∑ n ∈ F, |c n|) ^ m) (fun t => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  gcongr
  calc
    |∑ n ∈ F, c n * rademacherFun n t| ≤ ∑ n ∈ F, |c n * rademacherFun n t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n ∈ F, |c n| := by
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [abs_mul, abs_rademacherFun, mul_one]

private lemma integral_sq_lincomb (F : Finset ℕ) (c : ℕ → ℝ) :
    ∫ t, (∑ n ∈ F, c n * rademacherFun n t) ^ 2 ∂μ = ∑ n ∈ F, (c n) ^ 2 := by
  have hexp : (fun t => (∑ n ∈ F, c n * rademacherFun n t) ^ 2) =
      fun t => ∑ i ∈ F, ∑ j ∈ F, (c i * c j) * (rademacherFun i t * rademacherFun j t) := by
    funext t
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [hexp, integral_finsetSum]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [integral_finsetSum]
    · have hinner : ∑ j ∈ F, ∫ t, (c i * c j) * (rademacherFun i t * rademacherFun j t) ∂μ =
          ∑ j ∈ F, (if i = j then (c i) ^ 2 else 0) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [integral_const_mul, integral_rademacher_mul]
        split_ifs with h
        · subst h; ring
        · ring
      rw [hinner, Finset.sum_ite_eq F i]
      simp [hi]
    · intro j _
      exact integrable_of_bounded_measurable
        (measurable_const.mul ((measurable_rademacherFun i).mul (measurable_rademacherFun j)))
        (C := |c i * c j|) (fun t => by
          simp only [Real.norm_eq_abs, abs_mul, abs_rademacherFun, mul_one, le_refl])
  · intro i _
    exact integrable_finsetSum F (fun j _ =>
      integrable_of_bounded_measurable
        (measurable_const.mul ((measurable_rademacherFun i).mul (measurable_rademacherFun j)))
        (C := |c i * c j|) (fun t => by
          simp only [Real.norm_eq_abs, abs_mul, abs_rademacherFun, mul_one, le_refl]))

private lemma integral_pow4_lincomb (F : Finset ℕ) (c : ℕ → ℝ) :
    ∫ t, (∑ n ∈ F, c n * rademacherFun n t) ^ 4 ∂μ ≤ 3 * (∑ n ∈ F, (c n) ^ 2) ^ 2 := by
  have hint4 : ∀ a b c' d : ℕ,
      Integrable (fun t => (c a * c b * c c' * c d) *
        (rademacherFun a t * rademacherFun b t * rademacherFun c' t * rademacherFun d t)) μ := by
    intro a b c' d
    exact integrable_of_bounded_measurable
      (measurable_const.mul ((((measurable_rademacherFun a).mul (measurable_rademacherFun b)).mul
        (measurable_rademacherFun c')).mul (measurable_rademacherFun d)))
      (C := |c a * c b * c c' * c d|) (fun t => by
        simp only [Real.norm_eq_abs, abs_mul, abs_rademacherFun, mul_one, le_refl])
  have hexp : (fun t => (∑ n ∈ F, c n * rademacherFun n t) ^ 4) =
      fun t => ∑ a ∈ F, ∑ b ∈ F, ∑ c' ∈ F, ∑ d ∈ F,
        (c a * c b * c c' * c d) *
          (rademacherFun a t * rademacherFun b t * rademacherFun c' t * rademacherFun d t) := by
    funext t
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun c' _ => Finset.sum_congr rfl (fun d _ => by ring))))
  rw [hexp, integral_finsetSum]
  · have hstep : ∀ a ∈ F,
        ∫ t, (∑ b ∈ F, ∑ c' ∈ F, ∑ d ∈ F, (c a * c b * c c' * c d) *
          (rademacherFun a t * rademacherFun b t * rademacherFun c' t * rademacherFun d t)) ∂μ ≤
        ∑ b ∈ F, ∑ c' ∈ F, ∑ d ∈ F,
          ((if a = b ∧ c' = d then (c a) ^ 2 * (c c') ^ 2 else 0) +
           (if a = c' ∧ b = d then (c a) ^ 2 * (c b) ^ 2 else 0) +
           (if a = d ∧ b = c' then (c a) ^ 2 * (c b) ^ 2 else 0)) := by
      intro a _
      rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ (fun c' _ =>
        integrable_finsetSum _ (fun d _ => hint4 a b c' d)))]
      refine Finset.sum_le_sum (fun b _ => ?_)
      rw [integral_finsetSum _ (fun c' _ => integrable_finsetSum _ (fun d _ => hint4 a b c' d))]
      refine Finset.sum_le_sum (fun c' _ => ?_)
      rw [integral_finsetSum _ (fun d _ => hint4 a b c' d)]
      refine Finset.sum_le_sum (fun d _ => ?_)
      rw [integral_const_mul, integral_rademacher_four]
      by_cases h1 : a = b ∧ c' = d
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [true_and, true_or, ↓reduceIte, mul_one]
        have hnn1 : 0 ≤ (if a = c' ∧ a = c' then c a ^ 2 * c a ^ 2 else 0) := by split_ifs <;> positivity
        have hnn2 : 0 ≤ (if a = c' ∧ a = c' then c a ^ 2 * c a ^ 2 else 0) := by split_ifs <;> positivity
        have hsq : c a * c a * c c' * c c' = c a ^ 2 * c c' ^ 2 := by ring
        nlinarith
      · by_cases h2 : a = c' ∧ b = d
        · rcases h2 with ⟨rfl, rfl⟩
          simp only [h1, false_or, true_and, true_or, ↓reduceIte, mul_one, zero_add]
          have hnn : 0 ≤ (if a = b ∧ b = a then c a ^ 2 * c b ^ 2 else 0) := by split_ifs <;> positivity
          have hsq : c a * c b * c a * c b = c a ^ 2 * c b ^ 2 := by ring
          nlinarith
        · by_cases h3 : a = d ∧ b = c'
          · rcases h3 with ⟨rfl, rfl⟩
            simp only [h1, false_or, true_and, ↓reduceIte, mul_one, zero_add]
            have hsq : c a * c b * c b * c a = c a ^ 2 * c b ^ 2 := by ring
            linarith
          · simp [h1, h2, h3]
    calc
      ∑ a ∈ F, ∫ t, (∑ b ∈ F, ∑ c' ∈ F, ∑ d ∈ F, (c a * c b * c c' * c d) *
          (rademacherFun a t * rademacherFun b t * rademacherFun c' t * rademacherFun d t)) ∂μ
          ≤ ∑ a ∈ F, ∑ b ∈ F, ∑ c' ∈ F, ∑ d ∈ F,
              ((if a = b ∧ c' = d then (c a) ^ 2 * (c c') ^ 2 else 0) +
               (if a = c' ∧ b = d then (c a) ^ 2 * (c b) ^ 2 else 0) +
               (if a = d ∧ b = c' then (c a) ^ 2 * (c b) ^ 2 else 0)) :=
            Finset.sum_le_sum hstep
      _ = 3 * (∑ n ∈ F, (c n) ^ 2) ^ 2 := by
            simp only [Finset.sum_add_distrib]
            have hS1 : ∑ a ∈ F, ∑ b ∈ F, ∑ c' ∈ F, ∑ d ∈ F,
                (if a = b ∧ c' = d then c a ^ 2 * c c' ^ 2 else 0) = (∑ n ∈ F, c n ^ 2) ^ 2 := by
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun a ha => ?_)
              have hinner : ∀ b ∈ F, ∑ c' ∈ F, ∑ d ∈ F,
                  (if a = b ∧ c' = d then c a ^ 2 * c c' ^ 2 else 0) =
                  if a = b then c a ^ 2 * ∑ c' ∈ F, c c' ^ 2 else 0 := by
                intro b _
                by_cases hab : a = b
                · simp only [hab, true_and, ↓reduceIte, Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun c' hc' => ?_)
                  rw [Finset.sum_ite_eq F c']
                  simp [hc']
                · simp [hab]
              rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq F a]
              simp [ha]
            have hS2 : ∑ a ∈ F, ∑ b ∈ F, ∑ c' ∈ F, ∑ d ∈ F,
                (if a = c' ∧ b = d then c a ^ 2 * c b ^ 2 else 0) = (∑ n ∈ F, c n ^ 2) ^ 2 := by
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun a ha => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun b hb => ?_)
              have hinner : ∀ c' ∈ F, ∑ d ∈ F,
                  (if a = c' ∧ b = d then c a ^ 2 * c b ^ 2 else 0) =
                  if a = c' then c a ^ 2 * c b ^ 2 else 0 := by
                intro c' _
                by_cases hac : a = c'
                · simp only [hac, true_and, ↓reduceIte]
                  rw [Finset.sum_ite_eq F b]
                  simp [hb]
                · simp [hac]
              rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq F a]
              simp [ha]
            have hS3 : ∑ a ∈ F, ∑ b ∈ F, ∑ c' ∈ F, ∑ d ∈ F,
                (if a = d ∧ b = c' then c a ^ 2 * c b ^ 2 else 0) = (∑ n ∈ F, c n ^ 2) ^ 2 := by
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun a ha => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun b hb => ?_)
              have hinner : ∀ c' ∈ F, ∑ d ∈ F,
                  (if a = d ∧ b = c' then c a ^ 2 * c b ^ 2 else 0) =
                  if b = c' then c a ^ 2 * c b ^ 2 else 0 := by
                intro c' _
                by_cases hbc : b = c'
                · simp only [hbc, and_true, ↓reduceIte]
                  rw [Finset.sum_ite_eq F a]
                  simp [ha]
                · simp [hbc]
              rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq F b]
              simp [hb]
            rw [hS1, hS2, hS3]
            ring
  · intro a _
    exact integrable_finsetSum _ (fun b _ => integrable_finsetSum _ (fun c' _ =>
      integrable_finsetSum _ (fun d _ => hint4 a b c' d)))

private lemma khintchine_lincomb (F : Finset ℕ) (c : ℕ → ℝ) :
    ∑ n ∈ F, (c n) ^ 2 ≤ 3 * (∫ t, |∑ n ∈ F, c n * rademacherFun n t| ∂μ) ^ 2 := by
  let p : ℝ → ℝ := fun t => ∑ n ∈ F, c n * rademacherFun n t
  set I1 : ℝ := ∫ t, |p t| ∂μ
  set I2 : ℝ := ∫ t, (p t) ^ 2 ∂μ
  set I4 : ℝ := ∫ t, (p t) ^ 4 ∂μ
  have hI2_eq : I2 = ∑ n ∈ F, (c n) ^ 2 := integral_sq_lincomb F c
  have hI4_le : I4 ≤ 3 * I2 ^ 2 := by
    rw [hI2_eq]
    exact integral_pow4_lincomb F c
  rw [← hI2_eq]
  have hI2_nn : 0 ≤ I2 := by rw [hI2_eq]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hI2_0 : I2 = 0
  · rw [hI2_0]; positivity
  · have hI2_pos : 0 < I2 := lt_of_le_of_ne hI2_nn (Ne.symm hI2_0)
    let lam : ℝ := Real.sqrt (3 * I2)
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by linarith)
    have hlam_sq : lam ^ 2 = 3 * I2 := Real.sq_sqrt (by linarith)
    have hpoly : ∀ x l : ℝ, 0 ≤ x → 0 < l → 3 * x ^ 2 ≤ 2 * l * x + l⁻¹ ^ 2 * x ^ 4 := by
      intro x l hx hl
      have hl_ne : l ≠ 0 := ne_of_gt hl
      have hdiff : 2 * l * x + l⁻¹ ^ 2 * x ^ 4 - 3 * x ^ 2 =
          x * l⁻¹ ^ 2 * (x - l) ^ 2 * (x + 2 * l) := by
        field_simp
        ring
      have hnn : 0 ≤ x * l⁻¹ ^ 2 * (x - l) ^ 2 * (x + 2 * l) :=
        mul_nonneg (mul_nonneg (mul_nonneg hx (sq_nonneg _)) (sq_nonneg _)) (by linarith)
      linarith
    have hpt : ∀ t : ℝ, 3 * (p t) ^ 2 ≤ 2 * lam * |p t| + lam⁻¹ ^ 2 * (p t) ^ 4 := by
      intro t
      have hsq : (p t) ^ 2 = |p t| ^ 2 := (sq_abs _).symm
      have hp4 : (p t) ^ 4 = |p t| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, ← pow_mul]
      rw [hsq, hp4]
      exact hpoly |p t| lam (abs_nonneg _) hlam_pos
    have hint1 : Integrable (fun t => |p t|) μ := by
      simpa [p, Real.norm_eq_abs] using (integrable_lincomb F c 1).norm
    have hint2 : Integrable (fun t => (p t) ^ 2) μ := integrable_lincomb F c 2
    have hint4 : Integrable (fun t => (p t) ^ 4) μ := integrable_lincomb F c 4
    have hint_ineq : 3 * I2 ≤ 2 * lam * I1 + lam⁻¹ ^ 2 * I4 := by
      have hint_rhs : Integrable (fun t => 2 * lam * |p t| + lam⁻¹ ^ 2 * (p t) ^ 4) μ :=
        (hint1.const_mul (2 * lam)).add (hint4.const_mul (lam⁻¹ ^ 2))
      have hle := integral_mono (hint2.const_mul 3) hint_rhs hpt
      rw [integral_const_mul, integral_add (hint1.const_mul _) (hint4.const_mul _),
        integral_const_mul, integral_const_mul] at hle
      exact hle
    have hterm : lam⁻¹ ^ 2 * I4 ≤ I2 := by
      have h1 : lam⁻¹ ^ 2 * I4 ≤ lam⁻¹ ^ 2 * (3 * I2 ^ 2) :=
        mul_le_mul_of_nonneg_left hI4_le (sq_nonneg _)
      have h2 : lam⁻¹ ^ 2 * (3 * I2 ^ 2) = I2 := by
        rw [inv_pow, hlam_sq]
        have : 3 * I2 ≠ 0 := by linarith
        field_simp
      linarith
    have hI2_le_lam : I2 ≤ lam * I1 := by linarith
    have hsq_le : I2 ^ 2 ≤ (lam * I1) ^ 2 := by
      have hI1_nn : 0 ≤ I1 := integral_nonneg (fun _ => abs_nonneg _)
      nlinarith
    have hsq2 : I2 ^ 2 ≤ 3 * I2 * I1 ^ 2 := by
      calc
        I2 ^ 2 ≤ (lam * I1) ^ 2 := hsq_le
        _ = lam ^ 2 * I1 ^ 2 := by ring
        _ = 3 * I2 * I1 ^ 2 := by rw [hlam_sq]
    nlinarith

private lemma l1_le_l2_lincomb (F : Finset ℕ) (c : ℕ → ℝ) :
    (∫ t, |∑ n ∈ F, c n * rademacherFun n t| ∂μ) ^ 2 ≤ ∑ n ∈ F, (c n) ^ 2 := by
  have : IsProbabilityMeasure μ := prob_μ
  let p : ℝ → ℝ := fun t => ∑ n ∈ F, c n * rademacherFun n t
  set I1 : ℝ := ∫ t, |p t| ∂μ
  set I2 : ℝ := ∫ t, (p t) ^ 2 ∂μ
  rw [← integral_sq_lincomb F c]
  have hI1_nn : 0 ≤ I1 := integral_nonneg (fun _ => abs_nonneg _)
  by_cases hI1_0 : I1 = 0
  · rw [hI1_0, zero_pow two_ne_zero]
    exact integral_nonneg (fun _ => sq_nonneg _)
  · have hI1_pos : 0 < I1 := lt_of_le_of_ne hI1_nn (Ne.symm hI1_0)
    have hpt : ∀ t : ℝ, 2 * I1 * |p t| ≤ I1 ^ 2 + (p t) ^ 2 := by
      intro t
      have h1 : 0 ≤ (I1 - |p t|) ^ 2 := sq_nonneg _
      have h2 : |p t| ^ 2 = (p t) ^ 2 := sq_abs _
      nlinarith
    have hint1 : Integrable (fun t => |p t|) μ := by
      simpa [p, Real.norm_eq_abs] using (integrable_lincomb F c 1).norm
    have hint2 : Integrable (fun t => (p t) ^ 2) μ := integrable_lincomb F c 2
    have hint_rhs : Integrable (fun t => I1 ^ 2 + (p t) ^ 2) μ :=
      (integrable_const (I1 ^ 2)).add hint2
    have hle := integral_mono (hint1.const_mul (2 * I1)) hint_rhs hpt
    rw [integral_const_mul, integral_add (integrable_const _) hint2, integral_const,
      probReal_univ, one_smul] at hle
    linarith

private noncomputable def rcoeff (n : ℕ) (f : Lp ℝ 1 μ) : ℝ :=
  ∫ t, f t * rademacherFun n t ∂μ

private lemma integrable_lp_mul_rademacher (n : ℕ) (f : Lp ℝ 1 μ) :
    Integrable (fun t => f t * rademacherFun n t) μ := by
  have hf : Integrable (f : ℝ → ℝ) μ := L1.integrable_coeFn f
  refine Integrable.mono' hf.norm
    (hf.aestronglyMeasurable.mul (measurable_rademacherFun n).aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_rademacherFun, mul_one, Real.norm_eq_abs]

private lemma abs_rcoeff_sub_le (n : ℕ) (f g : Lp ℝ 1 μ) :
    |rcoeff n f - rcoeff n g| ≤ ‖f - g‖ := by
  rw [rcoeff, rcoeff, ← integral_sub (integrable_lp_mul_rademacher n f)
    (integrable_lp_mul_rademacher n g)]
  have hae : (fun t => f t * rademacherFun n t - g t * rademacherFun n t) =ᵐ[μ]
      fun t => ((f - g : Lp ℝ 1 μ) t) * rademacherFun n t := by
    filter_upwards [Lp.coeFn_sub f g] with t ht
    rw [ht, Pi.sub_apply, sub_mul]
  rw [integral_congr_ae hae, L1.norm_eq_integral_norm]
  calc
    |∫ t, (f - g : Lp ℝ 1 μ) t * rademacherFun n t ∂μ|
        ≤ ∫ t, |(f - g : Lp ℝ 1 μ) t * rademacherFun n t| ∂μ := abs_integral_le_integral_abs
    _ = ∫ t, ‖(f - g : Lp ℝ 1 μ) t‖ ∂μ := by
          refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
          dsimp only
          rw [abs_mul, abs_rademacherFun, mul_one, Real.norm_eq_abs]

private lemma coeFn_finset_sum_rademacher (F : Finset ℕ) (c : ℕ → ℝ) :
    ((∑ n ∈ F, c n • rademacher n : Lp ℝ 1 μ) : ℝ → ℝ) =ᵐ[μ]
      fun t => ∑ n ∈ F, c n * rademacherFun n t := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 1 μ] with t ht
    exact ht
  | insert a s ha ih =>
    have hsum : (∑ n ∈ insert a s, c n • rademacher n : Lp ℝ 1 μ) =
        c a • rademacher a + ∑ n ∈ s, c n • rademacher n := Finset.sum_insert ha
    rw [hsum]
    filter_upwards [Lp.coeFn_add (c a • rademacher a) (∑ n ∈ s, c n • rademacher n),
      Lp.coeFn_smul (c a) (rademacher a), rademacher_coeFn_ae a, ih] with t hadd hsmul hrad hs
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hrad, hs, Finset.sum_insert ha]

private lemma rcoeff_finset_sum (F : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) :
    rcoeff k (∑ n ∈ F, c n • rademacher n) = if k ∈ F then c k else 0 := by
  rw [rcoeff]
  have hae : (fun t => (∑ n ∈ F, c n • rademacher n : Lp ℝ 1 μ) t * rademacherFun k t) =ᵐ[μ]
      fun t => ∑ n ∈ F, c n * (rademacherFun n t * rademacherFun k t) := by
    filter_upwards [coeFn_finset_sum_rademacher F c] with t ht
    rw [ht, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n _ => by ring)
  rw [integral_congr_ae hae, integral_finsetSum]
  · have hterm : ∀ n ∈ F, ∫ t, c n * (rademacherFun n t * rademacherFun k t) ∂μ =
        if n = k then c n else 0 := by
      intro n _
      rw [integral_const_mul, integral_rademacher_mul]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm]
    by_cases hk : k ∈ F
    · simp [hk]
    · simp [hk]
  · intro n _
    exact integrable_of_bounded_measurable
      (measurable_const.mul ((measurable_rademacherFun n).mul (measurable_rademacherFun k)))
      (C := |c n|) (fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_rademacherFun, abs_rademacherFun]
        simp)

private lemma mem_span_rademacher_iff {q : Lp ℝ 1 μ}
    (hq : q ∈ Submodule.span ℝ (Set.range rademacher)) :
    ∃ (F : Finset ℕ) (c : ℕ → ℝ), q = ∑ n ∈ F, c n • rademacher n := by
  rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hq with ⟨d, rfl⟩
  exact ⟨d.support, d, rfl⟩

private lemma exists_rcoeff_ne_zero {f : Lp ℝ 1 μ} (hf : f ∈ rademacherSpan) (hfn : ‖f‖ = 1) :
    ∃ k : ℕ, rcoeff k f ≠ 0 := by
  by_contra hall
  push Not at hall
  have hcl : f ∈ closure (Submodule.span ℝ (Set.range rademacher) : Set (Lp ℝ 1 μ)) := hf
  rcases Metric.mem_closure_iff.mp hcl (1 / 10 : ℝ) (by norm_num) with ⟨q, hq_span, hqf_dist⟩
  have hqf : ‖q - f‖ < 1 / 10 := by
    rw [dist_eq_norm, norm_sub_rev] at hqf_dist
    exact hqf_dist
  rcases mem_span_rademacher_iff hq_span with ⟨F, a, rfl⟩
  have hq_norm_gt : (9 / 10 : ℝ) < ‖∑ n ∈ F, a n • rademacher n‖ := by
    have htri := norm_sub_norm_le f (∑ n ∈ F, a n • rademacher n)
    rw [hfn, norm_sub_rev] at htri
    linarith
  have hq_l1 : ‖∑ n ∈ F, a n • rademacher n‖ = ∫ t, |∑ n ∈ F, a n * rademacherFun n t| ∂μ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_finset_sum_rademacher F a] with t ht
    rw [ht, Real.norm_eq_abs]
  have hsum_gt : (81 / 100 : ℝ) < ∑ n ∈ F, (a n) ^ 2 := by
    have h1 : (9 / 10 : ℝ) ^ 2 < (∫ t, |∑ n ∈ F, a n * rademacherFun n t| ∂μ) ^ 2 := by
      rw [← hq_l1]
      nlinarith
    have h2 := l1_le_l2_lincomb F a
    linarith
  -- Now approximate f closely enough so that coeff n q' is close to coeff n f = 0 for all n in F
  have happrox : ∀ ε > (0 : ℝ), ∑ n ∈ F, (a n) ^ 2 ≤ 3 * (1 / 10 + ε) ^ 2 +
      (F.card : ℝ) * (ε ^ 2 + 2 * ε * (∑ n ∈ F, |a n|)) := by
    intro ε hε
    rcases Metric.mem_closure_iff.mp hcl ε hε with ⟨q', hq'_span, hq'f_dist⟩
    have hq'f : ‖q' - f‖ < ε := by
      rw [dist_eq_norm, norm_sub_rev] at hq'f_dist
      exact hq'f_dist
    rcases mem_span_rademacher_iff hq'_span with ⟨G, b, rfl⟩
    classical
    let H : Finset ℕ := F ∪ G
    let a' : ℕ → ℝ := fun n => if n ∈ F then a n else 0
    let b' : ℕ → ℝ := fun n => if n ∈ G then b n else 0
    have hdiff_eq : (∑ n ∈ G, b n • rademacher n) - (∑ n ∈ F, a n • rademacher n) =
        ∑ n ∈ H, (b' n - a' n) • rademacher n := by
      have hG : (∑ n ∈ G, b n • rademacher n : Lp ℝ 1 μ) = ∑ n ∈ H, b' n • rademacher n := by
        rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := F) (s₂ := G))]
        · refine Finset.sum_congr rfl (fun n hn => by simp [b', hn])
        · intro n _ hnG; simp [b', hnG]
      have hF : (∑ n ∈ F, a n • rademacher n : Lp ℝ 1 μ) = ∑ n ∈ H, a' n • rademacher n := by
        rw [← Finset.sum_subset (Finset.subset_union_left (s₁ := F) (s₂ := G))]
        · refine Finset.sum_congr rfl (fun n hn => by simp [a', hn])
        · intro n _ hnF; simp [a', hnF]
      rw [hG, hF, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun n _ => by rw [sub_smul])
    have hdiff_norm : ‖(∑ n ∈ G, b n • rademacher n) - (∑ n ∈ F, a n • rademacher n)‖ < 1 / 10 + ε := by
      have htri : ‖(∑ n ∈ G, b n • rademacher n) - (∑ n ∈ F, a n • rademacher n)‖ ≤
          ‖(∑ n ∈ G, b n • rademacher n) - f‖ + ‖f - (∑ n ∈ F, a n • rademacher n)‖ := by
        have : (∑ n ∈ G, b n • rademacher n) - (∑ n ∈ F, a n • rademacher n) =
            ((∑ n ∈ G, b n • rademacher n) - f) + (f - (∑ n ∈ F, a n • rademacher n)) := by abel
        rw [this]
        exact norm_add_le _ _
      rw [norm_sub_rev f] at htri
      linarith
    have hkh : ∑ n ∈ F, (b' n - a n) ^ 2 ≤ 3 * (1 / 10 + ε) ^ 2 := by
      have hsub : ∑ n ∈ F, (b' n - a n) ^ 2 ≤ ∑ n ∈ H, (b' n - a' n) ^ 2 := by
        calc
          ∑ n ∈ F, (b' n - a n) ^ 2 = ∑ n ∈ F, (b' n - a' n) ^ 2 :=
            Finset.sum_congr rfl (fun n hn => by simp [a', hn])
          _ ≤ ∑ n ∈ H, (b' n - a' n) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => sq_nonneg _)
      have hkhH := khintchine_lincomb H (fun n => b' n - a' n)
      have hl1H : ∫ t, |∑ n ∈ H, (b' n - a' n) * rademacherFun n t| ∂μ =
          ‖(∑ n ∈ G, b n • rademacher n) - (∑ n ∈ F, a n • rademacher n)‖ := by
        rw [hdiff_eq, L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_finset_sum_rademacher H (fun n => b' n - a' n)] with t ht
        rw [ht, Real.norm_eq_abs]
      rw [hl1H] at hkhH
      have hsq : ‖(∑ n ∈ G, b n • rademacher n) - (∑ n ∈ F, a n • rademacher n)‖ ^ 2 ≤
          (1 / 10 + ε) ^ 2 := by
        have hnn : 0 ≤ ‖(∑ n ∈ G, b n • rademacher n) - (∑ n ∈ F, a n • rademacher n)‖ := norm_nonneg _
        nlinarith
      linarith
    have hb'_small : ∀ n ∈ F, |b' n| ≤ ε := by
      intro n _
      have hrc : rcoeff n (∑ m ∈ G, b m • rademacher m) = b' n := rcoeff_finset_sum G b n
      have hle := abs_rcoeff_sub_le n (∑ m ∈ G, b m • rademacher m) f
      rw [hrc, hall n, sub_zero] at hle
      linarith
    have hterm_le : ∀ n ∈ F, (a n) ^ 2 ≤ (b' n - a n) ^ 2 + (ε ^ 2 + 2 * ε * (∑ m ∈ F, |a m|)) := by
      intro n hn
      have h1 : |b' n| ≤ ε := hb'_small n hn
      have h2 : |a n| ≤ ∑ m ∈ F, |a m| :=
        Finset.single_le_sum (f := fun m => |a m|) (fun _ _ => abs_nonneg _) hn
      have h3 : 2 * b' n * a n ≤ 2 * |b' n| * |a n| := by
        have : b' n * a n ≤ |b' n * a n| := le_abs_self _
        rw [abs_mul] at this
        linarith
      have h4 : 2 * |b' n| * |a n| ≤ 2 * ε * (∑ m ∈ F, |a m|) := by
        have hnn : 0 ≤ |b' n| := abs_nonneg _
        have hnn2 : 0 ≤ |a n| := abs_nonneg _
        nlinarith
      have h5 : (b' n) ^ 2 ≤ ε ^ 2 := by
        have : (b' n) ^ 2 = |b' n| ^ 2 := (sq_abs _).symm
        rw [this]
        nlinarith [abs_nonneg (b' n)]
      nlinarith
    calc
      ∑ n ∈ F, (a n) ^ 2
          ≤ ∑ n ∈ F, ((b' n - a n) ^ 2 + (ε ^ 2 + 2 * ε * (∑ m ∈ F, |a m|))) :=
            Finset.sum_le_sum hterm_le
      _ = ∑ n ∈ F, (b' n - a n) ^ 2 + (F.card : ℝ) * (ε ^ 2 + 2 * ε * (∑ m ∈ F, |a m|)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (1 / 10 + ε) ^ 2 + (F.card : ℝ) * (ε ^ 2 + 2 * ε * (∑ m ∈ F, |a m|)) := by
            linarith
  -- Choose ε small enough to contradict 81/100 < ∑ (a n)^2
  let M : ℝ := (F.card : ℝ) * (1 + 2 * ∑ n ∈ F, |a n|) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ n ∈ F, |a n| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    positivity
  let ε : ℝ := min (1 / 10) (1 / (10 * M))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le1 : ε ≤ 1 / 10 := min_le_left _ _
  have hε_le2 : ε ≤ 1 / (10 * M) := min_le_right _ _
  have hε_le_one : ε ≤ 1 := by linarith
  have hε_sq_le : ε ^ 2 ≤ ε := by nlinarith
  have hM_bound : (F.card : ℝ) * (ε ^ 2 + 2 * ε * (∑ n ∈ F, |a n|)) ≤ 1 / 10 := by
    have hnn : 0 ≤ ∑ n ∈ F, |a n| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have h1 : (F.card : ℝ) * (ε ^ 2 + 2 * ε * (∑ n ∈ F, |a n|)) ≤ ε * M := by
      have hcard_nn : (0 : ℝ) ≤ (F.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2 : ε * M ≤ 1 / 10 := by
      calc
        ε * M ≤ (1 / (10 * M)) * M := mul_le_mul_of_nonneg_right hε_le2 (le_of_lt hM_pos)
        _ = 1 / 10 := by field_simp
    linarith
  have hfinal := happrox ε hε_pos
  have h3_bound : 3 * (1 / 10 + ε) ^ 2 ≤ 3 * (2 / 10) ^ 2 := by nlinarith
  linarith

private lemma rademacherFun_reflect_gt {k m n : ℕ} (hkn : k < n) {t : ℝ}
    (ht : t ∈ dyadic k m)
    (hnot_int : ∀ a : ℕ, (2 : ℝ) ^ n * t ≠ (a : ℝ)) :
    rademacherFun n (((2 * m + 1 : ℝ) / (2 : ℝ) ^ k) - t) = - rademacherFun n t := by
  set j := n - k
  have hj1 : 1 ≤ j := by omega
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ j * (2 : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt hkn)]
  have hsum_eq : (2 : ℝ) ^ n * t + (2 : ℝ) ^ n * (((2 * m + 1 : ℝ) / (2 : ℝ) ^ k) - t) =
      ((2 ^ j * (2 * m + 1) : ℕ) : ℝ) := by
    rw [hpow]
    push_cast
    have hpk : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
    ring
  have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) ht.1
  have hst_pos : 0 < ((2 * m + 1 : ℝ) / (2 : ℝ) ^ k) - t := by
    have hlt := ht.2
    have hpk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h1 : ((m : ℝ) + 1) / (2 : ℝ) ^ k ≤ (2 * m + 1 : ℝ) / (2 : ℝ) ^ k := by
      gcongr; linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith
  set x := (2 : ℝ) ^ n * t
  set y := (2 : ℝ) ^ n * (((2 * m + 1 : ℝ) / (2 : ℝ) ^ k) - t)
  set N := 2 ^ j * (2 * m + 1)
  have hx_pos : 0 ≤ x := by positivity
  have hy_pos : 0 ≤ y := by positivity
  have hfx_le : (Nat.floor x : ℝ) < x :=
    lt_of_le_of_ne (Nat.floor_le hx_pos) (Ne.symm (hnot_int (Nat.floor x)))
  have hx_lt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
  have hfy_eq : Nat.floor y = N - 1 - Nat.floor x := by
    have hN_gt : Nat.floor x < N := by
      have : (Nat.floor x : ℝ) < (N : ℝ) := by linarith
      exact_mod_cast this
    apply (Nat.floor_eq_iff hy_pos).mpr
    have hcast : ((N - 1 - Nat.floor x : ℕ) : ℝ) = (N : ℝ) - 1 - (Nat.floor x : ℝ) := by
      have h1 : Nat.floor x ≤ N - 1 := by omega
      rw [Nat.cast_sub h1, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [hcast]
    constructor <;> linarith
  have hN_even : N % 2 = 0 := by
    have h2j : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega : j ≠ 0)
    rcases h2j with ⟨r, hr⟩
    have : N = 2 * (r * (2 * m + 1)) := by dsimp [N]; rw [hr]; ring
    omega
  have hN_pos : 1 ≤ N := by
    have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have : 1 ≤ 2 * m + 1 := by omega
    dsimp [N]
    exact Nat.mul_pos (by omega) (by omega)
  have hfx_lt_N : Nat.floor x < N := by
    have : (Nat.floor x : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this
  have hparity : (Nat.floor y) % 2 ≠ (Nat.floor x) % 2 := by
    rw [hfy_eq]
    omega
  unfold rademacherFun
  change (if Nat.floor y % 2 = 0 then (1 : ℝ) else -1) =
    -(if Nat.floor x % 2 = 0 then (1 : ℝ) else -1)
  have hmodx : Nat.floor x % 2 = 0 ∨ Nat.floor x % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  have hmody : Nat.floor y % 2 = 0 ∨ Nat.floor y % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  rcases hmodx with hx0 | hx1 <;> rcases hmody with hy0 | hy1
  · exact absurd (hy0.trans hx0.symm) hparity
  · simp [hx0, hy1]
  · simp [hx1, hy0]
  · exact absurd (hy1.trans hx1.symm) hparity

private lemma supportMeasure_ge_half {f : Lp ℝ 1 μ} (hf : f ∈ rademacherSpan) (hfn : ‖f‖ = 1) :
    (1 / 2 : ℝ≥0∞) ≤ supportMeasure f := by
  classical
  have hex : ∃ k : ℕ, rcoeff k f ≠ 0 := exists_rcoeff_ne_zero hf hfn
  let k : ℕ := Nat.find hex
  have hck_ne : rcoeff k f ≠ 0 := Nat.find_spec hex
  have hlt_zero : ∀ n < k, rcoeff n f = 0 := fun n hnk => by
    by_contra hne
    exact Nat.find_min hex hnk hne
  have hcl : f ∈ closure (Submodule.span ℝ (Set.range rademacher) : Set (Lp ℝ 1 μ)) := hf
  have hJm_bound : ∀ m ∈ Finset.range (2 ^ k),
      ENNReal.ofReal (1 / (2 : ℝ) ^ k) ≤ 2 * μ (dyadic k m ∩ {t | f t ≠ 0}) := by
    intro m hm
    have hm_lt : m < 2 ^ k := Finset.mem_range.mp hm
    let c : ℝ := (2 * (m : ℝ) + 1) / (2 : ℝ) ^ k
    let σ : ℝ → ℝ := fun t => c - t
    have hσ_mp : MeasurePreserving σ volume volume := Measure.measurePreserving_sub_left volume c
    have hσ_emb : MeasurableEmbedding σ :=
      (Homeomorph.subLeft c).toMeasurableEquiv.measurableEmbedding
    have hσ_pre : σ ⁻¹' dyadic k m = dyadic k m := by
      ext t
      simp only [Set.mem_preimage, dyadic, Set.mem_Ioo, σ, c]
      have hpk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
        · have hadd : (m : ℝ) / (2 : ℝ) ^ k + ((m : ℝ) + 1) / (2 : ℝ) ^ k =
              (2 * (m : ℝ) + 1) / (2 : ℝ) ^ k := by ring
          linarith
    -- Show ∫_{dyadic k m} |(f t + f (σ t)) - 2 * rcoeff k f * rademacherFun k t| = 0
    have htarget_int : IntegrableOn (fun t => |(f t + f (σ t)) - 2 * rcoeff k f * rademacherFun k t|)
        (dyadic k m) volume := by
      have hf_on : IntegrableOn (f : ℝ → ℝ) (dyadic k m) volume := by
        have h1 := (L1.integrable_coeFn f).integrableOn (s := dyadic k m)
        rw [IntegrableOn, μ_restrict_dyadic hm_lt] at h1
        exact h1
      have hfσ_on : IntegrableOn (fun t => f (σ t)) (dyadic k m) volume := by
        have hmp_res : MeasurePreserving σ (volume.restrict (dyadic k m)) (volume.restrict (dyadic k m)) := by
          have := hσ_mp.restrict_preimage_emb hσ_emb (dyadic k m)
          rwa [hσ_pre] at this
        exact hmp_res.integrable_comp_emb hσ_emb |>.mpr hf_on
      have hrk_on : IntegrableOn (fun t => 2 * rcoeff k f * rademacherFun k t) (dyadic k m) volume := by
        have h1 : Integrable (fun t => 2 * rcoeff k f * rademacherFun k t) μ :=
          integrable_of_bounded_measurable (measurable_const.mul (measurable_rademacherFun k))
            (C := |2 * rcoeff k f|) (fun t => by
              rw [Real.norm_eq_abs, abs_mul, abs_rademacherFun, mul_one])
        have h2 := h1.integrableOn (s := dyadic k m)
        rw [IntegrableOn, μ_restrict_dyadic hm_lt] at h2
        exact h2
      exact ((hf_on.add hfσ_on).sub hrk_on).norm
    have hint_le_eps : ∀ ε > (0 : ℝ),
        ∫ t in dyadic k m, |(f t + f (σ t)) - 2 * rcoeff k f * rademacherFun k t| ∂volume ≤ ε := by
      intro ε hε
      let δ : ℝ := ε / (2 * (k : ℝ) + 4)
      have hδ_pos : 0 < δ := by positivity
      rcases Metric.mem_closure_iff.mp hcl δ hδ_pos with ⟨q, hq_span, hqf_dist⟩
      have hqf : ‖q - f‖ < δ := by
        rw [dist_eq_norm, norm_sub_rev] at hqf_dist
        exact hqf_dist
      rcases mem_span_rademacher_iff hq_span with ⟨F, a, rfl⟩
      let p : ℝ → ℝ := fun t => ∑ n ∈ F, a n * rademacherFun n t
      have hp_ae : ∀ᵐ t ∂(volume.restrict (dyadic k m)),
          p t + p (σ t) = ∑ n ∈ Finset.range (k + 1),
            2 * rcoeff n (∑ r ∈ F, a r • rademacher r) * rademacherFun n t := by
        let bad : Set ℝ := ⋃ n ∈ F, ⋃ j ∈ Finset.range (2 ^ n + 1), {(j : ℝ) / (2 : ℝ) ^ n}
        have hbad_fin : bad.Finite :=
          F.finite_toSet.biUnion (fun n _ =>
            (Finset.range (2 ^ n + 1)).finite_toSet.biUnion (fun _ _ => Set.finite_singleton _))
        have hbad_zero : volume bad = 0 := hbad_fin.measure_zero volume
        have hmem_ae : ∀ᵐ t ∂(volume.restrict (dyadic k m)), t ∈ dyadic k m ∧ t ∉ bad := by
          have h1 : ∀ᵐ t ∂(volume.restrict (dyadic k m)), t ∈ dyadic k m :=
            ae_restrict_mem measurableSet_Ioo
          have h2 : ∀ᵐ t ∂(volume.restrict (dyadic k m)), t ∉ bad := by
            rw [ae_iff]
            simp only [Classical.not_not]
            exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans (le_of_eq hbad_zero))
          exact h1.and h2
        filter_upwards [hmem_ae] with t ⟨ht, ht_not_bad⟩
        have hsum_p : p t + p (σ t) =
            ∑ n ∈ F, a n * (rademacherFun n t + rademacherFun n (σ t)) := by
          simp only [p, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun n _ => by ring)
        rw [hsum_p]
        have hterm : ∀ n ∈ F,
            a n * (rademacherFun n t + rademacherFun n (σ t)) =
              if n ≤ k then 2 * a n * rademacherFun n t else 0 := by
          intro n hn
          by_cases hnk : n ≤ k
          · simp only [hnk, ↓reduceIte]
            have hσt : σ t ∈ dyadic k m := by rwa [← hσ_pre] at ht
            rw [rademacherFun_eq_on_dyadic hnk ht, rademacherFun_eq_on_dyadic hnk hσt]
            ring
          · simp only [hnk, ↓reduceIte]
            have hkn : k < n := by omega
            have hnot_int : ∀ j : ℕ, (2 : ℝ) ^ n * t ≠ (j : ℝ) := by
              intro j hj
              have ht01 := dyadic_subset_Ioo hm_lt ht
              have hj_lt : j < 2 ^ n + 1 := by
                have h1 : (j : ℝ) < (2 : ℝ) ^ n := by
                  rw [← hj]
                  have : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
                  nlinarith [ht01.2]
                have h2 : j < 2 ^ n := by exact_mod_cast h1
                omega
              apply ht_not_bad
              refine Set.mem_biUnion hn (Set.mem_biUnion (Finset.mem_range.mpr hj_lt) ?_)
              rw [Set.mem_singleton_iff]
              have hpn : (2 : ℝ) ^ n ≠ 0 := by positivity
              rw [eq_div_iff hpn, mul_comm]
              exact hj
            have hneg := rademacherFun_reflect_gt hkn ht hnot_int
            change a n * (rademacherFun n t + rademacherFun n (((2 * (m : ℝ) + 1) / (2 : ℝ) ^ k) - t)) = 0
            rw [hneg]
            ring
        rw [Finset.sum_congr rfl hterm]
        have hfilt : ∑ n ∈ F, (if n ≤ k then 2 * a n * rademacherFun n t else 0) =
            ∑ n ∈ F.filter (· ≤ k), 2 * a n * rademacherFun n t := by
          rw [Finset.sum_filter]
        rw [hfilt]
        have hrhs : ∑ n ∈ Finset.range (k + 1),
            2 * rcoeff n (∑ r ∈ F, a r • rademacher r) * rademacherFun n t =
            ∑ n ∈ (Finset.range (k + 1)).filter (· ∈ F), 2 * a n * rademacherFun n t := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [rcoeff_finset_sum]
          split_ifs <;> ring
        rw [hrhs]
        congr 1
        ext n
        simp [and_comm]
      have hqf_on : ∫ t in dyadic k m, |f t - p t| ∂volume ≤ ‖(∑ r ∈ F, a r • rademacher r) - f‖ := by
        have h1 : ∫ t in dyadic k m, |f t - p t| ∂volume =
            ∫ t in dyadic k m, ‖((∑ r ∈ F, a r • rademacher r) - f : Lp ℝ 1 μ) t‖ ∂μ := by
          rw [μ_restrict_dyadic hm_lt]
          refine integral_congr_ae ?_
          have hae_sub : ∀ᵐ t ∂μ, ((∑ r ∈ F, a r • rademacher r) - f : Lp ℝ 1 μ) t = p t - f t := by
            filter_upwards [Lp.coeFn_sub (∑ r ∈ F, a r • rademacher r) f,
              coeFn_finset_sum_rademacher F a] with t hsub hp
            rw [hsub, Pi.sub_apply, hp]
          have hae_res : ∀ᵐ t ∂(volume.restrict (dyadic k m)),
              ((∑ r ∈ F, a r • rademacher r) - f : Lp ℝ 1 μ) t = p t - f t := by
            have := ae_restrict_of_ae_restrict_of_subset (dyadic_subset_Ioo hm_lt) hae_sub
            exact this
          filter_upwards [hae_res] with t ht
          rw [ht, Real.norm_eq_abs, abs_sub_comm]
        rw [h1, L1.norm_eq_integral_norm]
        exact setIntegral_le_integral (L1.integrable_coeFn _).norm
          (Eventually.of_forall (fun _ => norm_nonneg _))
      have hqfσ_on : ∫ t in dyadic k m, |f (σ t) - p (σ t)| ∂volume ≤
          ‖(∑ r ∈ F, a r • rademacher r) - f‖ := by
        have hcomp := hσ_mp.setIntegral_preimage_emb hσ_emb (fun t => |f t - p t|) (dyadic k m)
        rw [hσ_pre] at hcomp
        rw [hcomp]
        exact hqf_on
      have hcoeff_err : ∀ t ∈ dyadic k m,
          |(∑ n ∈ Finset.range (k + 1),
              2 * rcoeff n (∑ r ∈ F, a r • rademacher r) * rademacherFun n t) -
            2 * rcoeff k f * rademacherFun k t| ≤ 2 * ((k : ℝ) + 1) * δ := by
        intro t _
        have hrew : 2 * rcoeff k f * rademacherFun k t =
            ∑ n ∈ Finset.range (k + 1), 2 * rcoeff n f * rademacherFun n t := by
          rw [Finset.sum_range_succ]
          have h0 : ∑ n ∈ Finset.range k, 2 * rcoeff n f * rademacherFun n t = 0 :=
            Finset.sum_eq_zero (fun n hn => by rw [hlt_zero n (Finset.mem_range.mp hn)]; ring)
          rw [h0, zero_add]
        rw [hrew, ← Finset.sum_sub_distrib]
        calc
          |∑ n ∈ Finset.range (k + 1),
              (2 * rcoeff n (∑ r ∈ F, a r • rademacher r) * rademacherFun n t -
                2 * rcoeff n f * rademacherFun n t)|
              ≤ ∑ n ∈ Finset.range (k + 1),
                  |2 * rcoeff n (∑ r ∈ F, a r • rademacher r) * rademacherFun n t -
                    2 * rcoeff n f * rademacherFun n t| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ Finset.range (k + 1), (2 * δ) := by
                refine Finset.sum_le_sum (fun n _ => ?_)
                have hfac : 2 * rcoeff n (∑ r ∈ F, a r • rademacher r) * rademacherFun n t -
                    2 * rcoeff n f * rademacherFun n t =
                    2 * (rcoeff n (∑ r ∈ F, a r • rademacher r) - rcoeff n f) * rademacherFun n t := by
                  ring
                rw [hfac, abs_mul, abs_mul, abs_rademacherFun, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                have hle := abs_rcoeff_sub_le n (∑ r ∈ F, a r • rademacher r) f
                linarith
          _ = 2 * ((k : ℝ) + 1) * δ := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                push_cast
                ring
      have hfp_int : IntegrableOn (fun t => |f t - p t|) (dyadic k m) volume := by
        have hf_on : IntegrableOn (f : ℝ → ℝ) (dyadic k m) volume := by
          have h1 := (L1.integrable_coeFn f).integrableOn (s := dyadic k m)
          rw [IntegrableOn, μ_restrict_dyadic hm_lt] at h1
          exact h1
        have hp_on : IntegrableOn p (dyadic k m) volume := by
          have h1 := (integrable_lincomb F a 1).integrableOn (s := dyadic k m)
          simp only [pow_one] at h1
          rw [IntegrableOn, μ_restrict_dyadic hm_lt] at h1
          exact h1
        exact (hf_on.sub hp_on).norm
      have hfpσ_int : IntegrableOn (fun t => |f (σ t) - p (σ t)|) (dyadic k m) volume := by
        have hmp_res : MeasurePreserving σ (volume.restrict (dyadic k m)) (volume.restrict (dyadic k m)) := by
          have := hσ_mp.restrict_preimage_emb hσ_emb (dyadic k m)
          rwa [hσ_pre] at this
        exact hmp_res.integrable_comp_emb hσ_emb |>.mpr hfp_int
      have hconst_int : IntegrableOn (fun _ : ℝ => 2 * ((k : ℝ) + 1) * δ) (dyadic k m) volume :=
        integrableOn_const (by rw [volume_dyadic]; exact ENNReal.ofReal_lt_top.ne)
      have hae_le : ∀ᵐ t ∂(volume.restrict (dyadic k m)),
          |(f t + f (σ t)) - 2 * rcoeff k f * rademacherFun k t| ≤
            |f t - p t| + |f (σ t) - p (σ t)| + 2 * ((k : ℝ) + 1) * δ := by
        filter_upwards [ae_restrict_mem (measurableSet_dyadic k m), hp_ae] with t ht hp_eq
        have hsplit : (f t + f (σ t)) - 2 * rcoeff k f * rademacherFun k t =
            (f t - p t) + (f (σ t) - p (σ t)) +
            ((p t + p (σ t)) - 2 * rcoeff k f * rademacherFun k t) := by ring
        rw [hsplit, hp_eq]
        have htri1 := abs_add_le ((f t - p t) + (f (σ t) - p (σ t)))
          ((∑ n ∈ Finset.range (k + 1),
              2 * rcoeff n (∑ r ∈ F, a r • rademacher r) * rademacherFun n t) -
            2 * rcoeff k f * rademacherFun k t)
        have htri2 := abs_add_le (f t - p t) (f (σ t) - p (σ t))
        linarith [hcoeff_err t ht]
      have hvol_le : (volume (dyadic k m)).toReal ≤ 1 := by
        rw [volume_dyadic, ENNReal.toReal_ofReal (by positivity)]
        exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
      have hfp_sum : IntegrableOn (fun t => |f t - p t| + |f (σ t) - p (σ t)|) (dyadic k m) volume :=
        hfp_int.add hfpσ_int
      calc
        ∫ t in dyadic k m, |(f t + f (σ t)) - 2 * rcoeff k f * rademacherFun k t| ∂volume
            ≤ ∫ t in dyadic k m, (|f t - p t| + |f (σ t) - p (σ t)| + 2 * ((k : ℝ) + 1) * δ) ∂volume :=
              integral_mono_ae htarget_int (hfp_sum.add hconst_int) hae_le
        _ = (∫ t in dyadic k m, |f t - p t| ∂volume) +
              (∫ t in dyadic k m, |f (σ t) - p (σ t)| ∂volume) +
              (volume (dyadic k m)).toReal * (2 * ((k : ℝ) + 1) * δ) := by
              rw [integral_add hfp_sum hconst_int, integral_add hfp_int hfpσ_int,
                setIntegral_const, smul_eq_mul, Measure.real]
        _ ≤ δ + δ + 1 * (2 * ((k : ℝ) + 1) * δ) := by
              have hnn : 0 ≤ 2 * ((k : ℝ) + 1) * δ := by positivity
              have h3 : (volume (dyadic k m)).toReal * (2 * ((k : ℝ) + 1) * δ) ≤
                  1 * (2 * ((k : ℝ) + 1) * δ) := mul_le_mul_of_nonneg_right hvol_le hnn
              linarith
        _ = (2 * (k : ℝ) + 4) * δ := by ring
        _ = ε := by
              dsimp [δ]
              have : 2 * (k : ℝ) + 4 ≠ 0 := by positivity
              field_simp
    have hint_zero :
        ∫ t in dyadic k m, |(f t + f (σ t)) - 2 * rcoeff k f * rademacherFun k t| ∂volume = 0 := by
      apply le_antisymm
      · by_contra hgt
        push Not at hgt
        have hle := hint_le_eps _ (half_pos hgt)
        linarith
      · exact integral_nonneg (fun _ => abs_nonneg _)
    have hae_zero :
        ∀ᵐ t ∂(volume.restrict (dyadic k m)),
          f t + f (σ t) = 2 * rcoeff k f * rademacherFun k t := by
      have h0 := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall (fun _ => abs_nonneg _)) htarget_int).mp hint_zero
      filter_upwards [h0] with t ht
      simp only [Pi.zero_apply, abs_eq_zero, sub_eq_zero] at ht
      exact ht
    have hcov_ae : ∀ᵐ t ∂(volume.restrict (dyadic k m)),
        t ∈ (dyadic k m ∩ {x | f x ≠ 0}) ∪ σ ⁻¹' (dyadic k m ∩ {x | f x ≠ 0}) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_zero] with t ht hsum
      have hne0 : f t + f (σ t) ≠ 0 := by
        rw [hsum]
        have hrk : rademacherFun k t ≠ 0 := by
          intro h0
          have := abs_rademacherFun k t
          rw [h0, abs_zero] at this
          norm_num at this
        exact mul_ne_zero (mul_ne_zero two_ne_zero hck_ne) hrk
      by_cases hft : f t ≠ 0
      · left; exact ⟨ht, hft⟩
      · right
        have hfst : f (σ t) ≠ 0 := by
          push Not at hft
          intro h0
          rw [hft, h0, add_zero] at hne0
          exact hne0 rfl
        have hσt : σ t ∈ dyadic k m := by rwa [← hσ_pre] at ht
        exact ⟨hσt, hfst⟩
    have hvol_le : volume (dyadic k m) ≤
        volume ((dyadic k m ∩ {x | f x ≠ 0}) ∪ σ ⁻¹' (dyadic k m ∩ {x | f x ≠ 0})) := by
      have h1 : (volume.restrict (dyadic k m)) Set.univ ≤
          (volume.restrict (dyadic k m))
            ((dyadic k m ∩ {x | f x ≠ 0}) ∪ σ ⁻¹' (dyadic k m ∩ {x | f x ≠ 0})) := by
        apply measure_mono_ae
        filter_upwards [hcov_ae] with t ht _
        exact ht
      rw [Measure.restrict_apply_univ] at h1
      calc
        volume (dyadic k m)
            ≤ (volume.restrict (dyadic k m))
                ((dyadic k m ∩ {x | f x ≠ 0}) ∪ σ ⁻¹' (dyadic k m ∩ {x | f x ≠ 0})) := h1
        _ ≤ volume ((dyadic k m ∩ {x | f x ≠ 0}) ∪ σ ⁻¹' (dyadic k m ∩ {x | f x ≠ 0})) :=
              Measure.restrict_le_self _
    have hσ_meas : volume (σ ⁻¹' (dyadic k m ∩ {x | f x ≠ 0})) =
        volume (dyadic k m ∩ {x | f x ≠ 0}) := hσ_mp.measure_preimage_emb hσ_emb _
    have hμ_eq : μ (dyadic k m ∩ {x | f x ≠ 0}) = volume (dyadic k m ∩ {x | f x ≠ 0}) := by
      change (volume.restrict (Set.Ioo (0 : ℝ) 1)) (dyadic k m ∩ {x | f x ≠ 0}) = _
      rw [Measure.restrict_apply' measurableSet_Ioo]
      congr 1
      ext t
      exact ⟨fun ⟨h1, _⟩ => h1, fun h1 => ⟨h1, dyadic_subset_Ioo hm_lt h1.1⟩⟩
    calc
      ENNReal.ofReal (1 / (2 : ℝ) ^ k) = volume (dyadic k m) := (volume_dyadic k m).symm
      _ ≤ volume ((dyadic k m ∩ {x | f x ≠ 0}) ∪ σ ⁻¹' (dyadic k m ∩ {x | f x ≠ 0})) := hvol_le
      _ ≤ volume (dyadic k m ∩ {x | f x ≠ 0}) +
            volume (σ ⁻¹' (dyadic k m ∩ {x | f x ≠ 0})) := measure_union_le _ _
      _ = 2 * volume (dyadic k m ∩ {x | f x ≠ 0}) := by rw [hσ_meas, two_mul]
      _ = 2 * μ (dyadic k m ∩ {x | f x ≠ 0}) := by rw [hμ_eq]
  -- Sum over m < 2^k
  have hsum_ge : (1 : ℝ≥0∞) ≤ 2 * supportMeasure f := by
    have hsum1 : ∑ _ ∈ Finset.range (2 ^ k), ENNReal.ofReal (1 / (2 : ℝ) ^ k) = (1 : ℝ≥0∞) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      have h1 : ((2 ^ k : ℕ) : ℝ) * (1 / (2 : ℝ) ^ k) = 1 := by
        push_cast
        have : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp
      rw [h1, ENNReal.ofReal_one]
    have hpair : (↑(Finset.range (2 ^ k)) : Set ℕ).Pairwise
        (Function.onFun Disjoint (dyadic k)) :=
      fun _ _ _ _ hne => dyadic_disjoint hne
    have hsum_restrict :
        ∑ m ∈ Finset.range (2 ^ k), μ (dyadic k m ∩ {t | f t ≠ 0}) ≤ supportMeasure f := by
      have hrew : ∀ m ∈ Finset.range (2 ^ k),
          μ (dyadic k m ∩ {t | f t ≠ 0}) = (μ.restrict {t | f t ≠ 0}) (dyadic k m) :=
        fun m _ => (Measure.restrict_apply measurableSet_Ioo).symm
      rw [Finset.sum_congr rfl hrew, ← measure_biUnion_finset hpair (fun _ _ => measurableSet_Ioo)]
      calc
        (μ.restrict {t | f t ≠ 0}) (⋃ m ∈ Finset.range (2 ^ k), dyadic k m)
            ≤ (μ.restrict {t | f t ≠ 0}) Set.univ := measure_mono (Set.subset_univ _)
        _ = supportMeasure f := by rw [Measure.restrict_apply_univ]; rfl
    calc
      (1 : ℝ≥0∞) = ∑ m ∈ Finset.range (2 ^ k), ENNReal.ofReal (1 / (2 : ℝ) ^ k) := hsum1.symm
      _ ≤ ∑ m ∈ Finset.range (2 ^ k), (2 * μ (dyadic k m ∩ {t | f t ≠ 0})) :=
            Finset.sum_le_sum hJm_bound
      _ = 2 * ∑ m ∈ Finset.range (2 ^ k), μ (dyadic k m ∩ {t | f t ≠ 0}) := by
            rw [← Finset.mul_sum]
      _ ≤ 2 * supportMeasure f := by gcongr
  have h2ne : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  rw [ENNReal.div_le_iff h2ne h2top]
  simpa [mul_comm] using hsum_ge

private lemma witness_half :
    ∃ f ∈ rademacherSpan, ‖f‖ = 1 ∧ supportMeasure f = (1 / 2 : ℝ≥0∞) := by
  have : IsProbabilityMeasure μ := prob_μ
  let f : Lp ℝ 1 μ := rademacher 0 + rademacher 1
  have hf_mem : f ∈ rademacherSpan := by
    apply Submodule.le_topologicalClosure
    exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)
  have hf_ae : (f : ℝ → ℝ) =ᵐ[μ] fun t => rademacherFun 0 t + rademacherFun 1 t := by
    filter_upwards [Lp.coeFn_add (rademacher 0) (rademacher 1),
      rademacher_coeFn_ae 0, rademacher_coeFn_ae 1] with t hadd h0 h1
    rw [hadd, Pi.add_apply, h0, h1]
  have hf_norm : ‖f‖ = 1 := by
    rw [L1.norm_eq_integral_norm]
    have hae : (fun t => ‖f t‖) =ᵐ[μ] fun t => |rademacherFun 0 t + rademacherFun 1 t| := by
      filter_upwards [hf_ae] with t ht
      rw [ht, Real.norm_eq_abs]
    rw [integral_congr_ae hae]
    have hint : Integrable (fun t => |rademacherFun 0 t + rademacherFun 1 t|) μ :=
      integrable_of_bounded_measurable
        (((measurable_rademacherFun 0).add (measurable_rademacherFun 1)).abs)
        (C := 2) (fun t => by
          rw [Real.norm_eq_abs, abs_abs]
          have := abs_add_le (rademacherFun 0 t) (rademacherFun 1 t)
          rw [abs_rademacherFun, abs_rademacherFun] at this
          linarith)
    rw [integral_eq_sum_dyadic 1 hint]
    rw [show (2 ^ 1 : ℕ) = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : ∫ t in dyadic 1 0, |rademacherFun 0 t + rademacherFun 1 t| ∂volume = 1 := by
      have heq : Set.EqOn (fun t => |rademacherFun 0 t + rademacherFun 1 t|) (fun _ => (2 : ℝ))
          (dyadic 1 0) := by
        intro t ht
        dsimp only
        rw [rademacherFun_eq_on_dyadic (by omega : 0 ≤ 1) ht,
          rademacherFun_eq_on_dyadic_self 1 0 ht]
        norm_num
      rw [setIntegral_congr_fun (measurableSet_dyadic 1 0) heq, setIntegral_const, smul_eq_mul,
        Measure.real, volume_dyadic, ENNReal.toReal_ofReal (by positivity)]
      norm_num
    have h1 : ∫ t in dyadic 1 1, |rademacherFun 0 t + rademacherFun 1 t| ∂volume = 0 := by
      have heq : Set.EqOn (fun t => |rademacherFun 0 t + rademacherFun 1 t|) (fun _ => (0 : ℝ))
          (dyadic 1 1) := by
        intro t ht
        dsimp only
        rw [rademacherFun_eq_on_dyadic (by omega : 0 ≤ 1) ht,
          rademacherFun_eq_on_dyadic_self 1 1 ht]
        norm_num
      rw [setIntegral_congr_fun (measurableSet_dyadic 1 1) heq, setIntegral_const, smul_eq_mul,
        mul_zero]
    rw [h0, h1, add_zero]
  have hf_supp : supportMeasure f = (1 / 2 : ℝ≥0∞) := by
    rw [supportMeasure]
    have hae_set : ({t | f t ≠ 0} : Set ℝ) =ᵐ[μ] dyadic 1 0 := by
      have hcov : ∀ᵐ t ∂μ, t ∈ (⋃ m ∈ Finset.range (2 ^ 1), dyadic 1 m) := by
        rw [ae_iff]; exact μ_biUnion_dyadic_compl 1
      filter_upwards [hf_ae, hcov] with t ht hmem
      simp only [eq_iff_iff]
      change f t ≠ 0 ↔ t ∈ dyadic 1 0
      rw [ht]
      simp only [show (2 ^ 1 : ℕ) = 2 by rfl, Finset.mem_range, Set.mem_iUnion] at hmem
      rcases hmem with ⟨m, hm, htm⟩
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl
      · constructor
        · intro _; exact htm
        · intro _
          rw [rademacherFun_eq_on_dyadic (by omega : 0 ≤ 1) htm,
            rademacherFun_eq_on_dyadic_self 1 0 htm]
          norm_num
      · constructor
        · intro hne
          exfalso
          rw [rademacherFun_eq_on_dyadic (by omega : 0 ≤ 1) htm,
            rademacherFun_eq_on_dyadic_self 1 1 htm] at hne
          norm_num at hne
        · intro h0
          exact absurd h0 (Set.disjoint_left.mp (dyadic_disjoint (by norm_num : (1 : ℕ) ≠ 0)) htm)
    rw [measure_congr hae_set, μ_dyadic (by norm_num : 0 < 2 ^ 1)]
    norm_num
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat, one_div]
  exact ⟨f, hf_mem, hf_norm, hf_supp⟩

private theorem mo_482389_main :
    sInf {m : ℝ≥0∞ | ∃ f ∈ rademacherSpan, ‖f‖ = 1 ∧ supportMeasure f = m} = (1 / 2 : ℝ≥0∞) := by
  apply le_antisymm
  · rcases witness_half with ⟨f, hf_mem, hf_norm, hf_supp⟩
    exact sInf_le ⟨f, hf_mem, hf_norm, hf_supp⟩
  · refine le_sInf (fun m hm => ?_)
    rcases hm with ⟨f, hf_mem, hf_norm, rfl⟩
    exact supportMeasure_ge_half hf_mem hf_norm

end OMA.S_mo_482389.Proof

theorem OMA.solution : type_of% @OMA.S_mo_482389.main :=
  OMA.S_mo_482389.Proof.mo_482389_main
