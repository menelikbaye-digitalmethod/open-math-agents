import OMAStatements.S_mo_300289

-- Credit: @LewisCrabtree

/-!
Disproof of MathOverflow #300289 (Smoothing properties of convolutions of P¹(ℝ) by SL(2, ℝ)).

Counterexample:
* Let `a ~ Uniform[0, 1]` and `Z ~ Cantor` (the standard middle-thirds Cantor distribution,
  realized as the pushforward of fair i.i.d. coin flips under `ω ↦ ∑' n, (if ω n then 2 else 0) / 3^(n+1)`)
  be independent random variables.
* Define `A(a, Z) = [[a, -a Z - 1], [1, -Z]] ∈ SL(2, ℝ)` (determinant `-a Z + a Z + 1 = 1`),
  and let `μ` be the law of `A(a, Z)`.
* Forward action (showing `μ` is smoothing):
  - At `α = ∞`: `A(a, Z) · ∞ = a / 1 = a ~ Uniform[0, 1]`, which is absolutely continuous.
  - At `α = x ∈ ℝ`: `A(a, Z) · x = (a x - a Z - 1) / (x - Z) = a - 1 / (x - Z)` whenever `Z ≠ x`.
    Since `Z` is atomless (`ℙ(Z = x) = 0`) and `a` is independent of `Z`, Tonelli's theorem plus
    translation invariance of Lebesgue measure implies `ℙ(a - 1 / (x - Z) ∈ E) = 0` for every
    Lebesgue-null Borel set `E ⊆ ℝ`. Hence `μ * δ_α ≪ lebesgueP1` for every `α ∈ P¹(ℝ)`.
* Inverse action (showing `μ̄` is not smoothing):
  - `A(a, Z)⁻¹ = [[-Z, a Z + 1], [-1, a]]`, so `A(a, Z)⁻¹ · ∞ = (-Z) / (-1) = Z` everywhere.
  - Thus `μ̄ * δ_∞` gives full mass `1` to the middle-thirds Cantor set `K ⊂ P¹(ℝ)`, which has
    `lebesgueP1 K = 0`. Hence `μ̄ * δ_∞` is not absolutely continuous with respect to `lebesgueP1`.
-/

namespace OMA.P_mo_300289

noncomputable section

open OMA.S_mo_300289 MeasureTheory Filter
open scoped ENNReal

private instance : BorelSpace SL2R := ⟨rfl⟩
private instance : BorelSpace P1R := ⟨rfl⟩

private lemma measurable_onePoint_some : Measurable (OnePoint.some : ℝ → P1R) :=
  OnePoint.isOpenEmbedding_coe.continuous.measurable

private lemma measurableSet_onePoint_some_image {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet ((OnePoint.some : ℝ → P1R) '' s) :=
  OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hs

private lemma continuous_entry (i j : Fin 2) : Continuous (fun A : SL2R => A.1 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

private lemma measurable_entry (i j : Fin 2) : Measurable (fun A : SL2R => A.1 i j) :=
  (continuous_entry i j).measurable

private lemma measurable_inv_SL2R : Measurable (Inv.inv : SL2R → SL2R) := by
  have hcont : Continuous (Inv.inv : SL2R → SL2R) := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply]
    · exact continuous_entry 1 1
    · exact (continuous_entry 0 1).neg
    · exact (continuous_entry 1 0).neg
    · exact continuous_entry 0 0
  exact hcont.measurable

private lemma measurable_mobiusAction (α : P1R) :
    Measurable (fun A : SL2R => mobiusAction A α) := by
  induction α using OnePoint.rec with
  | infty =>
    have hset : MeasurableSet {A : SL2R | A.1 1 0 = 0} :=
      (measurable_entry 1 0) (measurableSet_singleton 0)
    have hdiv : Measurable (fun A : SL2R => (OnePoint.some : ℝ → P1R) (A.1 0 0 / A.1 1 0)) :=
      measurable_onePoint_some.comp ((measurable_entry 0 0).div (measurable_entry 1 0))
    simpa [mobiusAction] using Measurable.ite hset measurable_const hdiv
  | coe x =>
    have hden : Measurable (fun A : SL2R => A.1 1 0 * x + A.1 1 1) :=
      ((measurable_entry 1 0).mul measurable_const).add (measurable_entry 1 1)
    have hnum : Measurable (fun A : SL2R => A.1 0 0 * x + A.1 0 1) :=
      ((measurable_entry 0 0).mul measurable_const).add (measurable_entry 0 1)
    have hset : MeasurableSet {A : SL2R | A.1 1 0 * x + A.1 1 1 = 0} :=
      hden (measurableSet_singleton 0)
    have hdiv : Measurable (fun A : SL2R =>
        (OnePoint.some : ℝ → P1R) ((A.1 0 0 * x + A.1 0 1) / (A.1 1 0 * x + A.1 1 1))) :=
      measurable_onePoint_some.comp (hnum.div hden)
    simpa [mobiusAction] using Measurable.ite hset measurable_const hdiv

/-- Fair coin flip probability measure on `Bool`. -/
private def coinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma coinMeasure_univ : coinMeasure Set.univ = 1 := by
  simp [coinMeasure, ENNReal.inv_two_add_inv_two]

private instance : IsProbabilityMeasure coinMeasure := ⟨coinMeasure_univ⟩

private lemma coinMeasure_singleton (b : Bool) : coinMeasure {b} = (1 / 2 : ℝ≥0∞) := by
  cases b <;> simp [coinMeasure]

/-- Product probability measure on infinite fair coin flips `ℕ → Bool`. -/
private def coinProd : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => coinMeasure)

private instance : IsProbabilityMeasure coinProd :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => coinMeasure)))

private lemma coinProd_singleton (ω : ℕ → Bool) : coinProd {ω} = 0 := by
  have hle : ∀ N : ℕ, coinProd {ω} ≤ (1 / 2 : ℝ≥0∞) ^ N := by
    intro N
    have hsub : ({ω} : Set (ℕ → Bool)) ⊆ (Finset.range N : Set ℕ).pi (fun i => {ω i}) := by
      intro ω' hω' i _
      simp only [Set.mem_singleton_iff] at hω' ⊢
      rw [hω']
    calc
      coinProd {ω} ≤ coinProd ((Finset.range N : Set ℕ).pi (fun i => {ω i})) :=
        measure_mono hsub
      _ = ∏ i ∈ Finset.range N, coinMeasure {ω i} :=
        Measure.infinitePi_pi (fun _ => coinMeasure) (fun i _ => MeasurableSet.of_discrete)
      _ = (1 / 2 : ℝ≥0∞) ^ N := by
        simp [coinMeasure_singleton]
  have htend : Tendsto (fun N : ℕ => (1 / 2 : ℝ≥0∞) ^ N) atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hle)

/-- The standard ternary Cantor embedding `ω ↦ ∑' n, (if ω n then 2 else 0) / 3^(n+1)`. -/
private def cantorTerm (ω : ℕ → Bool) (n : ℕ) : ℝ :=
  if ω n then (2 : ℝ) / 3 ^ (n + 1) else 0

private def cantorMap (ω : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, cantorTerm ω n

private lemma cantorTerm_nonneg (ω : ℕ → Bool) (n : ℕ) : 0 ≤ cantorTerm ω n := by
  unfold cantorTerm
  split_ifs <;> positivity

private lemma cantorTerm_le (ω : ℕ → Bool) (n : ℕ) :
    cantorTerm ω n ≤ (2 : ℝ) / 3 ^ (n + 1) := by
  unfold cantorTerm
  split_ifs
  · exact le_rfl
  · positivity

private lemma summable_two_div_three_pow : Summable (fun n : ℕ => (2 : ℝ) / 3 ^ (n + 1)) := by
  have h : (fun n : ℕ => (2 : ℝ) / 3 ^ (n + 1)) = fun n : ℕ => (2 / 3 : ℝ) * ((1 / 3 : ℝ) ^ n) := by
    funext n
    rw [pow_succ, one_div_pow]
    ring
  rw [h]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private lemma tsum_two_div_three_pow_shift (k : ℕ) :
    ∑' n : ℕ, (2 : ℝ) / 3 ^ (n + k + 1) = (1 : ℝ) / 3 ^ k := by
  have h : (fun n : ℕ => (2 : ℝ) / 3 ^ (n + k + 1)) =
      fun n : ℕ => ((2 : ℝ) / 3 ^ (k + 1)) * ((1 / 3 : ℝ) ^ n) := by
    funext n
    rw [show n + k + 1 = (k + 1) + n by omega, pow_add, one_div_pow]
    ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  rw [pow_succ]
  field_simp
  ring

private lemma summable_cantorTerm (ω : ℕ → Bool) : Summable (cantorTerm ω) :=
  Summable.of_nonneg_of_le (cantorTerm_nonneg ω) (cantorTerm_le ω) summable_two_div_three_pow

private lemma measurable_cantorMap : Measurable cantorMap := by
  have hlim : ∀ ω : ℕ → Bool,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, cantorTerm ω n) atTop (nhds (cantorMap ω)) :=
    fun ω => (summable_cantorTerm ω).hasSum.tendsto_sum_nat
  refine measurable_of_tendsto_metrizable (fun N => ?_) (tendsto_pi_nhds.mpr hlim)
  refine Finset.measurable_sum (Finset.range N) fun n _ => ?_
  have hcoord : Measurable (fun ω : ℕ → Bool => ω n) := measurable_pi_apply n
  have hset : MeasurableSet {ω : ℕ → Bool | ω n = true} :=
    hcoord (MeasurableSet.of_discrete (s := {true}))
  simpa [cantorTerm] using Measurable.ite hset measurable_const measurable_const

private lemma cantorMap_injective : Function.Injective cantorMap := by
  intro ω₁ ω₂ heq
  by_contra hne
  have hex : ∃ n : ℕ, ω₁ n ≠ ω₂ n := by
    by_contra hall
    exact hne (funext fun n => by_contra fun h => hall ⟨n, h⟩)
  classical
  let k := Nat.find hex
  have hk_ne : ω₁ k ≠ ω₂ k := Nat.find_spec hex
  have hk_lt : ∀ n < k, ω₁ n = ω₂ n := fun n hn => by
    by_contra h
    exact Nat.find_min hex hn h
  have hsplit : ∀ ω : ℕ → Bool,
      cantorMap ω = (∑ n ∈ Finset.range k, cantorTerm ω n) +
        cantorTerm ω k + ∑' m : ℕ, cantorTerm ω (m + (k + 1)) := by
    intro ω
    have h1 := ((summable_cantorTerm ω).sum_add_tsum_nat_add (k + 1)).symm
    rw [Finset.sum_range_succ] at h1
    simpa [cantorMap, add_assoc] using h1
  have hpre : ∑ n ∈ Finset.range k, cantorTerm ω₁ n = ∑ n ∈ Finset.range k, cantorTerm ω₂ n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    simp [cantorTerm, hk_lt n (Finset.mem_range.mp hn)]
  have htail_le : ∀ ω : ℕ → Bool,
      ∑' m : ℕ, cantorTerm ω (m + (k + 1)) ≤ (1 : ℝ) / 3 ^ (k + 1) := by
    intro ω
    have hs1 : Summable (fun m : ℕ => cantorTerm ω (m + (k + 1))) :=
      (summable_cantorTerm ω).comp_injective (add_left_injective (k + 1))
    have hs2 : Summable (fun m : ℕ => (2 : ℝ) / 3 ^ (m + (k + 1) + 1)) :=
      summable_two_div_three_pow.comp_injective (add_left_injective (k + 1))
    calc
      ∑' m : ℕ, cantorTerm ω (m + (k + 1))
          ≤ ∑' m : ℕ, (2 : ℝ) / 3 ^ (m + (k + 1) + 1) :=
            hs1.tsum_le_tsum (fun m => cantorTerm_le ω (m + (k + 1))) hs2
      _ = (1 : ℝ) / 3 ^ (k + 1) := tsum_two_div_three_pow_shift (k + 1)
  have htail_nn : ∀ ω : ℕ → Bool, 0 ≤ ∑' m : ℕ, cantorTerm ω (m + (k + 1)) :=
    fun ω => tsum_nonneg fun m => cantorTerm_nonneg ω (m + (k + 1))
  have hpos : (0 : ℝ) < (1 : ℝ) / 3 ^ (k + 1) := by positivity
  have htwo : (2 : ℝ) / 3 ^ (k + 1) = 2 * ((1 : ℝ) / 3 ^ (k + 1)) := by ring
  rw [hsplit ω₁, hsplit ω₂, hpre] at heq
  cases h1 : ω₁ k <;> cases h2 : ω₂ k
  · exact hk_ne (h1.trans h2.symm)
  · have hc1 : cantorTerm ω₁ k = 0 := by simp [cantorTerm, h1]
    have hc2 : cantorTerm ω₂ k = 2 * ((1 : ℝ) / 3 ^ (k + 1)) := by
      rw [← htwo]; simp [cantorTerm, h2]
    have ht1 := htail_le ω₁
    have ht2 := htail_nn ω₂
    rw [hc1, hc2] at heq
    linarith
  · have hc1 : cantorTerm ω₁ k = 2 * ((1 : ℝ) / 3 ^ (k + 1)) := by
      rw [← htwo]; simp [cantorTerm, h1]
    have hc2 : cantorTerm ω₂ k = 0 := by simp [cantorTerm, h2]
    have ht1 := htail_nn ω₁
    have ht2 := htail_le ω₂
    rw [hc1, hc2] at heq
    linarith
  · exact hk_ne (h1.trans h2.symm)

private lemma coinProd_cantorMap_preimage_singleton (x : ℝ) :
    coinProd (cantorMap ⁻¹' {x}) = 0 := by
  by_cases hne : (cantorMap ⁻¹' {x}).Nonempty
  · obtain ⟨ω, hω⟩ := hne
    have hsub : cantorMap ⁻¹' {x} ⊆ {ω} := by
      intro ω' hω'
      exact cantorMap_injective (hω'.trans hω.symm)
    exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (le_of_eq (coinProd_singleton ω)))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

/-- Level-`N` ternary Cantor covering set (union of `2^N` closed intervals of length `3^{-N}`). -/
private def cantorApprox (N : ℕ) : Set ℝ :=
  ⋃ (b : Fin N → Bool),
    Set.Icc (∑ i : Fin N, if b i then (2 : ℝ) / 3 ^ (i.1 + 1) else 0)
      ((∑ i : Fin N, if b i then (2 : ℝ) / 3 ^ (i.1 + 1) else 0) + (1 : ℝ) / 3 ^ N)

private def ternaryCantor : Set ℝ :=
  ⋂ N : ℕ, cantorApprox N

private lemma measurableSet_ternaryCantor : MeasurableSet ternaryCantor :=
  MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ => measurableSet_Icc

private lemma cantorMap_mem_ternaryCantor (ω : ℕ → Bool) : cantorMap ω ∈ ternaryCantor := by
  refine Set.mem_iInter.mpr fun N => Set.mem_iUnion.mpr ⟨fun i : Fin N => ω i.1, ?_⟩
  have hsplit : cantorMap ω =
      (∑ i : Fin N, if ω i.1 then (2 : ℝ) / 3 ^ (i.1 + 1) else 0) +
        ∑' m : ℕ, cantorTerm ω (m + N) := by
    change cantorMap ω = (∑ i : Fin N, cantorTerm ω i.1) + ∑' m : ℕ, cantorTerm ω (m + N)
    rw [Fin.sum_univ_eq_sum_range (fun n => cantorTerm ω n) N]
    exact ((summable_cantorTerm ω).sum_add_tsum_nat_add N).symm
  have ht_nn : 0 ≤ ∑' m : ℕ, cantorTerm ω (m + N) :=
    tsum_nonneg fun m => cantorTerm_nonneg ω (m + N)
  have ht_le : ∑' m : ℕ, cantorTerm ω (m + N) ≤ (1 : ℝ) / 3 ^ N := by
    have hs1 : Summable (fun m : ℕ => cantorTerm ω (m + N)) :=
      (summable_cantorTerm ω).comp_injective (add_left_injective N)
    have hs2 : Summable (fun m : ℕ => (2 : ℝ) / 3 ^ (m + N + 1)) :=
      summable_two_div_three_pow.comp_injective (add_left_injective N)
    calc
      ∑' m : ℕ, cantorTerm ω (m + N)
          ≤ ∑' m : ℕ, (2 : ℝ) / 3 ^ (m + N + 1) :=
            hs1.tsum_le_tsum (fun m => cantorTerm_le ω (m + N)) hs2
      _ = (1 : ℝ) / 3 ^ N := tsum_two_div_three_pow_shift N
  constructor <;> linarith

private lemma volume_ternaryCantor : volume ternaryCantor = 0 := by
  have hle : ∀ N : ℕ, volume ternaryCantor ≤ ENNReal.ofReal ((2 / 3 : ℝ) ^ N) := by
    intro N
    calc
      volume ternaryCantor ≤ volume (cantorApprox N) := measure_mono (Set.iInter_subset _ N)
      _ ≤ ∑ b : Fin N → Bool,
            volume (Set.Icc (∑ i : Fin N, if b i then (2 : ℝ) / 3 ^ (i.1 + 1) else 0)
              ((∑ i : Fin N, if b i then (2 : ℝ) / 3 ^ (i.1 + 1) else 0) + (1 : ℝ) / 3 ^ N)) :=
            measure_iUnion_fintype_le volume _
      _ = ∑ _b : Fin N → Bool, ENNReal.ofReal ((1 : ℝ) / 3 ^ N) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Real.volume_Icc, add_sub_cancel_left]
      _ = ENNReal.ofReal ((2 : ℝ) ^ N) * ENNReal.ofReal ((1 : ℝ) / 3 ^ N) := by
            simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
      _ = ENNReal.ofReal ((2 / 3 : ℝ) ^ N) := by
            rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N)]
            congr 1
            rw [div_pow, mul_one_div]
  have htend : Tendsto (fun N : ℕ => ENNReal.ofReal ((2 / 3 : ℝ) ^ N)) atTop (nhds 0) := by
    have h0 := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num : (2 / 3 : ℝ) < 1))
    simpa [Function.comp_def, ENNReal.ofReal_zero] using h0
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hle)

/-- Uniform probability measure on `[0, 1]`. -/
private def unif01 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure unif01 := by
  refine ⟨?_⟩
  simp [unif01, Real.volume_Icc]

/-- Product probability measure `unif01 × coinProd` on `ℝ × (ℕ → Bool)`. -/
private def prodProb : Measure (ℝ × (ℕ → Bool)) := unif01.prod coinProd

private instance : IsProbabilityMeasure prodProb :=
  inferInstanceAs (IsProbabilityMeasure (unif01.prod coinProd))

/-- Continuous map `(a, z) ↦ [[a, -a z - 1], [1, -z]]` from `ℝ × ℝ` into `SL(2, ℝ)`. -/
private def matOfPair (q : ℝ × ℝ) : SL2R :=
  ⟨!![q.1, -(q.1 * q.2) - 1; 1, -q.2], by
    simp [Matrix.det_fin_two]⟩

private lemma measurable_matOfPair : Measurable matOfPair := by
  have hcont : Continuous matOfPair := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
    · exact continuous_fst
    · exact ((continuous_fst.mul continuous_snd).neg).sub continuous_const
    · exact continuous_const
    · exact continuous_snd.neg
  exact hcont.measurable

/-- The random `SL(2, ℝ)` matrix `A(a, ω) = [[a, -a Z(ω) - 1], [1, -Z(ω)]]`. -/
private def matMap (p : ℝ × (ℕ → Bool)) : SL2R :=
  matOfPair (p.1, cantorMap p.2)

private lemma measurable_matMap : Measurable matMap :=
  measurable_matOfPair.comp (measurable_fst.prodMk (measurable_cantorMap.comp measurable_snd))

/-- The counterexample probability measure `μ` on `SL(2, ℝ)`. -/
private def counterMu : Measure SL2R := Measure.map matMap prodProb

private instance : IsProbabilityMeasure counterMu :=
  Measure.isProbabilityMeasure_map measurable_matMap.aemeasurable

private lemma counterMu_isSmoothing : IsSmoothing counterMu := by
  intro α
  refine Measure.AbsolutelyContinuous.mk fun s hs hleb => ?_
  have hE_meas : MeasurableSet ((OnePoint.some : ℝ → P1R) ⁻¹' s) :=
    measurable_onePoint_some hs
  have hE_zero : volume ((OnePoint.some : ℝ → P1R) ⁻¹' s) = 0 := by
    rwa [lebesgueP1, Measure.map_apply measurable_onePoint_some hs] at hleb
  change Measure.map (fun A => mobiusAction A α) (Measure.map matMap prodProb) s = 0
  rw [Measure.map_map (measurable_mobiusAction α) measurable_matMap,
    Measure.map_apply ((measurable_mobiusAction α).comp measurable_matMap) hs]
  induction α using OnePoint.rec with
  | infty =>
    have hpre : ((fun A => mobiusAction A OnePoint.infty) ∘ matMap) ⁻¹' s =
        ((OnePoint.some : ℝ → P1R) ⁻¹' s) ×ˢ Set.univ := by
      ext ⟨a, ω⟩
      simp [mobiusAction, matMap, matOfPair]
    rw [hpre, prodProb, Measure.prod_prod]
    have hunif : unif01 ((OnePoint.some : ℝ → P1R) ⁻¹' s) = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans (le_of_eq hE_zero))
    simp [hunif]
  | coe x =>
    let E : Set ℝ := (OnePoint.some : ℝ → P1R) ⁻¹' s
    let bad : Set (ℝ × (ℕ → Bool)) := Set.univ ×ˢ (cantorMap ⁻¹' {x})
    let good : Set (ℝ × (ℕ → Bool)) :=
      {p : ℝ × (ℕ → Bool) | cantorMap p.2 ≠ x ∧ p.1 - 1 / (x - cantorMap p.2) ∈ E}
    have hsub : ((fun A => mobiusAction A (OnePoint.some x)) ∘ matMap) ⁻¹' s ⊆
        bad ∪ good := by
      intro ⟨a, ω⟩ hp
      by_cases hx : cantorMap ω = x
      · left
        exact ⟨Set.mem_univ a, hx⟩
      · right
        have hne : x - cantorMap ω ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
        have hden : (1 : ℝ) * x + -cantorMap ω ≠ 0 := by
          rwa [one_mul, ← sub_eq_add_neg]
        have hfrac : (a * x + (-(a * cantorMap ω) - 1)) / ((1 : ℝ) * x + -cantorMap ω) =
            a - 1 / (x - cantorMap ω) := by
          rw [show (1 : ℝ) * x + -cantorMap ω = x - cantorMap ω by ring]
          field_simp [hne]
          ring
        have hmem : mobiusAction (matMap (a, ω)) (OnePoint.some x) ∈ s := hp
        simp only [mobiusAction, matMap, matOfPair, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, hden, ↓reduceIte, hfrac] at hmem
        exact ⟨hx, hmem⟩
    have hbad : prodProb bad = 0 := by
      rw [prodProb, Measure.prod_prod, coinProd_cantorMap_preimage_singleton, mul_zero]
    have hgood_meas : MeasurableSet good := by
      have h1 : MeasurableSet {p : ℝ × (ℕ → Bool) | cantorMap p.2 ≠ x} :=
        ((measurable_cantorMap.comp measurable_snd) (measurableSet_singleton x)).compl
      have h2 : Measurable (fun p : ℝ × (ℕ → Bool) => p.1 - 1 / (x - cantorMap p.2)) :=
        measurable_fst.sub (measurable_const.div
          (measurable_const.sub (measurable_cantorMap.comp measurable_snd)))
      exact h1.inter (h2 hE_meas)
    have hgood : prodProb good = 0 := by
      have hind_meas : Measurable (good.indicator (1 : ℝ × (ℕ → Bool) → ℝ≥0∞)) :=
        (measurable_const : Measurable (1 : ℝ × (ℕ → Bool) → ℝ≥0∞)).indicator hgood_meas
      rw [← lintegral_indicator_one hgood_meas, prodProb,
        lintegral_prod_symm (good.indicator (1 : ℝ × (ℕ → Bool) → ℝ≥0∞)) hind_meas.aemeasurable]
      have hslice : ∀ ω : ℕ → Bool,
          ∫⁻ a : ℝ, good.indicator 1 (a, ω) ∂unif01 = 0 := by
        intro ω
        by_cases hx : cantorMap ω = x
        · have hzero : ∀ a : ℝ, good.indicator (1 : ℝ × (ℕ → Bool) → ℝ≥0∞) (a, ω) = 0 := by
            intro a
            have hnot : (a, ω) ∉ good := fun h => h.1 hx
            simp [Set.indicator_of_notMem hnot]
          simp [hzero]
        · let c : ℝ := -(1 / (x - cantorMap ω))
          have hsec : ∀ a : ℝ,
              good.indicator (1 : ℝ × (ℕ → Bool) → ℝ≥0∞) (a, ω) =
                ((fun t : ℝ => t + c) ⁻¹' E).indicator 1 a := by
            intro a
            by_cases ha : a + c ∈ E
            · have hg : (a, ω) ∈ good := ⟨hx, by simpa [c, sub_eq_add_neg] using ha⟩
              have ha' : a ∈ (fun t : ℝ => t + c) ⁻¹' E := ha
              rw [Set.indicator_of_mem hg, Set.indicator_of_mem ha']
              rfl
            · have hg : (a, ω) ∉ good := fun h => ha (by simpa [c, sub_eq_add_neg] using h.2)
              have ha' : a ∉ (fun t : ℝ => t + c) ⁻¹' E := ha
              rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem ha']
          simp_rw [hsec]
          have hEc_meas : MeasurableSet ((fun t : ℝ => t + c) ⁻¹' E) :=
            (measurable_id.add measurable_const) hE_meas
          rw [lintegral_indicator_one hEc_meas]
          have hvol : volume ((fun t : ℝ => t + c) ⁻¹' E) = 0 := by
            rw [measure_preimage_add_right volume c E]
            exact hE_zero
          exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans (le_of_eq hvol))
      simp [hslice]
    exact nonpos_iff_eq_zero.mp
      ((measure_mono hsub).trans ((measure_union_le bad good).trans (by simp [hbad, hgood])))

private lemma counterMu_inv_not_isSmoothing : ¬ IsSmoothing (invMeasure counterMu) := by
  intro hsm
  have hac := hsm OnePoint.infty
  let SK : Set P1R := (OnePoint.some : ℝ → P1R) '' ternaryCantor
  have hSK_meas : MeasurableSet SK := measurableSet_onePoint_some_image measurableSet_ternaryCantor
  have hleb : lebesgueP1 SK = 0 := by
    rw [lebesgueP1, Measure.map_apply measurable_onePoint_some hSK_meas]
    have hpre : (OnePoint.some : ℝ → P1R) ⁻¹' SK = ternaryCantor :=
      Set.preimage_image_eq ternaryCantor OnePoint.isOpenEmbedding_coe.injective
    rw [hpre]
    exact volume_ternaryCantor
  have hzero : convDirac (invMeasure counterMu) OnePoint.infty SK = 0 := hac hleb
  have hcalc : convDirac (invMeasure counterMu) OnePoint.infty SK = 1 := by
    unfold convDirac invMeasure counterMu
    rw [Measure.map_map (measurable_mobiusAction OnePoint.infty) measurable_inv_SL2R,
      Measure.map_map ((measurable_mobiusAction OnePoint.infty).comp measurable_inv_SL2R)
        measurable_matMap,
      Measure.map_apply
        (((measurable_mobiusAction OnePoint.infty).comp measurable_inv_SL2R).comp measurable_matMap)
        hSK_meas]
    have hpre :
        (((fun A => mobiusAction A OnePoint.infty) ∘ Inv.inv) ∘ matMap) ⁻¹' SK = Set.univ := by
      ext ⟨a, ω⟩
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_univ, iff_true]
      have hinv_eq : ((matMap (a, ω))⁻¹).1 = !![-cantorMap ω, a * cantorMap ω + 1; -1, a] := by
        rw [Matrix.SpecialLinearGroup.coe_inv, matMap, matOfPair, Matrix.adjugate_fin_two]
        ext i j
        fin_cases i <;> fin_cases j <;> (simp [Matrix.of_apply]; try ring)
      have hmob : mobiusAction (matMap (a, ω))⁻¹ OnePoint.infty = OnePoint.some (cantorMap ω) := by
        unfold mobiusAction
        rw [hinv_eq]
        simp [Matrix.of_apply]
      rw [hmob]
      exact ⟨cantorMap ω, cantorMap_mem_ternaryCantor ω, rfl⟩
    rw [hpre]
    exact measure_univ
  rw [hcalc] at hzero
  exact one_ne_zero hzero

end

end OMA.P_mo_300289

open OMA.S_mo_300289 OMA.P_mo_300289 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300289.main) := fun hmain =>
  counterMu_inv_not_isSmoothing (hmain counterMu counterMu_isSmoothing)
