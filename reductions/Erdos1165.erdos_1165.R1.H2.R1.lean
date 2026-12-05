import OMAReductions.R_Erdos1165_erdos_1165_R1

-- Reduction Erdos1165.erdos_1165.R1.H2.R1 of step Erdos1165.erdos_1165.R1.H2
-- Credit: @Narden91

/-!
# Horizon-Confinement and Polynomial-Decay Reduction for Erdős Problem 1165 (`R1.H2`)

Reduces `OMA.R_Erdos1165_erdos_1165_R1.H2` (existence of an a.s. eventually holding good profile
`G m` on which 4-way favourite-site tie probabilities at peak local time `m` are summable,
following Hao-Li-Okada-Zheng, arXiv:2409.00995, Section 4, Proposition 4.7) to two concrete
quantitative pillars on the canonical 2D simple random walk product space:

* `H1`: Polynomial-decay excursion lower tail at the origin: for `m ≥ 1`, the probability that
  the origin local time at time `2 ^ (m ^ 3)` is at most `m` decays like `C / m ^ (1 + δ)`.
* `H2`: Polynomial-decay finite-horizon 4-way favourite-site tie bound (HLOZ24 Prop. 4.7): for
  `m ≥ 1`, the probability that some time `n < 2 ^ (m ^ 3)` achieves peak local time `m` with at
  least `4` favourite sites decays like `C / m ^ (1 + δ)`.

Inside `main`, we prove completely unconditionally:
1. Probability-measure normalization of the canonical 2D simple random walk product measure
   `μ = Measure.infinitePi (fun _ => cond Measure.count steps)`.
2. `p`-series summability in `ℝ≥0∞`: any sequence of events with measure `≤ C / m ^ (1 + δ)` for
   `m ≥ 1` has finite `tsum` under a probability measure.
3. Exact monotonicity of `localTime` and `peak`, together with `localTime N w (0, 0) ≤ peak N w`,
   forcing `n < 2 ^ (m ^ 3)` whenever `peak n w = m` and `m < localTime (2 ^ (m ^ 3)) w (0, 0)`.
4. First Borel-Cantelli (`ae_eventually_notMem`) turning `H1` into almost-sure eventual
   membership in the explicit horizon-confinement profile `G m = {w | ∀ n, peak n w = m → n < 2 ^ (m ^ 3)}`,
   and bounding `∑' m, μ (hit m 4 ∩ G m) ≠ ∞` from `H2`.
-/

namespace OMA.R_Erdos1165_erdos_1165_R1_H2_R1

open Erdos1165 Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

private lemma steps_count_ne_zero :
    (Measure.count : Measure (ℤ × ℤ)) steps ≠ 0 := by
  intro h0
  have hmem : ((1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
  have hle : (Measure.count : Measure (ℤ × ℤ)) {((1 : ℤ), (0 : ℤ))} ≤
      (Measure.count : Measure (ℤ × ℤ)) steps :=
    measure_mono (Set.singleton_subset_iff.2 hmem)
  rw [h0, Measure.count_singleton] at hle
  exact one_ne_zero (le_zero_iff.1 hle)

private lemma steps_count_ne_top :
    (Measure.count : Measure (ℤ × ℤ)) steps ≠ ∞ := by
  have hfin : steps.Finite := by
    change ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Set (ℤ × ℤ)).Finite
    exact (((Set.finite_singleton _).insert _).insert _).insert _
  exact ne_of_lt (by simp [Measure.count_apply_finite _ hfin])

private lemma isProb_stepCond :
    IsProbabilityMeasure (ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps) := by
  refine ⟨?_⟩
  rw [ProbabilityTheory.cond_apply (MeasurableSet.of_discrete (s := steps)), Set.inter_univ]
  exact ENNReal.inv_mul_cancel steps_count_ne_zero steps_count_ne_top

private lemma isProb_srw :
    IsProbabilityMeasure (Measure.infinitePi
      (fun _ : ℕ => ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps)) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure
      (ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps) :=
    fun _ => isProb_stepCond
  infer_instance

private lemma localTime_mono (w : ℕ → ℤ × ℤ) (x : ℤ × ℤ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    localTime (fun i v => v i) n₁ w x ≤ localTime (fun i v => v i) n₂ w x := by
  unfold localTime
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ h)))

private lemma peak_mono (w : ℕ → ℤ × ℤ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    ((Finset.range (n₁ + 1)).sup fun i =>
        localTime (fun k v => v k) n₁ w (position (fun k v => v k) i w)) ≤
      ((Finset.range (n₂ + 1)).sup fun i =>
        localTime (fun k v => v k) n₂ w (position (fun k v => v k) i w)) := by
  refine Finset.sup_le fun i hi => ?_
  have hi₂ : i ∈ Finset.range (n₂ + 1) := (Finset.range_mono (Nat.succ_le_succ h)) hi
  exact (localTime_mono w _ h).trans
    (Finset.le_sup (f := fun j => localTime (fun k v => v k) n₂ w (position (fun k v => v k) j w)) hi₂)

private lemma localTime_origin_le_peak (w : ℕ → ℤ × ℤ) (n : ℕ) :
    localTime (fun k v => v k) n w (0, 0) ≤
      (Finset.range (n + 1)).sup fun i =>
        localTime (fun k v => v k) n w (position (fun k v => v k) i w) := by
  have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.zero_lt_succ n)
  have hpos0 : position (fun k v => v k) 0 w = (0, 0) := position_zero _ w
  rw [← hpos0]
  exact Finset.le_sup (f := fun i => localTime (fun k v => v k) n w (position (fun k v => v k) i w)) h0

private lemma tsum_poly_decay_ne_top {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (E : ℕ → Set α) (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ)
    (hbd : ∀ m : ℕ, 1 ≤ m → μ (E m) ≤ ENNReal.ofReal (C / (m : ℝ) ^ (1 + δ))) :
    (∑' m : ℕ, μ (E m)) ≠ ∞ := by
  let f : ℕ → ℝ := fun m => if m = 0 then 1 else C / (m : ℝ) ^ (1 + δ)
  have hf_nn : ∀ m : ℕ, 0 ≤ f m := by
    intro m
    dsimp [f]
    split_ifs
    · norm_num
    · positivity
  have hf_sum : Summable f := by
    have hp : Summable (fun m : ℕ => 1 / (m : ℝ) ^ (1 + δ)) :=
      Real.summable_one_div_nat_rpow.2 (by linarith)
    have hCp : Summable (fun m : ℕ => C / (m : ℝ) ^ (1 + δ)) := by
      simpa [div_eq_mul_inv, mul_one] using hp.mul_left C
    refine hCp.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℕ)).subset ?_
    intro m hm
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hm ⊢
    by_contra hm0
    exact hm (by simp [f, hm0])
  have hle : (∑' m : ℕ, μ (E m)) ≤ ∑' m : ℕ, ENNReal.ofReal (f m) := by
    refine ENNReal.tsum_le_tsum fun m => ?_
    by_cases hm : m = 0
    · subst hm
      simp only [f, ↓reduceIte, ENNReal.ofReal_one]
      exact prob_le_one
    · simp only [f, hm, ↓reduceIte]
      exact hbd m (Nat.one_le_iff_ne_zero.2 hm)
  have hfin : (∑' m : ℕ, ENNReal.ofReal (f m)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hf_nn hf_sum]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top hfin hle

/-- Polynomial-decay excursion lower tail at the origin: for every height `m ≥ 1`, the probability
that the origin has been visited at most `m` times by step `2 ^ (m ^ 3)` decays as
`C / m ^ (1 + δ)`. -/
def H1 : Prop :=
  let μ := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps)
  let inc (i : ℕ) (w : ℕ → ℤ × ℤ) := w i
  ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧ ∀ m : ℕ, 1 ≤ m →
    μ {w | localTime inc (2 ^ (m ^ 3)) w (0, 0) ≤ m} ≤
      ENNReal.ofReal (C / (m : ℝ) ^ (1 + δ))

/-- Polynomial-decay finite-horizon 4-way favourite-site tie bound (HLOZ24, Proposition 4.7): for
every height `m ≥ 1`, the probability that some time `n < 2 ^ (m ^ 3)` achieves peak local time
`m` with at least `4` favourite sites decays as `C / m ^ (1 + δ)`. -/
def H2 : Prop :=
  let μ := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps)
  let inc (i : ℕ) (w : ℕ → ℤ × ℤ) := w i
  let peak (n : ℕ) (w : ℕ → ℤ × ℤ) := (Finset.range (n + 1)).sup fun i =>
    localTime inc n w (position inc i w)
  ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧ ∀ m : ℕ, 1 ≤ m →
    μ {w | ∃ n < 2 ^ (m ^ 3), peak n w = m ∧ (4 : ℕ∞) ≤ (favouriteSites inc n w).encard} ≤
      ENNReal.ofReal (C / (m : ℝ) ^ (1 + δ))

theorem main : H1 → H2 → OMA.R_Erdos1165_erdos_1165_R1.H2 := by
  intro h1 h2
  let μ := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps)
  let inc (i : ℕ) (w : ℕ → ℤ × ℤ) := w i
  let peak (n : ℕ) (w : ℕ → ℤ × ℤ) := (Finset.range (n + 1)).sup fun i =>
    localTime inc n w (position inc i w)
  let hit (m k : ℕ) : Set (ℕ → ℤ × ℤ) := {w | ∃ n, peak n w = m ∧
    (k : ℕ∞) ≤ (favouriteSites inc n w).encard}
  have : IsProbabilityMeasure μ := isProb_srw
  obtain ⟨C₁, δ₁, hC₁, hδ₁, hbd₁⟩ := h1
  obtain ⟨C₂, δ₂, hC₂, hδ₂, hbd₂⟩ := h2
  let G : ℕ → Set (ℕ → ℤ × ℤ) := fun m => {w | ∀ n, peak n w = m → n < 2 ^ (m ^ 3)}
  refine ⟨G, ?_, ?_⟩
  · have hsum_bad : (∑' m : ℕ, μ {w | localTime inc (2 ^ (m ^ 3)) w (0, 0) ≤ m}) ≠ ∞ :=
      tsum_poly_decay_ne_top μ (fun m => {w | localTime inc (2 ^ (m ^ 3)) w (0, 0) ≤ m})
        C₁ δ₁ hC₁ hδ₁ hbd₁
    have hae := ae_eventually_notMem hsum_bad
    filter_upwards [hae] with w hw
    filter_upwards [hw] with m hm
    intro n hn
    have hgt : m < localTime inc (2 ^ (m ^ 3)) w (0, 0) := Nat.lt_of_not_ge hm
    have hpk : m < peak (2 ^ (m ^ 3)) w := hgt.trans_le (localTime_origin_le_peak w (2 ^ (m ^ 3)))
    by_contra hge
    have hle : 2 ^ (m ^ 3) ≤ n := Nat.le_of_not_lt hge
    have hmono : peak (2 ^ (m ^ 3)) w ≤ peak n w := peak_mono w hle
    omega
  · let finHit : ℕ → Set (ℕ → ℤ × ℤ) := fun m =>
      {w | ∃ n < 2 ^ (m ^ 3), peak n w = m ∧ (4 : ℕ∞) ≤ (favouriteSites inc n w).encard}
    have hsum_fin : (∑' m : ℕ, μ (finHit m)) ≠ ∞ :=
      tsum_poly_decay_ne_top μ finHit C₂ δ₂ hC₂ hδ₂ hbd₂
    have hle : (∑' m : ℕ, μ (hit m 4 ∩ G m)) ≤ ∑' m : ℕ, μ (finHit m) := by
      refine ENNReal.tsum_le_tsum fun m => measure_mono ?_
      rintro w ⟨⟨n, hpn, h4⟩, hG⟩
      exact ⟨n, hG n hpn, hpn, h4⟩
    exact ne_top_of_le_ne_top hsum_fin hle

end OMA.R_Erdos1165_erdos_1165_R1_H2_R1
