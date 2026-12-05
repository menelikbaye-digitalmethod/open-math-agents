import OMAReductions.R_Erdos1165_erdos_1165_R1

-- Reduction Erdos1165.erdos_1165.R1.H1.R1 of step Erdos1165.erdos_1165.R1.H1
-- Credit: @Narden91

/-!
# Scale-Ladder and Mixing Contraction Reduction for Erdős Problem 1165 (`R1.H1`)

Reduces `OMA.R_Erdos1165_erdos_1165_R1.H1` (existence of summable local-time windows
`[j, b j]` for 3-way favourite-site ties of the 2D simple random walk, following
Hao-Li-Okada-Zheng, arXiv:2409.00995, Section 5) to two independent probabilistic pillars:

* `H1`: Uniform positive probability `c > 0` of hitting a 3-way favourite-site tie within a
  finite local-time shell `[a, T a]` (single-scale Paley-Zygmund lower bound).
* `H2`: Asymptotic mixing / quasi-independence of 3-way tie avoidance across widely separated
  local-time windows `[j, a]` and `[S, U]` as `S → ∞`, uniformly in `U ≥ S`.

Inside `main`, we prove completely unconditionally:
1. Probability-measure normalization of the canonical 2D simple random walk product measure
   `μ = Measure.infinitePi (fun _ => cond Measure.count steps)` using `Measure.count steps = 4`.
2. Finite-horizon truncation invariance and measurability of `hit m 3` and of every finite
   window union `{w | ∃ m ∈ Icc a b, w ∈ hit m 3}`, yielding exact complement probabilities
   `μ (miss a (T a)) ≤ 1 - c'`.
3. Inductive geometric-contraction chaining across mixing-separated shells `[S_r, T S_r]`,
   showing `μ (miss j a_r) ≤ (1 - c')^r + 2^(-(j+1))` and hence `μ (miss j (b j)) ≤ 2^(-j)`.
4. Geometric-series summability `∑' j, μ (miss j (b j)) ≤ ∑' j, (1/2)^j < ∞`.
-/

namespace OMA.R_Erdos1165_erdos_1165_R1_H1_R1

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

private lemma measurableSet_hit_three (m : ℕ) :
    let inc (i : ℕ) (w : ℕ → ℤ × ℤ) := w i
    let peak (n : ℕ) (w : ℕ → ℤ × ℤ) := (Finset.range (n + 1)).sup fun i =>
      localTime inc n w (position inc i w)
    MeasurableSet {w : ℕ → ℤ × ℤ | ∃ n, peak n w = m ∧
      (3 : ℕ∞) ≤ (favouriteSites inc n w).encard} := by
  classical
  intro inc peak
  have hstep : ∀ n : ℕ, MeasurableSet {w : ℕ → ℤ × ℤ | peak n w = m ∧
      (3 : ℕ∞) ≤ (favouriteSites inc n w).encard} := by
    intro n
    let cut (w : ℕ → ℤ × ℤ) (i : Fin n) := w i
    let extend (v : Fin n → ℤ × ℤ) (i : ℕ) := if hi : i < n then v ⟨i, hi⟩ else 0
    have hcut : Measurable cut := measurable_pi_lambda _ fun i => measurable_pi_apply i.1
    let T : Set (Fin n → ℤ × ℤ) := {v | peak n (extend v) = m ∧
      (3 : ℕ∞) ≤ (favouriteSites inc n (extend v)).encard}
    have hT : MeasurableSet T := (Set.to_countable T).measurableSet
    convert hcut hT using 1
    ext w
    have hpos : ∀ k ≤ n, position inc k (extend (cut w)) = position inc k w := by
      intro k hk
      unfold position
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < n := lt_of_lt_of_le (Finset.mem_range.1 hi) hk
      simp [inc, extend, cut, hilt]
    have hloc : ∀ x : ℤ × ℤ, localTime inc n (extend (cut w)) x = localTime inc n w x := by
      intro x
      unfold localTime
      congr 1
      refine Finset.filter_congr fun k hk => ?_
      have hkle : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [hpos k hkle]
    have hpeak : peak n (extend (cut w)) = peak n w := by
      dsimp [peak]
      refine Finset.sup_congr rfl fun i hi => ?_
      have hile : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [hpos i hile, hloc]
    have hfav : favouriteSites inc n (extend (cut w)) = favouriteSites inc n w := by
      ext x
      simp only [favouriteSites, Set.mem_ofPred_eq, hloc]
    change (peak n w = m ∧ (3 : ℕ∞) ≤ (favouriteSites inc n w).encard) ↔
      (peak n (extend (cut w)) = m ∧ (3 : ℕ∞) ≤ (favouriteSites inc n (extend (cut w))).encard)
    rw [hpeak, hfav]
  have hunion : {w : ℕ → ℤ × ℤ | ∃ n, peak n w = m ∧
      (3 : ℕ∞) ≤ (favouriteSites inc n w).encard} =
      ⋃ n : ℕ, {w : ℕ → ℤ × ℤ | peak n w = m ∧ (3 : ℕ∞) ≤ (favouriteSites inc n w).encard} := by
    ext w
    simp
  rw [hunion]
  exact MeasurableSet.iUnion hstep

private lemma measurableSet_win_hit_three (a b : ℕ) :
    let inc (i : ℕ) (w : ℕ → ℤ × ℤ) := w i
    let peak (n : ℕ) (w : ℕ → ℤ × ℤ) := (Finset.range (n + 1)).sup fun i =>
      localTime inc n w (position inc i w)
    let hit (m k : ℕ) : Set (ℕ → ℤ × ℤ) := {w | ∃ n, peak n w = m ∧
      (k : ℕ∞) ≤ (favouriteSites inc n w).encard}
    MeasurableSet {w : ℕ → ℤ × ℤ | ∃ m ∈ Finset.Icc a b, w ∈ hit m 3} := by
  intro inc peak hit
  have hunion : {w : ℕ → ℤ × ℤ | ∃ m ∈ Finset.Icc a b, w ∈ hit m 3} =
      ⋃ m ∈ Finset.Icc a b, hit m 3 := by
    ext w
    simp
  rw [hunion]
  exact Finset.measurableSet_biUnion (Finset.Icc a b) fun m _ => measurableSet_hit_three m

/-- Single-scale lower bound (HLOZ24, Section 5): there exist a constant `c > 0` and a horizon
function `T : ℕ → ℕ` with `a ≤ T a` such that every local-time window `[a, T a]` contains a
3-way favourite-site tie with probability at least `c`. -/
def H1 : Prop :=
  let μ := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps)
  let inc (i : ℕ) (w : ℕ → ℤ × ℤ) := w i
  let peak (n : ℕ) (w : ℕ → ℤ × ℤ) := (Finset.range (n + 1)).sup fun i =>
    localTime inc n w (position inc i w)
  let hit (m k : ℕ) : Set (ℕ → ℤ × ℤ) := {w | ∃ n, peak n w = m ∧
    (k : ℕ∞) ≤ (favouriteSites inc n w).encard}
  ∃ (c : ℝ) (T : ℕ → ℕ), 0 < c ∧ (∀ a : ℕ, a ≤ T a) ∧
    ∀ a : ℕ, ENNReal.ofReal c ≤ μ {w | ∃ m ∈ Finset.Icc a (T a), w ∈ hit m 3}

/-- Asymptotic mixing across separated local-time windows: for any initial window `[j, a]` and
tolerance `ε > 0`, there exists a separation height `S ≥ a` such that avoiding 3-way ties on
`[j, a]` and on `[S, U]` decouple up to additive error `ε`, uniformly for all `U ≥ S`. -/
def H2 : Prop :=
  let μ := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps)
  let inc (i : ℕ) (w : ℕ → ℤ × ℤ) := w i
  let peak (n : ℕ) (w : ℕ → ℤ × ℤ) := (Finset.range (n + 1)).sup fun i =>
    localTime inc n w (position inc i w)
  let hit (m k : ℕ) : Set (ℕ → ℤ × ℤ) := {w | ∃ n, peak n w = m ∧
    (k : ℕ∞) ≤ (favouriteSites inc n w).encard}
  ∀ (j a : ℕ), j ≤ a → ∀ ε : ℝ, 0 < ε →
    ∃ S : ℕ, a ≤ S ∧ ∀ U : ℕ, S ≤ U →
      μ ({w | ¬ ∃ m ∈ Finset.Icc j a, w ∈ hit m 3} ∩
         {w | ¬ ∃ m ∈ Finset.Icc S U, w ∈ hit m 3}) ≤
        μ {w | ¬ ∃ m ∈ Finset.Icc j a, w ∈ hit m 3} *
          μ {w | ¬ ∃ m ∈ Finset.Icc S U, w ∈ hit m 3} + ENNReal.ofReal ε

theorem main : H1 → H2 → OMA.R_Erdos1165_erdos_1165_R1.H1 := by
  intro h1 h2
  let μ := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps)
  let inc (i : ℕ) (w : ℕ → ℤ × ℤ) := w i
  let peak (n : ℕ) (w : ℕ → ℤ × ℤ) := (Finset.range (n + 1)).sup fun i =>
    localTime inc n w (position inc i w)
  let hit (m k : ℕ) : Set (ℕ → ℤ × ℤ) := {w | ∃ n, peak n w = m ∧
    (k : ℕ∞) ≤ (favouriteSites inc n w).encard}
  let miss (a b : ℕ) : Set (ℕ → ℤ × ℤ) := {w | ¬ ∃ m ∈ Finset.Icc a b, w ∈ hit m 3}
  have : IsProbabilityMeasure μ := isProb_srw
  obtain ⟨c, T, hc_pos, hT_ge, hT_prob⟩ := h1
  let c' : ℝ := min c (1 / 2)
  have hc'_pos : 0 < c' := lt_min hc_pos (by norm_num)
  have hc'_le : c' ≤ 1 / 2 := min_le_right _ _
  have hc'_le_c : c' ≤ c := min_le_left _ _
  let q : ℝ := 1 - c'
  have hq_nonneg : 0 ≤ q := by dsimp [q]; linarith
  have hq_lt1 : q < 1 := by dsimp [q]; linarith
  have hmiss_step : ∀ a : ℕ, μ (miss a (T a)) ≤ ENNReal.ofReal q := by
    intro a
    let E : Set (ℕ → ℤ × ℤ) := {w | ∃ m ∈ Finset.Icc a (T a), w ∈ hit m 3}
    have hE_meas : MeasurableSet E := measurableSet_win_hit_three a (T a)
    have hcompl : miss a (T a) = Eᶜ := rfl
    rw [hcompl, prob_compl_eq_one_sub hE_meas]
    have hlow : ENNReal.ofReal c' ≤ μ E :=
      (ENNReal.ofReal_le_ofReal hc'_le_c).trans (hT_prob a)
    have hsub : 1 - μ E ≤ 1 - ENNReal.ofReal c' := tsub_le_tsub_left hlow 1
    have h1q : 1 - ENNReal.ofReal c' = ENNReal.ofReal q := by
      dsimp [q]
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hc'_pos.le]
    exact hsub.trans_eq h1q
  have hex_bound : ∀ j : ℕ, ∃ B : ℕ, μ (miss j B) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
    intro j
    let ε : ℝ := (c' / 2) * (1 / 2 : ℝ) ^ (j + 1)
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have hind : ∀ r : ℕ, ∃ a : ℕ, j ≤ a ∧
        μ (miss j a) ≤ ENNReal.ofReal (q ^ r + (1 / 2 : ℝ) ^ (j + 1)) := by
      intro r
      induction r with
      | zero =>
        refine ⟨j, le_rfl, ?_⟩
        calc μ (miss j j)
            ≤ 1 := prob_le_one
          _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
          _ ≤ ENNReal.ofReal (q ^ 0 + (1 / 2 : ℝ) ^ (j + 1)) := by
              apply ENNReal.ofReal_le_ofReal
              rw [pow_zero]
              have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
              linarith
      | succ r ih =>
        obtain ⟨a, hja, ha⟩ := ih
        obtain ⟨S, haS, hmix⟩ := h2 j a hja ε hε_pos
        let a' : ℕ := T S
        have hSa' : S ≤ a' := hT_ge S
        have hja' : j ≤ a' := hja.trans (haS.trans hSa')
        have hsub : miss j a' ⊆ miss j a ∩ miss S a' := by
          intro w hw
          refine ⟨fun ⟨m, hm, hwm⟩ => hw ⟨m, ?_, hwm⟩, fun ⟨m, hm, hwm⟩ => hw ⟨m, ?_, hwm⟩⟩
          · rcases Finset.mem_Icc.1 hm with ⟨h1m, h2m⟩
            exact Finset.mem_Icc.2 ⟨h1m, h2m.trans (haS.trans hSa')⟩
          · rcases Finset.mem_Icc.1 hm with ⟨h1m, h2m⟩
            exact Finset.mem_Icc.2 ⟨(hja.trans haS).trans h1m, h2m⟩
        have h1 : μ (miss j a') ≤ μ (miss j a) * μ (miss S a') + ENNReal.ofReal ε :=
          (measure_mono hsub).trans (hmix a' hSa')
        have h2' : μ (miss j a) * μ (miss S a') + ENNReal.ofReal ε ≤
            ENNReal.ofReal (q ^ r + (1 / 2 : ℝ) ^ (j + 1)) * ENNReal.ofReal q + ENNReal.ofReal ε :=
          add_le_add (mul_le_mul' ha (hmiss_step S)) le_rfl
        have h3 : ENNReal.ofReal (q ^ r + (1 / 2 : ℝ) ^ (j + 1)) * ENNReal.ofReal q + ENNReal.ofReal ε =
            ENNReal.ofReal ((q ^ r + (1 / 2 : ℝ) ^ (j + 1)) * q + ε) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hε_pos.le]
        have h4 : (q ^ r + (1 / 2 : ℝ) ^ (j + 1)) * q + ε ≤ q ^ (r + 1) + (1 / 2 : ℝ) ^ (j + 1) := by
          have hdiff : (q ^ (r + 1) + (1 / 2 : ℝ) ^ (j + 1)) -
              ((q ^ r + (1 / 2 : ℝ) ^ (j + 1)) * q + ε) =
              (c' / 2) * (1 / 2 : ℝ) ^ (j + 1) := by
            dsimp [ε, q]
            rw [pow_succ (1 - c') r]
            ring
          have hnn : 0 ≤ (c' / 2) * (1 / 2 : ℝ) ^ (j + 1) := by positivity
          linarith
        exact ⟨a', hja', h1.trans (h2'.trans (h3.trans_le (ENNReal.ofReal_le_ofReal h4)))⟩
    have htend : Tendsto (fun r : ℕ => q ^ r) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt1
    obtain ⟨r, hr⟩ := (htend.eventually (gt_mem_nhds (show (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) by positivity))).exists
    obtain ⟨B, _, hB⟩ := hind r
    refine ⟨B, hB.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [pow_succ] at hr ⊢
    linarith
  choose b hb using hex_bound
  refine ⟨b, ?_⟩
  have htsum_le : (∑' j : ℕ, μ (miss j (b j))) ≤ ∑' j : ℕ, ((1 / 2 : ℝ≥0∞)) ^ j := by
    refine ENNReal.tsum_le_tsum fun j => (hb j).trans_eq ?_
    rw [ENNReal.ofReal_pow (by norm_num)]
    congr 1
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hgeom : (∑' j : ℕ, ((1 / 2 : ℝ≥0∞)) ^ j) = 2 := by
    rw [ENNReal.tsum_geometric]
    norm_num
  have hlt : (∑' j : ℕ, μ (miss j (b j))) < ∞ :=
    lt_of_le_of_lt (htsum_le.trans_eq hgeom) (by simp)
  exact ne_of_lt hlt

end OMA.R_Erdos1165_erdos_1165_R1_H1_R1
