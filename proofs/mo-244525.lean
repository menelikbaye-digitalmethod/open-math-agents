import OMAStatements.S_mo_244525

open OMA.S_mo_244525 MeasureTheory ProbabilityTheory Set

namespace OMA.P_mo_244525

lemma bernoulli_sum_bounds {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i = 0 ∨ d i = 1) :
    0 ≤ ∑ i, d i ∧ ∑ i, d i ≤ n ∧ ∑ i, (1 - d i) = (n : ℝ) - ∑ i, d i := by
  refine ⟨Finset.sum_nonneg fun i _ => by rcases hd i with h | h <;> linarith, ?_, ?_⟩
  · calc ∑ i : Fin n, d i ≤ ∑ _ : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by rcases hd i with h | h <;> linarith
      _ = n := by simp
  · simp [Finset.sum_sub_distrib]

lemma max_weighted_sum {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 1 ≤ c) {d : Fin n → ℝ}
    (hd : ∀ i, d i = 0 ∨ d i = 1) :
    (∀ a ∈ admissibleWeights n c, ∑ i, d i * a i ≤ min 1 (c * (∑ i, d i) / n)) ∧
    (∃ a ∈ admissibleWeights n c, ∑ i, d i * a i = min 1 (c * (∑ i, d i) / n)) := by
  set k : ℝ := ∑ i, d i
  have hsum := bernoulli_sum_bounds hd
  have hk0 : 0 ≤ k := hsum.1
  have hkn : k ≤ n := hsum.2.1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro a ha
    refine le_min ?_ ?_
    · calc ∑ i, d i * a i ≤ ∑ i, 1 * a i := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (by rcases hd i with h | h <;> linarith) (ha.1 i).1
        _ = ∑ i, a i := by simp
        _ = 1 := ha.2
    · calc ∑ i, d i * a i ≤ ∑ i, d i * (c / n) := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (ha.1 i).2 (by rcases hd i with h | h <;> linarith)
        _ = c * k / n := by rw [← Finset.sum_mul]; ring
  · by_cases hck : 1 ≤ c * k / n
    · have hkpos : 0 < k := by
        by_contra hle
        have : k = 0 := le_antisymm (not_lt.mp hle) hk0
        rw [this, mul_zero, zero_div] at hck
        linarith
      refine ⟨fun i => d i / k, ⟨fun i => ⟨div_nonneg (by rcases hd i with h | h <;> linarith) hk0,
          ?_⟩, ?_⟩, ?_⟩
      · have h1k : 1 / k ≤ c / n := by
          rw [div_le_div_iff₀ hkpos hn0]
          have : 1 * (n : ℝ) ≤ c * k := (le_div_iff₀ hn0).mp hck
          linarith
        have hd1 : d i / k ≤ 1 / k :=
          div_le_div_of_nonneg_right (by rcases hd i with h | h <;> linarith) hk0
        exact hd1.trans h1k
      · rw [← Finset.sum_div, div_self hkpos.ne']
      · have hsq : ∀ i, d i * (d i / k) = d i / k := fun i => by
          rcases hd i with h | h <;> simp [h]
        simp_rw [hsq]
        rw [← Finset.sum_div, div_self hkpos.ne', min_eq_left hck]
    · push Not at hck
      have hnk : 0 < (n : ℝ) - k := by
        have h1 : c * k < n := (div_lt_one hn0).mp hck
        have h2 : k ≤ c * k := le_mul_of_one_le_left hk0 hc
        linarith
      let r0 : ℝ := (1 - c * k / n) / ((n : ℝ) - k)
      have hr0_nn : 0 ≤ r0 := div_nonneg (by linarith) hnk.le
      have hr0_le : r0 ≤ c / n := by
        rw [div_le_div_iff₀ hnk hn0]
        have : (1 - c * k / n) * n = n - c * k := by field_simp
        nlinarith
      let a : Fin n → ℝ := fun i => if d i = 1 then c / n else r0
      have ha_eq : ∀ i, a i = d i * (c / n) + (1 - d i) * r0 := fun i => by
        rcases hd i with h | h <;> simp [a, h]
      refine ⟨a, ⟨fun i => ?_, ?_⟩, ?_⟩
      · dsimp [a]
        split_ifs
        · exact ⟨div_nonneg (by linarith) hn0.le, le_rfl⟩
        · exact ⟨hr0_nn, hr0_le⟩
      · simp_rw [ha_eq, Finset.sum_add_distrib, ← Finset.sum_mul, hsum.2.2]
        have h1 : (n : ℝ) - k ≠ 0 := hnk.ne'
        dsimp [r0]
        field_simp
        ring
      · have hmul : ∀ i, d i * a i = d i * (c / n) := fun i => by
          rcases hd i with h | h <;> simp [a, h]
        simp_rw [hmul, ← Finset.sum_mul]
        rw [min_eq_right hck.le]
        ring

lemma min_weighted_sum {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 1 ≤ c) {d : Fin n → ℝ}
    (hd : ∀ i, d i = 0 ∨ d i = 1) :
    (∀ a ∈ admissibleWeights n c, max 0 (1 - c * ((n : ℝ) - ∑ i, d i) / n) ≤ ∑ i, d i * a i) ∧
    (∃ a ∈ admissibleWeights n c, ∑ i, d i * a i = max 0 (1 - c * ((n : ℝ) - ∑ i, d i) / n)) := by
  let d' : Fin n → ℝ := fun i => 1 - d i
  have hd' : ∀ i, d' i = 0 ∨ d' i = 1 := fun i => by
    rcases hd i with h | h <;> simp [d', h]
  have hmax := max_weighted_sum hn hc hd'
  have hsum' : ∑ i, d' i = (n : ℝ) - ∑ i, d i := (bernoulli_sum_bounds hd).2.2
  have hcomp : ∀ a ∈ admissibleWeights n c, ∑ i, d i * a i = 1 - ∑ i, d' i * a i := by
    intro a ha
    have h1 : ∑ i, d' i * a i = ∑ i, (a i - d i * a i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [d']; ring
    rw [h1, Finset.sum_sub_distrib, ha.2]
    ring
  have hminmax : 1 - min 1 (c * ((n : ℝ) - ∑ i, d i) / n) =
      max 0 (1 - c * ((n : ℝ) - ∑ i, d i) / n) := by
    rcases le_total 1 (c * ((n : ℝ) - ∑ i, d i) / n) with h | h
    · rw [min_eq_left h, sub_self, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]
  constructor
  · intro a ha
    rw [hcomp a ha, ← hminmax, ← hsum']
    linarith [hmax.1 a ha]
  · obtain ⟨a, ha, heq⟩ := hmax.2
    refine ⟨a, ha, ?_⟩
    rw [hcomp a ha, heq, hsum', hminmax]

lemma supDev_eq_exactSupDev {n : ℕ} (hn : 1 ≤ n) {c p : ℝ} (hc : 1 ≤ c) (hp0 : 0 < p)
    {d : Fin n → ℝ} (hd : ∀ i, d i = 0 ∨ d i = 1) :
    supDev n c p d = exactSupDev n c p (∑ i, d i) ∧
    ∃ a ∈ admissibleWeights n c, |(∑ i, d i * a i) / p - 1| = exactSupDev n c p (∑ i, d i) := by
  set k : ℝ := ∑ i, d i
  set S₁ : ℝ := min 1 (c * k / n)
  set S₂ : ℝ := max 0 (1 - c * ((n : ℝ) - k) / n)
  have hmax := max_weighted_sum hn hc hd
  have hmin := min_weighted_sum hn hc hd
  have hbound : ∀ a ∈ admissibleWeights n c,
      |(∑ i, d i * a i) / p - 1| ≤ exactSupDev n c p k := by
    intro a ha
    have hlo : S₂ ≤ ∑ i, d i * a i := hmin.1 a ha
    have hhi : ∑ i, d i * a i ≤ S₁ := hmax.1 a ha
    have habs : |∑ i, d i * a i - p| ≤ max |S₁ - p| |S₂ - p| := by
      rw [abs_le]
      constructor
      · have : p - S₂ ≤ |S₂ - p| := by rw [abs_sub_comm]; exact le_abs_self _
        linarith [le_max_right |S₁ - p| |S₂ - p|]
      · have : S₁ - p ≤ |S₁ - p| := le_abs_self _
        linarith [le_max_left |S₁ - p| |S₂ - p|]
    have heq : |(∑ i, d i * a i) / p - 1| = |∑ i, d i * a i - p| / p := by
      have : (∑ i, d i * a i) / p - 1 = (∑ i, d i * a i - p) / p := by field_simp
      rw [this, abs_div, abs_of_pos hp0]
    rw [heq, exactSupDev]
    exact div_le_div_of_nonneg_right habs hp0.le
  have hatt : ∃ a ∈ admissibleWeights n c,
      |(∑ i, d i * a i) / p - 1| = exactSupDev n c p k := by
    rcases le_total |S₂ - p| |S₁ - p| with h | h
    · obtain ⟨a, ha, heq⟩ := hmax.2
      refine ⟨a, ha, ?_⟩
      have hdiv : (∑ i, d i * a i) / p - 1 = (S₁ - p) / p := by
        rw [heq]; dsimp [S₁, k]; field_simp
      rw [hdiv, abs_div, abs_of_pos hp0, exactSupDev, max_eq_left h]
    · obtain ⟨a, ha, heq⟩ := hmin.2
      refine ⟨a, ha, ?_⟩
      have hdiv : (∑ i, d i * a i) / p - 1 = (S₂ - p) / p := by
        rw [heq]; dsimp [S₂, k]; field_simp
      rw [hdiv, abs_div, abs_of_pos hp0, exactSupDev, max_eq_right h]
  obtain ⟨a₀, ha₀, heq₀⟩ := hatt
  refine ⟨le_antisymm ?_ ?_, a₀, ha₀, heq₀⟩
  · apply csSup_le
    · exact ⟨_, ⟨a₀, ha₀, rfl⟩⟩
    · rintro y ⟨a, ha, rfl⟩
      exact hbound a ha
  · apply le_csSup
    · exact ⟨exactSupDev n c p k, by rintro y ⟨a, ha, rfl⟩; exact hbound a ha⟩
    · exact ⟨a₀, ha₀, heq₀.symm⟩

lemma exactSupDev_lt_iff {n : ℕ} (hn : 1 ≤ n) {c p t k : ℝ} (hc : 1 ≤ c) (hp0 : 0 < p)
    (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) (htp : t ≤ (1 - p) / p) (hk0 : 0 ≤ k) (hkn : k ≤ n) :
    exactSupDev n c p k < t ↔
      (1 - t) * p + c - 1 < c * k / n ∧ c * k / n < (1 + t) * p := by
  set S₁ : ℝ := min 1 (c * k / n)
  set S₂ : ℝ := max 0 (1 - c * ((n : ℝ) - k) / n)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hS2_le_S1 : S₂ ≤ S₁ := by
    refine max_le (le_min zero_le_one (div_nonneg (mul_nonneg (by linarith) hk0) hn0.le))
      (le_min ?_ ?_)
    · have : 0 ≤ c * ((n : ℝ) - k) / n := div_nonneg (mul_nonneg (by linarith) (by linarith)) hn0.le
      linarith
    · have : 1 - c * ((n : ℝ) - k) / n = 1 - c + c * k / n := by field_simp; ring
      linarith
  have hpt1 : (1 + t) * p ≤ 1 := by
    have : t * p ≤ 1 - p := (le_div_iff₀ hp0).mp htp
    linarith
  have hpt0 : 0 ≤ (1 - t) * p := mul_nonneg (by linarith) hp0.le
  rw [exactSupDev, div_lt_iff₀ hp0, max_lt_iff, abs_sub_lt_iff, abs_sub_lt_iff]
  have hS1_lt : S₁ < (1 + t) * p ↔ c * k / n < (1 + t) * p := by
    constructor
    · intro h
      rcases min_cases 1 (c * k / n) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · linarith
      · linarith
    · intro h; exact (min_le_right _ _).trans_lt h
  have hS2_gt : (1 - t) * p < S₂ ↔ (1 - t) * p + c - 1 < c * k / n := by
    have hrew : 1 - c * ((n : ℝ) - k) / n = 1 - c + c * k / n := by field_simp; ring
    dsimp [S₂]
    rw [hrew]
    constructor
    · intro h
      rcases max_cases 0 (1 - c + c * k / n) with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · linarith
      · linarith
    · intro h; exact (by linarith : (1 - t) * p < 1 - c + c * k / n).trans_le (le_max_right _ _)
  constructor
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩
    exact ⟨hS2_gt.mp (by linarith), hS1_lt.mp (by linarith)⟩
  · rintro ⟨hlo, hhi⟩
    have h2 : (1 - t) * p < S₂ := hS2_gt.mpr hlo
    have h1 : S₁ < (1 + t) * p := hS1_lt.mpr hhi
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end OMA.P_mo_244525

theorem OMA.solution : type_of% @OMA.S_mo_244525.main := by
  refine ⟨?_, ?_⟩
  · intro n hn c p hc hp0 _ d hd
    exact OMA.P_mo_244525.supDev_eq_exactSupDev hn hc hp0 hd
  · intro Ω _ P _ n hn c p t hc hp0 hp1 δ hmeas hbin _ _
    have hmain_red : 0 ≤ t ∧ t ≤ 1 ∧ t ≤ (1 - p) / p →
        P {ω | t ≤ OMA.S_mo_244525.supDev n c p (fun i => δ i ω)} =
          1 - P {ω | (1 - t) * p + c - 1 < c * (∑ i, δ i ω) / n ∧
            c * (∑ i, δ i ω) / n < (1 + t) * p} := by
      rintro ⟨ht0, ht1, htp⟩
      let E : Set Ω := {ω | (1 - t) * p + c - 1 < c * (∑ i, δ i ω) / n ∧
        c * (∑ i, δ i ω) / n < (1 + t) * p}
      have hsum_meas : Measurable (fun ω => ∑ i, δ i ω) :=
        Finset.measurable_sum Finset.univ fun i _ => hmeas i
      have hEm : MeasurableSet E := by
        have h1 : Measurable (fun ω => c * (∑ i, δ i ω) / n) :=
          (hsum_meas.const_mul c).div_const n
        exact (h1 measurableSet_Ioi).inter (h1 measurableSet_Iio)
      have hcompl : {ω | t ≤ OMA.S_mo_244525.supDev n c p (fun i => δ i ω)} = Eᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, E]
        have hsup := (OMA.P_mo_244525.supDev_eq_exactSupDev hn hc hp0 (fun i => hbin i ω)).1
        have hsb := OMA.P_mo_244525.bernoulli_sum_bounds (fun i => hbin i ω)
        have hlt := OMA.P_mo_244525.exactSupDev_lt_iff hn hc hp0 ht0 ht1 htp hsb.1 hsb.2.1
        rw [hsup, ← not_lt, hlt]
      rw [hcompl, prob_compl_eq_one_sub hEm]
    have hcollapse : 0 ≤ t ∧ t ≤ 1 ∧ t ≤ (1 - p) / p ∧ t ≤ (c - 1) / (2 * p) →
        P {ω | ∃ a ∈ OMA.S_mo_244525.admissibleWeights n c,
          t ≤ |(∑ i, δ i ω * a i) / p - 1|} = 1 := by
      rintro ⟨ht0, ht1, htp, htc⟩
      have hset : {ω | ∃ a ∈ OMA.S_mo_244525.admissibleWeights n c,
          t ≤ |(∑ i, δ i ω * a i) / p - 1|} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hsup := OMA.P_mo_244525.supDev_eq_exactSupDev hn hc hp0 (fun i => hbin i ω)
        obtain ⟨a, ha, heq⟩ := hsup.2
        refine ⟨a, ha, ?_⟩
        rw [heq]
        by_contra hlt
        push Not at hlt
        have hsb := OMA.P_mo_244525.bernoulli_sum_bounds (fun i => hbin i ω)
        have hiff := (OMA.P_mo_244525.exactSupDev_lt_iff hn hc hp0 ht0 ht1 htp hsb.1 hsb.2.1).mp hlt
        have h2pt : 2 * p * t ≤ c - 1 := by
          have := (le_div_iff₀ (by linarith : 0 < 2 * p)).mp htc
          linarith
        linarith
      rw [hset, measure_univ]
    refine ⟨hmain_red, hcollapse, ?_⟩
    rintro ⟨ht0, ht1, hrem⟩
    refine hcollapse ⟨ht0, ht1, ?_, ?_⟩
    · have h1 : (c - 1) / (c + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h2 : 0 ≤ 1 / p - 1 := by rw [sub_nonneg, le_div_iff₀ hp0]; linarith
      have h3 : ((c - 1) / (c + 1)) * (1 / p - 1) ≤ 1 * (1 / p - 1) :=
        mul_le_mul_of_nonneg_right h1 h2
      have h4 : 1 / p - 1 = (1 - p) / p := by field_simp
      linarith
    · have h1 : (1 - p) / (c + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have h2 : ((c - 1) / (c + 1)) * (1 / p - 1) = (c - 1) * ((1 - p) / (c + 1)) / p := by
        field_simp
      have h3 : (c - 1) * ((1 - p) / (c + 1)) / p ≤ (c - 1) * (1 / 2) / p := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by linarith)) hp0.le
      have h4 : (c - 1) * (1 / 2) / p = (c - 1) / (2 * p) := by ring
      linarith
