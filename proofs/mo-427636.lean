import OMAStatements.S_mo_427636

open MeasureTheory Set Filter Function OMA.S_mo_427636
open scoped ENNReal Topology

namespace OMA

private theorem choose_subseries (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (hs : Summable u)
    (hsmall : ∀ n, u n ≤ ∑' j, u (j + (n + 1)))
    (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ ∑' j, u j) :
    ∃ S : Set ℕ, ∑' n : S, u n = t := by
  classical
  let tail (n : ℕ) := ∑' j, u (j + n)
  have hstep (n : ℕ) : tail n = u n + tail (n + 1) := by
    have h := ((summable_nat_add_iff n).2 hs).tsum_eq_zero_add
    simpa [tail, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  let step (n : ℕ) (r : ℝ) := r - (if u n ≤ r then u n else 0)
  let rem : ℕ → ℝ := Nat.rec t step
  let S : Set ℕ := {n | u n ≤ rem n}
  have hrec (n : ℕ) : rem (n + 1) = rem n - S.indicator u n := by
    change step n (rem n) = _
    rfl
  have hinv (n : ℕ) : 0 ≤ rem n ∧ rem n ≤ tail n := by
    induction n with
    | zero => exact ⟨ht, by simpa [rem, tail] using hbound⟩
    | succ n ih =>
      have h := ih.2
      rw [hstep] at h
      change 0 ≤ step n (rem n) ∧ step n (rem n) ≤ tail (n + 1)
      rcases em (u n ≤ rem n) with hp | hp
      · simp only [step, if_pos hp]
        exact ⟨sub_nonneg.mpr hp, by linarith⟩
      · simp only [step, if_neg hp, sub_zero]
        exact ⟨ih.1, (le_of_not_ge hp).trans (hsmall n)⟩
  have hsums (n : ℕ) : (∑ i ∈ Finset.range n, S.indicator u i) = t - rem n := by
    induction n with
    | zero => simp [rem]
    | succ n ih => rw [Finset.sum_range_succ, ih, hrec]; ring
  have hlim : Tendsto tail atTop (𝓝 0) := tendsto_sum_nat_add u
  have hrem : Tendsto rem atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => (hinv n).1) (fun n => (hinv n).2)
  have hsum : HasSum (S.indicator u) t :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun n => indicator_nonneg (fun i _ => hu i) n) t).2
      (by simpa only [hsums, sub_zero] using tendsto_const_nhds.sub hrem)
  exact ⟨S, by rw [tsum_subtype]; exact hsum.tsum_eq⟩

private noncomputable def weight (a : ℝ) (k : ℤ) : ℝ :=
  (2 : ℝ) ^ k / (1 + Real.exp (a * (2 : ℝ) ^ k))

private theorem weight_nonneg (a : ℝ) (k : ℤ) : 0 ≤ weight a k := by
  unfold weight
  positivity

private theorem choose_weights (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (htotal : ∑' k, ENNReal.ofReal (weight a k) = ENNReal.ofReal (1 / a)) :
    ∃ I : Set ℤ, ∑' k : I, ENNReal.ofReal (weight a k) = ENNReal.ofReal (1 / b) := by
  classical
  have hb : 0 < b := ha.trans hab
  have ht : 0 < 1 / b := by positivity
  have hlt : ENNReal.ofReal (1 / b) < ∑' k, ENNReal.ofReal (weight a k) := by
    rw [htotal]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le |>.2 (one_div_lt_one_div_of_lt ha hab)
  have hsumNN : Summable (fun k => (weight a k).toNNReal) := by
    apply ENNReal.tsum_coe_ne_top_iff_summable.mp
    exact htotal.trans_ne ENNReal.ofReal_ne_top
  have hsum : Summable (weight a) := by
    simpa only [Real.coe_toNNReal _ (weight_nonneg a _)] using NNReal.summable_coe.mpr hsumNN
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hlt
  obtain ⟨s : Finset ℤ, hsum_s⟩ := hlt
  have hne : s.Nonempty := by
    by_contra! he
    simp [he] at hsum_s
  let K : ℤ := s.sup' hne id
  let idx (n : ℕ) : ℤ := K - n
  have hinj : Injective idx := by
    intro i j h
    change K - (i : ℤ) = K - (j : ℤ) at h
    omega
  let u (n : ℕ) : ℝ := weight a (idx n)
  have hu (n : ℕ) : 0 ≤ u n := weight_nonneg _ _
  have hsu : Summable u := hsum.comp_injective hinj
  have hbound : 1 / b ≤ ∑' n, u n := by
    let s' := s.image (fun k => (K - k).toNat)
    let e : ℕ ↪ ℤ := ⟨idx, hinj⟩
    have hs' : s ⊆ s'.map e := by
      intro k hk
      have hkK : k ≤ K := Finset.le_sup' id hk
      refine Finset.mem_map.mpr ⟨(K - k).toNat, Finset.mem_image_of_mem _ hk, ?_⟩
      change K - ↑(K - k).toNat = k
      omega
    have h := (Finset.sum_le_sum_of_subset_of_nonneg hs'
      (fun k _ _ => weight_nonneg a k)).trans
        (show (∑ k ∈ s'.map e, weight a k) ≤ ∑' n, u n from by
          rw [Finset.sum_map]
          change (∑ n ∈ s', u n) ≤ ∑' n, u n
          exact hsu.sum_le_tsum s' (fun n _ => hu n))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => weight_nonneg a k),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le] at hsum_s
    exact hsum_s.le.trans h
  have hsmall (n : ℕ) : u n ≤ ∑' j, u (j + (n + 1)) := by
    have hgeo : HasSum (fun j : ℕ => u n * (1 / 2 : ℝ) ^ (j + 1)) (u n) := by
      have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (u n * (1 / 2))
      have he (j : ℕ) : u n * (1 / 2 : ℝ) * (1 / 2) ^ j =
          u n * (1 / 2) ^ (j + 1) := by rw [pow_succ]; ring
      have hval : u n * (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = u n := by ring
      simpa only [he, hval] using h
    rw [← hgeo.tsum_eq]
    apply hgeo.summable.tsum_le_tsum _ ((summable_nat_add_iff (n + 1)).2 hsu)
    intro j
    have hidx : idx (j + (n + 1)) = idx n - ((j + 1 : ℕ) : ℤ) := by
      dsimp [idx]
      omega
    have hle : (2 : ℝ) ^ idx (j + (n + 1)) ≤ (2 : ℝ) ^ idx n := by
      apply zpow_le_zpow_right₀ (by norm_num)
      rw [hidx]
      omega
    have hp : (2 : ℝ) ^ idx (j + (n + 1)) =
        (2 : ℝ) ^ idx n * (1 / 2 : ℝ) ^ (j + 1) := by
      rw [hidx, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv, ← inv_pow]
      norm_num
    change weight a (idx n) * (1 / 2 : ℝ) ^ (j + 1) ≤ weight a (idx (j + (n + 1)))
    unfold weight
    rw [div_mul_eq_mul_div₀, ← hp]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact add_le_add_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle ha.le)) _
  obtain ⟨S, hS⟩ := choose_subseries u hu hsu hsmall (1 / b) ht.le hbound
  let I := idx '' S
  refine ⟨I, ?_⟩
  let e : S ≃ I := Equiv.Set.image idx S hinj
  rw [← e.tsum_eq]
  change (∑' n : S, ENNReal.ofReal (u n)) = _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n : S => hu n)
    (hsu.comp_injective Subtype.val_injective), hS]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_427636.main := by
  intro Ω _ μ _ A a b ha hab hA hprob htotal
  have hm (k : ℤ) : Measurable (weightedBernoulli A k) :=
    measurable_const.indicator (hA k)
  have hInt (k : ℤ) : (∫⁻ ω, weightedBernoulli A k ω ∂μ) = ENNReal.ofReal (weight a k) := by
    unfold weightedBernoulli
    rw [lintegral_indicator_const (hA k), hprob,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold weight
    ring
  rw [lintegral_tsum (fun k => (hm k).aemeasurable)] at htotal
  simp_rw [hInt] at htotal
  obtain ⟨I, hI⟩ := choose_weights a b ha hab htotal
  refine ⟨I, ?_⟩
  rw [lintegral_tsum (fun k : I => (hm k).aemeasurable)]
  simpa only [hInt] using hI
