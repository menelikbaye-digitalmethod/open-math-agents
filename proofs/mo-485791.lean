import OMAStatements.S_mo_485791

/-!
# Finiteness of expected subcover size on the unit circle

We bound the expected minimal subcover size for random balls of radius `1 / j` (`j ≥ m > 1`)
on `UnitAddCircle` via an adaptive dyadic cover indexed directly by floor coordinates
`idx u k = ⌊u * (B * 2 ^ k)⌋₊` (`B = 16 * m`):
1. Each dyadic block `[m * 2^q, m * 2^(q+1))` misses a fixed pivot with probability at most
   `decay = exp (-3 / 4)` (satisfying `2 * decay < 1`), so a level-`k` cell is bad with
   probability at most `decay ^ (k + 1)`.
2. Summing expected bad cells over all levels `k` gives a finite geometric series, so almost
   surely some level `K` has no bad cells.
3. For any such sample, taking minimal good level `k ≤ K` via `Nat.find` for each point shows
   that level-`0` good cells plus good children of bad cells below level `K` cover the circle,
   yielding `subcoverSize ≤ B + 2 * ∑' k, badCells k`, whose expectation is finite.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace OMA.P_mo_485791

private noncomputable abbrev seqLaw : Measure (ℕ → UnitAddCircle) :=
  Measure.infinitePi (fun _ : ℕ => (volume : Measure UnitAddCircle))

private def misses (y : UnitAddCircle) (j : ℕ) : Set UnitAddCircle :=
  (Metric.closedBall y (3 / (4 * (j : ℝ))))ᶜ

private def bad (m k : ℕ) (y : UnitAddCircle) : Set (ℕ → UnitAddCircle) :=
  Set.pi (Finset.Ico m (m * 2 ^ (k + 1)) : Finset ℕ) (misses y)

private noncomputable def decay : ℝ := Real.exp (-(3 / 4 : ℝ))

private lemma decay_nonneg : 0 ≤ decay := (Real.exp_pos _).le

private lemma decay_small : 2 * decay < 1 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [decay, Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
  linarith

private lemma bad_bound (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (y : UnitAddCircle) :
    seqLaw (bad m k y) ≤ ENNReal.ofReal (decay ^ (k + 1)) := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp [AddCircle.measure_univ]⟩
  have hblock (M : ℕ) (hM : 2 ≤ M) :
      (∏ j ∈ Finset.Ico M (2 * M), volume (misses y j)) ≤ ENNReal.ofReal decay := by
    let c := Real.exp (-(3 / (4 * (M : ℝ))))
    have hmem (j : ℕ) (hj : j ∈ Finset.Ico M (2 * M)) : volume (misses y j) ≤ ENNReal.ofReal c := by
      obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hj
      have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hM.trans lo
      have hs : 2 * (3 / (4 * (j : ℝ))) ≤ 1 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
      rw [misses, measure_compl measurableSet_closedBall (measure_ne_top _ _),
        AddCircle.volume_closedBall, min_eq_right hs, measure_univ,
        show (2 : ℝ) * (3 / (4 * (j : ℝ))) = 3 / (2 * j) by ring,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hju : (j : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hi.le
      have hdiv : 3 / (4 * (M : ℝ)) ≤ 3 / (2 * (j : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      linarith [Real.add_one_le_exp (-(3 / (4 * (M : ℝ))))]
    calc ∏ j ∈ Finset.Ico M (2 * M), volume (misses y j)
        ≤ ∏ _j ∈ Finset.Ico M (2 * M), ENNReal.ofReal c := Finset.prod_le_prod' hmem
      _ = ENNReal.ofReal decay := by
        rw [Finset.prod_const, Nat.card_Ico, show 2 * M - M = M by omega,
          ← ENNReal.ofReal_pow (Real.exp_pos _).le, decay]
        congr 1
        rw [show c ^ M = Real.exp ((M : ℝ) * -(3 / (4 * (M : ℝ)))) from (Real.exp_nat_mul _ M).symm]
        congr 1
        have hM0 : (M : ℝ) ≠ 0 := by positivity
        field_simp [hM0]
  rw [bad, seqLaw, Measure.infinitePi_pi _ (t := misses y) fun _ _ => measurableSet_closedBall.compl]
  induction k with
  | zero => simpa [Nat.mul_comm] using hblock m hm
  | succ k ih =>
    let M := m * 2 ^ (k + 1)
    have hmM : m ≤ M := Nat.le_mul_of_pos_right m (by positivity)
    rw [show m * 2 ^ (k + 1 + 1) = 2 * M by dsimp [M]; ring,
      ← Finset.prod_Ico_consecutive _ hmM (by omega)]
    calc (∏ i ∈ Finset.Ico m M, volume (misses y i)) * ∏ i ∈ Finset.Ico M (2 * M), volume (misses y i)
        ≤ ENNReal.ofReal (decay ^ (k + 1)) * ENNReal.ofReal decay :=
          mul_le_mul' ih (hblock M (hm.trans hmM))
      _ = ENNReal.ofReal (decay ^ (k + 2)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg decay_nonneg _), ← pow_succ]

private noncomputable def pivot (B k i : ℕ) : UnitAddCircle := ((i : ℝ) / (B * 2 ^ k : ℕ) : ℝ)

open Classical in
private lemma exists_subcover (m K : ℕ) (hm : 1 < m) (x : ℕ → UnitAddCircle)
    (hlast : ∀ i < 16 * m * 2 ^ K, x ∉ bad m K (pivot (16 * m) K i)) :
    ∃ s : Finset ℕ,
      s.card ≤ 16 * m + 2 * ∑ k ∈ Finset.range K,
        ((Finset.range (16 * m * 2 ^ k)).filter (fun i => x ∈ bad m k (pivot (16 * m) k i))).card ∧
      (∀ j ∈ s, m ≤ j) ∧
      ∀ t : UnitAddCircle, ∃ j ∈ s, t ∈ Metric.ball (x j) (1 / (j : ℝ)) := by
  let B := 16 * m
  let badSet (k : ℕ) : Finset ℕ := (Finset.range (B * 2 ^ k)).filter (fun i => x ∈ bad m k (pivot B k i))
  let C : Finset (ℕ × ℕ) :=
    (Finset.range B).image (fun i => (0, i)) ∪
      (Finset.range K).biUnion fun k =>
        (badSet k).biUnion fun i => {(k + 1, 2 * i), (k + 1, 2 * i + 1)}
  let G : Finset (ℕ × ℕ) := C.filter fun p => x ∉ bad m p.1 (pivot B p.1 p.2)
  have hC_card : C.card ≤ B + 2 * ∑ k ∈ Finset.range K, (badSet k).card := by
    have h1 : ((Finset.range B).image fun i => (0, i)).card ≤ B :=
      Finset.card_image_le.trans_eq (Finset.card_range B)
    have h2 : ((Finset.range K).biUnion fun k =>
        (badSet k).biUnion fun i => ({(k + 1, 2 * i), (k + 1, 2 * i + 1)} : Finset (ℕ × ℕ))).card ≤
        2 * ∑ k ∈ Finset.range K, (badSet k).card := by
      refine Finset.card_biUnion_le.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => Finset.card_biUnion_le.trans ?_
      calc ∑ i ∈ badSet k, ({(k + 1, 2 * i), (k + 1, 2 * i + 1)} : Finset (ℕ × ℕ)).card
          ≤ ∑ _i ∈ badSet k, 2 := Finset.sum_le_sum fun i _ => Finset.card_le_two
        _ = 2 * (badSet k).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  have hgood : ∀ p ∈ G, ∃ j : ℕ, m ≤ j ∧ j < m * 2 ^ (p.1 + 1) ∧
      dist (x j) (pivot B p.1 p.2) ≤ 3 / (4 * (j : ℝ)) := fun p hp => by
    have hn : x ∉ bad m p.1 (pivot B p.1 p.2) := (Finset.mem_filter.mp hp).2
    simpa [bad, Set.mem_pi, misses, Metric.mem_closedBall, not_forall] using hn
  choose! pick hpick_ge hpick_lt hpick_dist using hgood
  refine ⟨G.image pick,
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hC_card),
    fun j hj => by obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj; exact hpick_ge p hp,
    fun t => ?_⟩
  have ht : t ∈ ((↑) : ℝ → UnitAddCircle) '' Ico 0 (0 + 1) :=
    (AddCircle.coe_image_Ico_eq (1 : ℝ) 0).symm ▸ mem_univ t
  obtain ⟨u, hu, rfl⟩ := ht
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u < 1 := by simpa using hu.2
  let idx (k : ℕ) : ℕ := ⌊u * (B * 2 ^ k : ℕ)⌋₊
  have hidx_lt (k : ℕ) : idx k < B * 2 ^ k := by
    have hpos : (0 : ℝ) < (B * 2 ^ k : ℕ) := by dsimp [B]; positivity
    exact (Nat.floor_lt (mul_nonneg hu0 hpos.le)).2 (by simpa using mul_lt_mul_of_pos_right hu1 hpos)
  have hex : ∃ k, x ∉ bad m k (pivot B k (idx k)) := ⟨K, hlast (idx K) (hidx_lt K)⟩
  let k := Nat.find hex
  have hk_good : x ∉ bad m k (pivot B k (idx k)) := Nat.find_spec hex
  have hk_le : k ≤ K := Nat.find_min' hex (hlast (idx K) (hidx_lt K))
  have hk_memC : (k, idx k) ∈ C := by
    cases hk : k with
    | zero =>
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨idx 0, Finset.mem_range.mpr (by simpa using hidx_lt 0), rfl⟩)
    | succ q =>
      have hq_bad : idx q ∈ badSet q := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hidx_lt q), by
          by_contra hg; exact Nat.find_min hex (by omega : q < k) hg⟩
      have hchild : idx (q + 1) = 2 * idx q ∨ idx (q + 1) = 2 * idx q + 1 := by
        have hmul : u * (B * 2 ^ (q + 1) : ℕ) = 2 * (u * (B * 2 ^ q : ℕ)) := by
          push_cast; rw [pow_succ]; ring
        have hlo : (2 * idx q : ℕ) ≤ idx (q + 1) := by
          refine Nat.le_floor ?_
          rw [hmul, Nat.cast_mul, Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hu0 (Nat.cast_nonneg _))) (by norm_num)
        have hhi : idx (q + 1) < 2 * idx q + 2 := by
          refine (Nat.floor_lt (mul_nonneg hu0 (Nat.cast_nonneg _))).2 ?_
          have hlt : u * (B * 2 ^ q : ℕ) < (idx q : ℝ) + 1 := Nat.lt_floor_add_one _
          calc u * (B * 2 ^ (q + 1) : ℕ) = 2 * (u * (B * 2 ^ q : ℕ)) := hmul
            _ < 2 * ((idx q : ℝ) + 1) := by linarith
            _ = ((2 * idx q + 2 : ℕ) : ℝ) := by push_cast; ring
        omega
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr (by omega),
        Finset.mem_biUnion.mpr ⟨idx q, hq_bad, ?_⟩⟩)
      rcases hchild with h | h <;> simp [h]
  have hpG : (k, idx k) ∈ G := Finset.mem_filter.mpr ⟨hk_memC, hk_good⟩
  let j := pick (k, idx k)
  refine ⟨j, Finset.mem_image_of_mem pick hpG, ?_⟩
  have hj_pos : 0 < j := lt_of_lt_of_le (by omega) (hpick_ge _ hpG)
  have hdist1 : dist (u : UnitAddCircle) (pivot B k (idx k)) ≤ 1 / (B * 2 ^ k : ℕ) := by
    have hD : (0 : ℝ) < (B * 2 ^ k : ℕ) := by dsimp [B]; positivity
    change dist (u : UnitAddCircle) (((idx k : ℝ) / (B * 2 ^ k : ℕ) : ℝ) : UnitAddCircle) ≤ _
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    refine (QuotientAddGroup.norm_mk_le_norm (m := u - (idx k : ℝ) / (B * 2 ^ k : ℕ))).trans ?_
    have h1 : (idx k : ℝ) / (B * 2 ^ k : ℕ) ≤ u :=
      (div_le_iff₀ hD).2 (Nat.floor_le (mul_nonneg hu0 (Nat.cast_nonneg _)))
    have h2 : u < ((idx k : ℝ) + 1) / (B * 2 ^ k : ℕ) :=
      (lt_div_iff₀ hD).2 (Nat.lt_floor_add_one _)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith [show ((idx k : ℝ) + 1) / (B * 2 ^ k : ℕ) =
      (idx k : ℝ) / (B * 2 ^ k : ℕ) + 1 / (B * 2 ^ k : ℕ) by ring]
  have h4j : 4 * (j : ℝ) < ((B * 2 ^ k : ℕ) : ℝ) := by
    have hlt : j < m * 2 ^ (k + 1) := hpick_lt _ hpG
    have : 4 * j < B * 2 ^ k := by
      have : B * 2 ^ k = 8 * (m * 2 ^ (k + 1)) := by dsimp [B]; rw [pow_succ]; ring
      omega
    exact_mod_cast this
  have hlen : 1 / ((B * 2 ^ k : ℕ) : ℝ) < 1 / (4 * (j : ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) h4j
  rw [Metric.mem_ball]
  calc dist (u : UnitAddCircle) (x j)
      ≤ dist (u : UnitAddCircle) (pivot B k (idx k)) + dist (pivot B k (idx k)) (x j) :=
        dist_triangle _ _ _
    _ ≤ 1 / ((B * 2 ^ k : ℕ) : ℝ) + 3 / (4 * (j : ℝ)) :=
        add_le_add hdist1 (dist_comm (x j) _ ▸ hpick_dist _ hpG)
    _ < 1 / (4 * (j : ℝ)) + 3 / (4 * (j : ℝ)) := by linarith
    _ = 1 / (j : ℝ) := by field_simp; ring

private lemma main_proof : type_of% @OMA.S_mo_485791.main := by
  classical
  intro m hm
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp [AddCircle.measure_univ]⟩
  let B := 16 * m
  let E (k i : ℕ) := bad m k (pivot B k i)
  have hEm (k i : ℕ) : MeasurableSet (E k i) :=
    MeasurableSet.pi (Finset.Ico m (m * 2 ^ (k + 1))).countable_toSet
      fun _ _ => measurableSet_closedBall.compl
  let val (k : ℕ) (x : ℕ → UnitAddCircle) : ℝ≥0∞ :=
    ∑ i ∈ Finset.range (B * 2 ^ k), (E k i).indicator (1 : (ℕ → UnitAddCircle) → ℝ≥0∞) x
  have hvm (k : ℕ) : Measurable (val k) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (hEm k i)
  have hval_int (k : ℕ) : ∫⁻ x, val k x ∂seqLaw ≤ ENNReal.ofReal ((B * decay) * (2 * decay) ^ k) := by
    change (∫⁻ x, ∑ i ∈ Finset.range (B * 2 ^ k), (E k i).indicator 1 x ∂seqLaw) ≤ _
    rw [lintegral_finsetSum (f := fun i => (E k i).indicator (1 : (ℕ → UnitAddCircle) → ℝ≥0∞)) _
      fun i _ => measurable_const.indicator (hEm k i)]
    calc ∑ i ∈ Finset.range (B * 2 ^ k), ∫⁻ x, (E k i).indicator 1 x ∂seqLaw
        ≤ ∑ _i ∈ Finset.range (B * 2 ^ k), ENNReal.ofReal (decay ^ (k + 1)) :=
          Finset.sum_le_sum fun i _ =>
            (lintegral_indicator_one_le (E k i)).trans (bad_bound m hm k _)
      _ = ENNReal.ofReal ((B * decay) * (2 * decay) ^ k) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            show ((B : ℝ) * decay) * (2 * decay) ^ k = (B * 2 ^ k : ℕ) * decay ^ (k + 1) by
              push_cast; rw [mul_pow, pow_succ]; ring,
            ENNReal.ofReal_mul (by positivity)]
          simp
  let total (x : ℕ → UnitAddCircle) : ℝ≥0∞ := ∑' k, val k x
  have htm : Measurable total := Measurable.tsum hvm
  have htot_lt : ∫⁻ x, total x ∂seqLaw < ⊤ := by
    have hq_nn : 0 ≤ decay := decay_nonneg
    have hle : ∫⁻ x, total x ∂seqLaw ≤ ENNReal.ofReal ((B * decay) / (1 - 2 * decay)) := by
      change (∫⁻ x, ∑' k, val k x ∂seqLaw) ≤ _
      rw [lintegral_tsum fun k => (hvm k).aemeasurable]
      refine (ENNReal.tsum_le_tsum hval_int).trans_eq ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          ((summable_geometric_of_lt_one (by positivity) decay_small).mul_left _),
        tsum_mul_left, tsum_geometric_of_lt_one (by positivity) decay_small, div_eq_mul_inv]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have hmajor : ∀ᵐ x ∂seqLaw,
      sInf {k : ℝ≥0∞ | ∃ s : Finset ℕ, k = s.card ∧ (∀ n ∈ s, m ≤ n) ∧
        ∀ t : UnitAddCircle, ∃ n ∈ s, t ∈ Metric.ball (x n) (1 / (n : ℝ))} ≤
      (B : ℝ≥0∞) + 2 * total x := by
    filter_upwards [ae_lt_top htm htot_lt.ne] with x hx
    have hval_eq (k : ℕ) :
        val k x = (((Finset.range (B * 2 ^ k)).filter fun i => x ∈ E k i).card : ℝ≥0∞) := by
      simp [val, Set.indicator_apply]
    have hex_zero : ∃ K : ℕ, ∀ i < B * 2 ^ K, x ∉ E K i := by
      by_contra! hall
      have h1 (k : ℕ) : (1 : ℝ≥0∞) ≤ val k x := by
        obtain ⟨i, hi, hxi⟩ := hall k
        rw [hval_eq]
        exact_mod_cast Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hxi⟩⟩
      exact hx.not_ge ((ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm.trans_le
        (ENNReal.tsum_le_tsum h1))
    obtain ⟨K, hK⟩ := hex_zero
    obtain ⟨s, hcard, hs, hcov⟩ := exists_subcover m K hm x hK
    apply le_trans (b := (s.card : ℝ≥0∞))
    · exact sInf_le ⟨s, rfl, hs, hcov⟩
    have hle_cast : (s.card : ℝ≥0∞) ≤ (B : ℝ≥0∞) + 2 * ∑ k ∈ Finset.range K, val k x := by
      simp_rw [hval_eq]
      exact_mod_cast hcard
    refine hle_cast.trans ?_
    gcongr
    exact ENNReal.sum_le_tsum _
  refine (lintegral_mono_ae hmajor).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const_mul _ htm, lintegral_const, measure_univ,
    mul_one]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top B, ENNReal.mul_lt_top (by simp) htot_lt⟩

end OMA.P_mo_485791

theorem OMA.solution : type_of% @OMA.S_mo_485791.main :=
  OMA.P_mo_485791.main_proof
