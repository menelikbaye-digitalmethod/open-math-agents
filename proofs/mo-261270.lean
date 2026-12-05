import OMAStatements.S_mo_261270
import Mathlib

open MeasureTheory

namespace OMA_mo_261270_Proof

open OMA.S_mo_261270

private noncomputable def vecField (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.log 4 * x 0, -(Real.log 4) * x 1, 0]

private noncomputable def flow (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.exp (Real.log 4 * t) * x 0, Real.exp (-(Real.log 4) * t) * x 1, x 2]

private lemma contDiff_vecField : ContDiff ℝ (⊤ : ℕ∞) vecField := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ => Real.log 4 * x 0)
    exact contDiff_const.mul (contDiff_apply ℝ ℝ 0)
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ => -(Real.log 4) * x 1)
    exact contDiff_const.mul (contDiff_apply ℝ ℝ 1)
  · change ContDiff ℝ (⊤ : ℕ∞) (fun _ : Fin 3 → ℝ => (0 : ℝ))
    exact contDiff_const

private lemma flow_zero (x : Fin 3 → ℝ) : flow 0 x = x := by
  ext i
  fin_cases i <;> simp [flow]

private lemma flow_add (s t : ℝ) (x : Fin 3 → ℝ) : flow (s + t) x = flow s (flow t x) := by
  ext i
  fin_cases i
  · simp [flow, mul_add, Real.exp_add, mul_assoc]
  · simp [flow, mul_add, Real.exp_add, mul_assoc]
  · simp [flow]

private lemma flow_hasDerivAt (t : ℝ) (x : Fin 3 → ℝ) :
    HasDerivAt (fun s => flow s x) (vecField (flow t x)) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · change HasDerivAt (fun s => Real.exp (Real.log 4 * s) * x 0)
      (Real.log 4 * (Real.exp (Real.log 4 * t) * x 0)) t
    have h1 : HasDerivAt (fun s => Real.log 4 * s) (Real.log 4) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.log 4)
    have h2 : HasDerivAt (fun s => Real.exp (Real.log 4 * s))
        (Real.exp (Real.log 4 * t) * Real.log 4) t := h1.exp
    rw [show Real.log 4 * (Real.exp (Real.log 4 * t) * x 0) =
        Real.exp (Real.log 4 * t) * Real.log 4 * x 0 by ring]
    exact h2.mul_const (x 0)
  · change HasDerivAt (fun s => Real.exp (-(Real.log 4) * s) * x 1)
      (-(Real.log 4) * (Real.exp (-(Real.log 4) * t) * x 1)) t
    have h1 : HasDerivAt (fun s => -(Real.log 4) * s) (-(Real.log 4)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(Real.log 4))
    have h2 : HasDerivAt (fun s => Real.exp (-(Real.log 4) * s))
        (Real.exp (-(Real.log 4) * t) * -(Real.log 4)) t := h1.exp
    rw [show -(Real.log 4) * (Real.exp (-(Real.log 4) * t) * x 1) =
        Real.exp (-(Real.log 4) * t) * -(Real.log 4) * x 1 by ring]
    exact h2.mul_const (x 1)
  · change HasDerivAt (fun _ => x 2) 0 t
    exact hasDerivAt_const t (x 2)

private lemma flow_sensitive :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x : Fin 3 → ℝ, ∀ δ : ℝ, 0 < δ →
      ∃ y : Fin 3 → ℝ, dist x y = δ ∧
        ∀ t : ℝ, 0 ≤ t → dist (flow t x) (flow t y) = Real.exp (lam * t) * δ := by
  refine ⟨Real.log 4, Real.log_pos (by norm_num), ?_⟩
  intro x δ hδ
  refine ⟨![x 0 + δ, x 1, x 2], ?_, ?_⟩
  · rw [dist_eq_norm]
    have h0 : ‖(x - ![x 0 + δ, x 1, x 2]) 0‖ = δ := by
      simp [Real.norm_eq_abs, abs_of_pos hδ]
    have h1 : ‖(x - ![x 0 + δ, x 1, x 2]) 1‖ = 0 := by simp
    have h2 : ‖(x - ![x 0 + δ, x 1, x 2]) 2‖ = 0 := by simp
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg hδ.le]
      intro i
      fin_cases i
      · exact h0.le
      · exact h1.le.trans hδ.le
      · exact h2.le.trans hδ.le
    · calc δ = ‖(x - ![x 0 + δ, x 1, x 2]) 0‖ := h0.symm
        _ ≤ ‖x - ![x 0 + δ, x 1, x 2]‖ := norm_le_pi_norm _ 0
  · intro t _ht
    rw [dist_eq_norm]
    have hexp : 0 < Real.exp (Real.log 4 * t) := Real.exp_pos _
    have hc : 0 ≤ Real.exp (Real.log 4 * t) * δ := mul_nonneg hexp.le hδ.le
    have h0 : ‖(flow t x - flow t ![x 0 + δ, x 1, x 2]) 0‖ = Real.exp (Real.log 4 * t) * δ := by
      simp only [Pi.sub_apply, flow, Matrix.cons_val_zero]
      have : Real.exp (Real.log 4 * t) * x 0 - Real.exp (Real.log 4 * t) * (x 0 + δ) =
          -(Real.exp (Real.log 4 * t) * δ) := by ring
      rw [this, norm_neg, Real.norm_of_nonneg hc]
    have h1 : ‖(flow t x - flow t ![x 0 + δ, x 1, x 2]) 1‖ = 0 := by
      simp [flow]
    have h2 : ‖(flow t x - flow t ![x 0 + δ, x 1, x 2]) 2‖ = 0 := by
      simp [flow]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg hc]
      intro i
      fin_cases i
      · exact h0.le
      · exact h1.le.trans hc
      · exact h2.le.trans hc
    · calc Real.exp (Real.log 4 * t) * δ
          = ‖(flow t x - flow t ![x 0 + δ, x 1, x 2]) 0‖ := h0.symm
        _ ≤ ‖flow t x - flow t ![x 0 + δ, x 1, x 2]‖ := norm_le_pi_norm _ 0

private def digit (b : Bool) : ℝ := if b then 2 else 1

private noncomputable def encode (ω : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, digit (ω k) * (4 : ℝ)⁻¹ ^ (k + 1)

private noncomputable def embed (ω : ℕ → Bool) : Fin 3 → ℝ :=
  ![encode ω, 0, 0]

private noncomputable def obs (x : Fin 3 → ℝ) : Bool :=
  decide ((1 : ℝ) / 2 < Int.fract (x 0))

private lemma summable_inv_four_succ : Summable (fun k : ℕ => (4 : ℝ)⁻¹ ^ (k + 1)) := by
  have h : Summable (fun k : ℕ => (4 : ℝ)⁻¹ ^ k) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  simpa [pow_succ'] using h.mul_left (4 : ℝ)⁻¹

private lemma tsum_inv_four_succ : ∑' k : ℕ, (4 : ℝ)⁻¹ ^ (k + 1) = (1 : ℝ) / 3 := by
  have h : ∑' k : ℕ, (4 : ℝ)⁻¹ ^ k = (1 - (4 : ℝ)⁻¹)⁻¹ :=
    tsum_geometric_of_lt_one (by positivity) (by norm_num)
  calc ∑' k : ℕ, (4 : ℝ)⁻¹ ^ (k + 1)
      = ∑' k : ℕ, (4 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ k := by
          congr 1; ext k; rw [pow_succ']
    _ = (4 : ℝ)⁻¹ * ∑' k : ℕ, (4 : ℝ)⁻¹ ^ k := tsum_mul_left
    _ = (4 : ℝ)⁻¹ * (1 - (4 : ℝ)⁻¹)⁻¹ := by rw [h]
    _ = 1 / 3 := by norm_num

private lemma summable_encode (ω : ℕ → Bool) :
    Summable (fun k : ℕ => digit (ω k) * (4 : ℝ)⁻¹ ^ (k + 1)) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (summable_inv_four_succ.mul_left 2)
  · have hpos : 0 ≤ digit (ω k) := by cases ω k <;> norm_num [digit]
    exact mul_nonneg hpos (by positivity)
  · have hle : digit (ω k) ≤ 2 := by cases ω k <;> norm_num [digit]
    exact mul_le_mul_of_nonneg_right hle (by positivity)

private lemma encode_ge (ω : ℕ → Bool) : (1 : ℝ) / 3 ≤ encode ω := by
  rw [← tsum_inv_four_succ]
  refine (summable_inv_four_succ).tsum_le_tsum (fun k => ?_) (summable_encode ω)
  have hge : 1 ≤ digit (ω k) := by cases ω k <;> norm_num [digit]
  calc (4 : ℝ)⁻¹ ^ (k + 1) = 1 * (4 : ℝ)⁻¹ ^ (k + 1) := (one_mul _).symm
    _ ≤ digit (ω k) * (4 : ℝ)⁻¹ ^ (k + 1) := mul_le_mul_of_nonneg_right hge (by positivity)

private lemma encode_le (ω : ℕ → Bool) : encode ω ≤ (2 : ℝ) / 3 := by
  have h2 : ∑' k : ℕ, (2 : ℝ) * (4 : ℝ)⁻¹ ^ (k + 1) = 2 / 3 := by
    rw [tsum_mul_left, tsum_inv_four_succ]; norm_num
  rw [← h2]
  refine (summable_encode ω).tsum_le_tsum (fun k => ?_) (summable_inv_four_succ.mul_left 2)
  have hle : digit (ω k) ≤ 2 := by cases ω k <;> norm_num [digit]
  exact mul_le_mul_of_nonneg_right hle (by positivity)

private lemma encode_shift (ω : ℕ → Bool) :
    4 * encode ω = digit (ω 0) + encode (fun k => ω (k + 1)) := by
  have hsplit := (summable_encode ω).tsum_eq_zero_add
  unfold encode
  rw [hsplit]
  have htail :
      ∑' k : ℕ, digit (ω (k + 1)) * (4 : ℝ)⁻¹ ^ (k + 1 + 1) =
        (4 : ℝ)⁻¹ * ∑' k : ℕ, digit (ω (k + 1)) * (4 : ℝ)⁻¹ ^ (k + 1) := by
    rw [← tsum_mul_left]
    congr 1
    ext k
    rw [pow_succ']
    ring
  rw [htail]
  ring

private lemma encode_shift_iter (n : ℕ) (ω : ℕ → Bool) :
    ∃ m : ℤ, (4 : ℝ) ^ n * encode ω = (m : ℝ) + encode (fun k => ω (k + n)) := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ n ih =>
    rcases ih with ⟨m, hm⟩
    refine ⟨4 * m + (if ω n then 2 else 1), ?_⟩
    have hsh := encode_shift (fun k => ω (k + n))
    have hdig : digit (ω n) = ((if ω n then (2 : ℤ) else 1 : ℤ) : ℝ) := by
      cases ω n <;> simp [digit]
    calc (4 : ℝ) ^ (n + 1) * encode ω
        = 4 * ((4 : ℝ) ^ n * encode ω) := by rw [pow_succ']; ring
      _ = 4 * ((m : ℝ) + encode (fun k => ω (k + n))) := by rw [hm]
      _ = 4 * (m : ℝ) + 4 * encode (fun k => ω (k + n)) := by ring
      _ = 4 * (m : ℝ) + (digit (ω n) + encode (fun k => ω (k + 1 + n))) := by
          rw [hsh]; simp
      _ = ((4 * m + if ω n then 2 else 1 : ℤ) : ℝ) + encode (fun k => ω (k + (n + 1))) := by
          push_cast [hdig]
          have : (fun k => ω (k + 1 + n)) = (fun k => ω (k + (n + 1))) := by
            ext k; congr 1; omega
          rw [this]
          ring

private lemma fract_four_pow_mul_encode (n : ℕ) (ω : ℕ → Bool) :
    Int.fract ((4 : ℝ) ^ n * encode ω) = encode (fun k => ω (k + n)) := by
  rcases encode_shift_iter n ω with ⟨m, hm⟩
  rw [hm, Int.fract_intCast_add]
  exact Int.fract_eq_self.mpr ⟨by linarith [encode_ge (fun k => ω (k + n))],
    by linarith [encode_le (fun k => ω (k + n))]⟩

private lemma encode_lt_half_of_false (ω : ℕ → Bool) (h0 : ω 0 = false) :
    encode ω < (1 : ℝ) / 2 := by
  have hsh := encode_shift ω
  have hle := encode_le (fun k => ω (k + 1))
  rw [h0] at hsh
  simp [digit] at hsh
  linarith

private lemma half_lt_encode_of_true (ω : ℕ → Bool) (h0 : ω 0 = true) :
    (1 : ℝ) / 2 < encode ω := by
  have hsh := encode_shift ω
  have hge := encode_ge (fun k => ω (k + 1))
  rw [h0] at hsh
  simp [digit] at hsh
  linarith

private lemma obs_flow_embed (n : ℕ) (ω : ℕ → Bool) :
    obs (flow (n : ℝ) (embed ω)) = ω n := by
  have h0 : (flow (n : ℝ) (embed ω)) 0 = (4 : ℝ) ^ n * encode ω := by
    simp only [flow, embed, Matrix.cons_val_zero]
    rw [mul_comm (Real.log 4) (n : ℝ), Real.exp_nat_mul, Real.exp_log (by norm_num)]
  unfold obs
  rw [h0, fract_four_pow_mul_encode]
  cases hn : ω n
  · have hlt : encode (fun k => ω (k + n)) < 1 / 2 :=
      encode_lt_half_of_false (fun k => ω (k + n)) (by simpa using hn)
    exact decide_eq_false (not_lt.mpr hlt.le)
  · have hgt : 1 / 2 < encode (fun k => ω (k + n)) :=
      half_lt_encode_of_true (fun k => ω (k + n)) (by simpa using hn)
    exact decide_eq_true hgt

private lemma continuous_encode : Continuous encode := by
  refine continuous_tsum (fun k => ?_) (summable_inv_four_succ.mul_left 2) (fun k ω => ?_)
  · exact ((continuous_of_discreteTopology (f := digit)).comp (continuous_apply k)).mul continuous_const
  · have hpos : 0 ≤ digit (ω k) := by cases ω k <;> norm_num [digit]
    have hnonneg : 0 ≤ digit (ω k) * (4 : ℝ)⁻¹ ^ (k + 1) := mul_nonneg hpos (by positivity)
    have hle : digit (ω k) ≤ 2 := by cases ω k <;> norm_num [digit]
    rw [Real.norm_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_right hle (by positivity)

private lemma continuous_embed : Continuous embed := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact continuous_encode
  · exact continuous_const
  · exact continuous_const

private lemma measurable_obs : Measurable obs := by
  have hset : MeasurableSet {x : Fin 3 → ℝ | (1 : ℝ) / 2 < Int.fract (x 0)} :=
    measurableSet_lt measurable_const (measurable_fract.comp (measurable_pi_apply 0))
  have hEq : obs = fun x => if (1 : ℝ) / 2 < Int.fract (x 0) then true else false := by
    ext x
    by_cases hx : (1 : ℝ) / 2 < Int.fract (x 0)
    · rw [if_pos hx]; exact decide_eq_true hx
    · rw [if_neg hx]; exact decide_eq_false hx
  rw [hEq]
  exact Measurable.ite hset measurable_const measurable_const

private noncomputable def bernoulliMeas (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private lemma isProbabilityMeasure_bernoulliMeas {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliMeas p) := by
  constructor
  simp only [bernoulliMeas, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
  simp

private lemma bernoulliMeas_singleton {p : ℝ} (b : Bool) :
    bernoulliMeas p {b} = ENNReal.ofReal (bernoulliWeight p b) := by
  cases b <;> simp [bernoulliMeas, bernoulliWeight]

private noncomputable def prodBernoulli (p : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => bernoulliMeas p)

private lemma prodBernoulli_fin_singleton {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (N : ℕ) (a : Fin N → Bool) :
    prodBernoulli p {ω : ℕ → Bool | ∀ k : Fin N, ω k = a k} =
      ENNReal.ofReal (∏ k : Fin N, bernoulliWeight p (a k)) := by
  have : IsProbabilityMeasure (bernoulliMeas p) :=
    isProbabilityMeasure_bernoulliMeas hp0 hp1
  let s : Finset ℕ := Finset.range N
  let t : ∀ i : s, Set Bool := fun i => {a ⟨i.1, Finset.mem_range.mp i.2⟩}
  have hset : {ω : ℕ → Bool | ∀ k : Fin N, ω k = a k} =
      MeasureTheory.cylinder s (Set.univ.pi t) := by
    ext ω
    simp only [MeasureTheory.mem_cylinder, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_singleton_iff, t, s]
    constructor
    · intro h i
      exact h ⟨i.1, Finset.mem_range.mp i.2⟩
    · intro h k
      exact h ⟨k.1, Finset.mem_range.mpr k.2⟩
  rw [hset, prodBernoulli, Measure.infinitePi_cylinder _ (MeasurableSet.univ_pi fun _ => measurableSet_singleton _)]
  rw [Measure.pi_pi]
  simp only [bernoulliMeas_singleton]
  have hprod :
      ∏ i : s, ENNReal.ofReal (bernoulliWeight p (a ⟨i.1, Finset.mem_range.mp i.2⟩)) =
        ∏ k : Fin N, ENNReal.ofReal (bernoulliWeight p (a k)) := by
    refine Fintype.prod_equiv
      { toFun := fun i => ⟨i.1, Finset.mem_range.mp i.2⟩
        invFun := fun k => ⟨k.1, Finset.mem_range.mpr k.2⟩
        left_inv := fun i => by ext; rfl
        right_inv := fun k => by ext; rfl } _ _ (fun _ => rfl)
  rw [hprod]
  symm
  exact ENNReal.ofReal_prod_of_nonneg (fun k _ => by
    cases a k <;> simp [bernoulliWeight, hp0, sub_nonneg.mpr hp1])

private lemma prodBernoulli_fin_event {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (N : ℕ) (A : Set (Fin N → Bool)) :
    (prodBernoulli p {ω : ℕ → Bool | (fun k : Fin N => ω k) ∈ A}).toReal =
      iidBernoulliProb p A := by
  classical
  let Af : Finset (Fin N → Bool) := Finset.univ.filter (· ∈ A)
  have hdecomp : {ω : ℕ → Bool | (fun k : Fin N => ω k) ∈ A} =
      ⋃ a ∈ Af, {ω : ℕ → Bool | ∀ k : Fin N, ω k = a k} := by
    ext ω
    simp only [Set.mem_iUnion, Af, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hω
      exact ⟨fun k => ω k, hω, fun _ => rfl⟩
    · rintro ⟨a, ha, hω⟩
      change (fun k : Fin N => ω k) ∈ A
      have : (fun k : Fin N => ω k) = a := funext hω
      rwa [this]
  have hdisj : Set.PairwiseDisjoint (Af : Set (Fin N → Bool))
      (fun a => {ω : ℕ → Bool | ∀ k : Fin N, ω k = a k}) := by
    intro a _ b _ hab
    simp only [Function.onFun, Set.disjoint_left]
    intro ω ha hb
    apply hab
    ext k
    rw [← ha k, hb k]
  have hmeas : ∀ a ∈ Af, MeasurableSet {ω : ℕ → Bool | ∀ k : Fin N, ω k = a k} := by
    intro a _
    have : {ω : ℕ → Bool | ∀ k : Fin N, ω k = a k} =
        ⋂ k : Fin N, (fun ω : ℕ → Bool => ω k) ⁻¹' {a k} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun k =>
      (measurable_pi_apply (k : ℕ)) (measurableSet_singleton (a k))
  rw [hdecomp, measure_biUnion_finset hdisj hmeas]
  simp_rw [prodBernoulli_fin_singleton hp0 hp1 N]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.prod_nonneg (fun k _ => by
    cases a k <;> simp [bernoulliWeight, hp0, sub_nonneg.mpr hp1]))]
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun a _ => Finset.prod_nonneg (fun k _ => by
    cases a k <;> simp [bernoulliWeight, hp0, sub_nonneg.mpr hp1])))]
  unfold iidBernoulliProb
  simp only [Set.indicator_apply]
  rw [← Finset.sum_filter (p := (· ∈ A))]

end OMA_mo_261270_Proof

theorem OMA.solution : type_of% @OMA.S_mo_261270.main := by
  intro p hp0 hp1
  open OMA_mo_261270_Proof OMA.S_mo_261270 in
  have : IsProbabilityMeasure (bernoulliMeas p) :=
    isProbabilityMeasure_bernoulliMeas hp0 hp1
  have : IsProbabilityMeasure (prodBernoulli p) := by
    unfold prodBernoulli
    infer_instance
  let μ : Measure (Fin 3 → ℝ) := Measure.map embed (prodBernoulli p)
  refine ⟨3, vecField, flow, μ, Set.range embed, obs, le_rfl,
    contDiff_vecField, flow_zero, flow_add, flow_hasDerivAt, flow_sensitive, ?_, ?_, ?_,
    measurable_obs, ?_, ?_⟩
  · exact Measure.isProbabilityMeasure_map continuous_embed.measurable.aemeasurable
  · exact isCompact_range continuous_embed
  · have hclosed : IsClosed (Set.range embed) := (isCompact_range continuous_embed).isClosed
    rw [Measure.map_apply continuous_embed.measurable hclosed.measurableSet.compl]
    have hempty : embed ⁻¹' (Set.range embed)ᶜ = ∅ := by
      ext ω
      simp
    rw [hempty, measure_empty]
  · intro N
    unfold finiteDimTVDist
    have hzero : ∀ A : Set (Fin N → Bool),
        |(μ {x | (fun k : Fin N => obs (flow (k : ℝ) x)) ∈ A}).toReal -
          iidBernoulliProb p A| = 0 := by
      intro A
      have hmeasA : MeasurableSet {x : Fin 3 → ℝ | (fun k : Fin N => obs (flow (k : ℝ) x)) ∈ A} := by
        have hmap : Measurable (fun x : Fin 3 → ℝ => fun k : Fin N => obs (flow (k : ℝ) x)) := by
          refine measurable_pi_lambda _ fun k => measurable_obs.comp ?_
          have hcont : Continuous (fun x : Fin 3 → ℝ => flow (k : ℝ) x) := by
            rw [continuous_pi_iff]
            intro i
            fin_cases i
            · exact continuous_const.mul (continuous_apply 0)
            · exact continuous_const.mul (continuous_apply 1)
            · exact continuous_apply 2
          exact hcont.measurable
        exact hmap A.toFinite.measurableSet
      have hpre : embed ⁻¹' {x : Fin 3 → ℝ | (fun k : Fin N => obs (flow (k : ℝ) x)) ∈ A} =
          {ω : ℕ → Bool | (fun k : Fin N => ω k) ∈ A} := by
        ext ω
        simp only [Set.mem_preimage]
        change (fun k : Fin N => obs (flow (k : ℝ) (embed ω))) ∈ A ↔
          (fun k : Fin N => ω k) ∈ A
        have : (fun k : Fin N => obs (flow (k : ℝ) (embed ω))) = (fun k : Fin N => ω k) := by
          ext k
          exact obs_flow_embed k ω
        rw [this]
      rw [Measure.map_apply continuous_embed.measurable hmeasA, hpre,
        prodBernoulli_fin_event hp0 hp1 N A, sub_self, abs_zero]
    simp_rw [hzero]
    exact ciSup_const
  · intro N
    unfold walkTVDist
    have hzero : ∀ B : Set ℤ,
        |(μ {x | detWalk flow obs N x ∈ B}).toReal - walkProb p N B| = 0 := by
      intro B
      let A : Set (Fin N → Bool) :=
        {ω : Fin N → Bool | (∑ k : Fin N, if ω k then (1 : ℤ) else -1) ∈ B}
      have hset : {x : Fin 3 → ℝ | detWalk flow obs N x ∈ B} =
          {x : Fin 3 → ℝ | (fun k : Fin N => obs (flow (k : ℝ) x)) ∈ A} := by
        ext x
        rfl
      rw [hset]
      have hmeasA : MeasurableSet {x : Fin 3 → ℝ | (fun k : Fin N => obs (flow (k : ℝ) x)) ∈ A} := by
        have hmap : Measurable (fun x : Fin 3 → ℝ => fun k : Fin N => obs (flow (k : ℝ) x)) := by
          refine measurable_pi_lambda _ fun k => measurable_obs.comp ?_
          have hcont : Continuous (fun x : Fin 3 → ℝ => flow (k : ℝ) x) := by
            rw [continuous_pi_iff]
            intro i
            fin_cases i
            · exact continuous_const.mul (continuous_apply 0)
            · exact continuous_const.mul (continuous_apply 1)
            · exact continuous_apply 2
          exact hcont.measurable
        exact hmap A.toFinite.measurableSet
      have hpre : embed ⁻¹' {x : Fin 3 → ℝ | (fun k : Fin N => obs (flow (k : ℝ) x)) ∈ A} =
          {ω : ℕ → Bool | (fun k : Fin N => ω k) ∈ A} := by
        ext ω
        simp only [Set.mem_preimage]
        change (fun k : Fin N => obs (flow (k : ℝ) (embed ω))) ∈ A ↔
          (fun k : Fin N => ω k) ∈ A
        have : (fun k : Fin N => obs (flow (k : ℝ) (embed ω))) = (fun k : Fin N => ω k) := by
          ext k
          exact obs_flow_embed k ω
        rw [this]
      rw [Measure.map_apply continuous_embed.measurable hmeasA, hpre,
        prodBernoulli_fin_event hp0 hp1 N A]
      unfold walkProb
      simp [A]
    simp_rw [hzero]
    exact ciSup_const
