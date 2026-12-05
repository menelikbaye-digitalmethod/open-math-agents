import OMAStatements.S_mo_253305

open MeasureTheory

namespace OMA.P_mo_253305

open OMA.S_mo_253305

theorem knot_zero (a b : ℝ) (n : ℕ) (v : ℕ → ℝ) : knot a b n v 0 = a := by
  simp [knot]

theorem knot_last (a b : ℝ) (n : ℕ) (v : ℕ → ℝ) : knot a b n v (n + 1) = b := by
  simp [knot, show ¬ (n + 1 ≤ n) by omega]

theorem knot_mid (a b : ℝ) (n : ℕ) (v : ℕ → ℝ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    knot a b n v i = v i := by
  simp [knot, show i ≠ 0 by omega, h2]

theorem cum_zero (n : ℕ) (q : ℕ → ℝ) : cumProb n q 0 = 0 := by
  simp [cumProb]

theorem cum_last (n : ℕ) (q : ℕ → ℝ) : cumProb n q (n + 1) = 1 := by
  simp [cumProb, show ¬ (n + 1 ≤ n) by omega]

theorem cum_mid (n : ℕ) (q : ℕ → ℝ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    cumProb n q i = q i := by
  simp [cumProb, show i ≠ 0 by omega, h2]

theorem knot_mono (a b : ℝ) (hab : a < b) (n : ℕ) (v : ℕ → ℝ)
    (hmono : MonotoneOn v (Set.Icc 1 n)) (hv : ∀ i ∈ Finset.Icc 1 n, a < v i ∧ v i < b) :
    Monotone (knot a b n v) := by
  apply monotone_nat_of_le_succ
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [knot_zero]
    by_cases h : 1 ≤ n
    · have h1 := (hv 1 (Finset.mem_Icc.2 ⟨le_rfl, h⟩)).1
      have h2 : knot a b n v (0 + 1) = v 1 := knot_mid a b n v le_rfl h
      rw [h2]
      exact h1.le
    · have h2 : knot a b n v (0 + 1) = b := by simp [knot, h]
      rw [h2]
      exact hab.le
  · by_cases h1 : i + 1 ≤ n
    · rw [knot_mid a b n v hi (by omega), knot_mid a b n v (by omega) h1]
      exact hmono ⟨hi, by omega⟩ ⟨by omega, h1⟩ (Nat.le_succ i)
    · by_cases h2 : i ≤ n
      · rw [knot_mid a b n v hi h2, show i + 1 = n + 1 by omega, knot_last]
        exact (hv i (Finset.mem_Icc.2 ⟨hi, h2⟩)).2.le
      · have e1 : knot a b n v i = b := by simp [knot, show i ≠ 0 by omega, h2]
        have e2 : knot a b n v (i + 1) = b := by simp [knot, h1]
        rw [e1, e2]

variable {a b : ℝ} {n : ℕ} {v q : ℕ → ℝ}

theorem knot_ge (hk : Monotone (knot a b n v)) (i : ℕ) : a ≤ knot a b n v i := by
  have := hk (Nat.zero_le i)
  rwa [knot_zero] at this

theorem knot_le (hk : Monotone (knot a b n v)) {i : ℕ} (hi : i ≤ n + 1) :
    knot a b n v i ≤ b := by
  have := hk hi
  rwa [knot_last] at this

/-- The `i`-th piece `(v_i, v_{i+1}]`. -/
abbrev piece (a b : ℝ) (n : ℕ) (v : ℕ → ℝ) (i : ℕ) : Set ℝ :=
  Set.Ioc (knot a b n v i) (knot a b n v (i + 1))

/-- The constant value of the piecewise uniform density on the `i`-th piece. -/
noncomputable abbrev dens (a b : ℝ) (n : ℕ) (v q : ℕ → ℝ) (i : ℕ) : ℝ :=
  (cumProb n q (i + 1) - cumProb n q i) / (knot a b n v (i + 1) - knot a b n v i)

/-! ### Decomposition of integrals along the pieces -/

theorem iic_split {h : ℝ → ℝ} (hi : Integrable h) {s t : ℝ} (hst : s ≤ t) :
    ∫ x in Set.Iic t, h x = (∫ x in Set.Iic s, h x) + ∫ x in Set.Ioc s t, h x := by
  rw [← Set.Iic_union_Ioc_eq_Iic hst]
  exact setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hi.integrableOn
    hi.integrableOn

theorem iic_zero {h : ℝ → ℝ} (hz : ∀ x, x ∉ Set.Icc a b → h x = 0) :
    ∫ x in Set.Iic a, h x = 0 := by
  have e : ∫ x in Set.Iic a, h x = ∫ x in Set.Iio a, h x :=
    (setIntegral_congr_set Iio_ae_eq_Iic).symm
  rw [e]
  exact setIntegral_eq_zero_of_forall_eq_zero
    (fun x hx => hz x (fun hxx => absurd hxx.1 (not_le.2 hx)))

theorem iic_sum (hk : Monotone (knot a b n v)) {h : ℝ → ℝ} (hi : Integrable h)
    (hz : ∀ x, x ∉ Set.Icc a b → h x = 0) :
    ∀ j ≤ n + 1, ∫ x in Set.Iic (knot a b n v j), h x =
      ∑ i ∈ Finset.range j, ∫ x in piece a b n v i, h x := by
  intro j
  induction j with
  | zero => intro _; simp [knot_zero, iic_zero hz]
  | succ j ih =>
    intro hj
    rw [Finset.sum_range_succ, ← ih (by omega), iic_split hi (hk (Nat.le_succ j))]

theorem integral_eq_sum (hk : Monotone (knot a b n v)) {h : ℝ → ℝ} (hi : Integrable h)
    (hz : ∀ x, x ∉ Set.Icc a b → h x = 0) :
    ∫ x, h x = ∑ i ∈ Finset.range (n + 1), ∫ x in piece a b n v i, h x := by
  have h1 := iic_sum hk hi hz (n + 1) le_rfl
  rw [knot_last] at h1
  rw [← h1]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => hz x (fun hxx => hx hxx.2))).symm

/-! ### Facts about feasible densities -/

theorem feas_meas {f : ℝ → ℝ} (hf : IsFeasible a b n v q f) : Measurable f := by
  obtain ⟨h, _, _, _, _⟩ := hf
  exact h

theorem feas_nonneg {f : ℝ → ℝ} (hf : IsFeasible a b n v q f) (x : ℝ) : 0 ≤ f x := by
  obtain ⟨_, h, _, _, _⟩ := hf
  exact h x

theorem feas_supp {f : ℝ → ℝ} (hf : IsFeasible a b n v q f) {x : ℝ} (hx : x ∉ Set.Icc a b) :
    f x = 0 := by
  obtain ⟨_, _, h, _, _⟩ := hf
  exact h x hx

theorem feas_total {f : ℝ → ℝ} (hf : IsFeasible a b n v q f) : ∫ x, f x = 1 := by
  obtain ⟨_, _, _, h, _⟩ := hf
  exact h

theorem feas_cdf_hyp {f : ℝ → ℝ} (hf : IsFeasible a b n v q f) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 n) : ∫ x in Set.Iic (v i), f x = q i := by
  obtain ⟨_, _, _, _, h⟩ := hf
  exact h i hi

theorem feas_integrable {f : ℝ → ℝ} (hf : IsFeasible a b n v q f) : Integrable f := by
  by_contra hne
  have h1 := feas_total hf
  rw [integral_undef hne] at h1
  exact zero_ne_one h1

theorem feas_cdf {f : ℝ → ℝ} (hf : IsFeasible a b n v q f) :
    ∀ j ≤ n + 1, ∫ x in Set.Iic (knot a b n v j), f x = cumProb n q j := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [knot_zero, cum_zero]
    exact iic_zero (fun x hx => feas_supp hf hx)
  · by_cases hjn : j ≤ n
    · rw [knot_mid a b n v hj0 hjn, cum_mid n q hj0 hjn]
      exact feas_cdf_hyp hf (Finset.mem_Icc.2 ⟨hj0, hjn⟩)
    · have e : j = n + 1 := by omega
      rw [e, knot_last, cum_last]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Iic b)
        (fun x hx => feas_supp hf (fun hxx => hx hxx.2))]
      exact feas_total hf

theorem feas_mass (hk : Monotone (knot a b n v)) {f : ℝ → ℝ} (hf : IsFeasible a b n v q f) :
    ∀ i ≤ n, ∫ x in piece a b n v i, f x = cumProb n q (i + 1) - cumProb n q i := by
  intro i hi
  have h1 := feas_cdf hf (i + 1) (by omega)
  have h0 := feas_cdf hf i (by omega)
  have h2 := iic_split (feas_integrable hf) (hk (Nat.le_succ i))
  linarith

theorem mass_nonneg (hk : Monotone (knot a b n v)) (hdata : ∃ f, IsFeasible a b n v q f) :
    ∀ i ≤ n, 0 ≤ cumProb n q (i + 1) - cumProb n q i := by
  obtain ⟨f, hf⟩ := hdata
  intro i hi
  rw [← feas_mass hk hf i hi]
  exact setIntegral_nonneg measurableSet_Ioc (fun x _ => feas_nonneg hf x)

theorem mass_zero (hk : Monotone (knot a b n v)) (hdata : ∃ f, IsFeasible a b n v q f) :
    ∀ i ≤ n, knot a b n v (i + 1) = knot a b n v i →
      cumProb n q (i + 1) - cumProb n q i = 0 := by
  obtain ⟨f, hf⟩ := hdata
  intro i hi he
  rw [← feas_mass hk hf i hi]
  have hp : piece a b n v i = ∅ := by
    show Set.Ioc (knot a b n v i) (knot a b n v (i + 1)) = ∅
    rw [he]
    exact Set.Ioc_self _
  rw [hp]
  simp

/-- Consistency of the data as used for the piecewise uniform density: every piece has a
nonnegative mass, and an empty piece has mass zero. -/
def Consistent (a b : ℝ) (n : ℕ) (v q : ℕ → ℝ) : Prop :=
  (∀ i ≤ n, 0 ≤ cumProb n q (i + 1) - cumProb n q i) ∧
    ∀ i ≤ n, knot a b n v (i + 1) = knot a b n v i →
      cumProb n q (i + 1) - cumProb n q i = 0

theorem consistent_of_data (hk : Monotone (knot a b n v))
    (hdata : ∃ f, IsFeasible a b n v q f) : Consistent a b n v q :=
  ⟨mass_nonneg hk hdata, mass_zero hk hdata⟩

/-! ### The piecewise uniform density -/

theorem g_eq (a b : ℝ) (n : ℕ) (v q : ℕ → ℝ) (x : ℝ) :
    maxEntDensity a b n v q x =
      ∑ i ∈ Finset.range (n + 1), (piece a b n v i).indicator (fun _ => dens a b n v q i) x :=
  rfl

theorem piece_disjoint (hk : Monotone (knot a b n v)) {i k : ℕ} (hik : i ≠ k) {x : ℝ}
    (hx : x ∈ piece a b n v i) : x ∉ piece a b n v k := by
  intro hx'
  simp only [piece, Set.mem_Ioc] at hx hx'
  rcases lt_or_gt_of_ne hik with h | h
  · have := hk (show i + 1 ≤ k by omega)
    linarith [hx.2, hx'.1]
  · have := hk (show k + 1 ≤ i by omega)
    linarith [hx'.2, hx.1]

theorem piece_sub (hk : Monotone (knot a b n v)) {i : ℕ} (hi : i ≤ n) :
    piece a b n v i ⊆ Set.Icc a b := by
  intro x hx
  simp only [piece, Set.mem_Ioc] at hx
  exact ⟨le_trans (knot_ge hk i) hx.1.le, le_trans hx.2 (knot_le hk (by omega))⟩

theorem sum_piece_mem (hk : Monotone (knot a b n v)) (φ : ℕ → ℝ) {k : ℕ} (hkn : k ≤ n)
    {x : ℝ} (hx : x ∈ piece a b n v k) :
    ∑ i ∈ Finset.range (n + 1), (piece a b n v i).indicator (fun _ => φ i) x = φ k := by
  rw [Finset.sum_eq_single k]
  · exact Set.indicator_of_mem hx _
  · intro i _ hik
    exact Set.indicator_of_notMem (piece_disjoint hk hik.symm hx) _
  · intro hk'
    exact absurd (Finset.mem_range.2 (by omega)) hk'

theorem sum_piece_not_mem (φ : ℕ → ℝ) {x : ℝ}
    (hx : ∀ i ∈ Finset.range (n + 1), x ∉ piece a b n v i) :
    ∑ i ∈ Finset.range (n + 1), (piece a b n v i).indicator (fun _ => φ i) x = 0 :=
  Finset.sum_eq_zero (fun i hi => Set.indicator_of_notMem (hx i hi) _)

theorem g_mem (hk : Monotone (knot a b n v)) {k : ℕ} (hkn : k ≤ n) {x : ℝ}
    (hx : x ∈ piece a b n v k) : maxEntDensity a b n v q x = dens a b n v q k := by
  rw [g_eq]
  exact sum_piece_mem hk (dens a b n v q) hkn hx

theorem g_not_mem {x : ℝ} (hx : ∀ i ∈ Finset.range (n + 1), x ∉ piece a b n v i) :
    maxEntDensity a b n v q x = 0 := by
  rw [g_eq]
  exact sum_piece_not_mem _ hx

theorem g_support (hk : Monotone (knot a b n v)) {x : ℝ} (hx : x ∉ Set.Icc a b) :
    maxEntDensity a b n v q x = 0 :=
  g_not_mem (fun i hi hxi =>
    hx (piece_sub hk (by have := Finset.mem_range.1 hi; omega) hxi))

theorem comp_g (hk : Monotone (knot a b n v)) (F : ℝ → ℝ) (hF : F 0 = 0) (x : ℝ) :
    F (maxEntDensity a b n v q x) =
      ∑ i ∈ Finset.range (n + 1), (piece a b n v i).indicator (fun _ => F (dens a b n v q i)) x := by
  by_cases hx : ∃ k, k ≤ n ∧ x ∈ piece a b n v k
  · obtain ⟨k, hkn, hxk⟩ := hx
    rw [g_mem hk hkn hxk, sum_piece_mem hk (fun i => F (dens a b n v q i)) hkn hxk]
  · simp only [not_exists, not_and] at hx
    rw [g_not_mem (fun i hi => hx i (by have := Finset.mem_range.1 hi; omega)), hF,
      sum_piece_not_mem _ (fun i hi => hx i (by have := Finset.mem_range.1 hi; omega))]

theorem integrable_comp_g (hk : Monotone (knot a b n v)) (F : ℝ → ℝ) (hF : F 0 = 0) :
    Integrable (fun x => F (maxEntDensity a b n v q x)) := by
  have e : (fun x => F (maxEntDensity a b n v q x)) = fun x =>
      ∑ i ∈ Finset.range (n + 1),
        (piece a b n v i).indicator (fun _ => F (dens a b n v q i)) x :=
    funext (comp_g hk F hF)
  rw [e]
  refine integrable_finsetSum _ (fun i _ => ?_)
  exact (integrable_indicator_iff measurableSet_Ioc).2
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (by simp))

theorem vol_piece (hk : Monotone (knot a b n v)) (i : ℕ) :
    volume.real (piece a b n v i) = knot a b n v (i + 1) - knot a b n v i :=
  Real.volume_real_Ioc_of_le (hk (Nat.le_succ i))

theorem integral_piece_comp_g (hk : Monotone (knot a b n v)) (F : ℝ → ℝ) {k : ℕ} (hkn : k ≤ n) :
    ∫ x in piece a b n v k, F (maxEntDensity a b n v q x) =
      (knot a b n v (k + 1) - knot a b n v k) * F (dens a b n v q k) := by
  have e : ∫ x in piece a b n v k, F (maxEntDensity a b n v q x) =
      ∫ _x in piece a b n v k, F (dens a b n v q k) :=
    setIntegral_congr_fun measurableSet_Ioc (fun x hx => by
      show F (maxEntDensity a b n v q x) = F (dens a b n v q k)
      rw [g_mem hk hkn hx])
  rw [e, setIntegral_const, vol_piece hk, smul_eq_mul]

theorem integral_piece_g (hk : Monotone (knot a b n v)) (hc : Consistent a b n v q)
    {k : ℕ} (hkn : k ≤ n) :
    ∫ x in piece a b n v k, maxEntDensity a b n v q x = cumProb n q (k + 1) - cumProb n q k := by
  have h1 : ∫ x in piece a b n v k, maxEntDensity a b n v q x =
      (knot a b n v (k + 1) - knot a b n v k) * dens a b n v q k :=
    integral_piece_comp_g hk (fun t => t) hkn
  rw [h1]
  by_cases hL : knot a b n v (k + 1) - knot a b n v k = 0
  · rw [hL, zero_mul]
    exact (hc.2 k hkn (by linarith)).symm
  · show _ * ((cumProb n q (k + 1) - cumProb n q k) /
      (knot a b n v (k + 1) - knot a b n v k)) = _
    field_simp

theorem sum_masses (hk : Monotone (knot a b n v)) (hc : Consistent a b n v q)
    (j : ℕ) (hj : j ≤ n + 1) :
    ∑ i ∈ Finset.range j, ∫ x in piece a b n v i, maxEntDensity a b n v q x =
      cumProb n q j := by
  have hsum : ∑ i ∈ Finset.range j, ∫ x in piece a b n v i, maxEntDensity a b n v q x =
      ∑ i ∈ Finset.range j, (cumProb n q (i + 1) - cumProb n q i) :=
    Finset.sum_congr rfl (fun i hi' =>
      integral_piece_g hk hc (by have := Finset.mem_range.1 hi'; omega))
  rw [hsum, Finset.sum_range_sub (cumProb n q) j, cum_zero, sub_zero]

theorem g_feasible (hk : Monotone (knot a b n v)) (hc : Consistent a b n v q) :
    IsFeasible a b n v q (maxEntDensity a b n v q) := by
  have hgi : Integrable (maxEntDensity a b n v q) :=
    integrable_comp_g (q := q) hk (fun t => t) rfl
  unfold IsFeasible
  refine ⟨?_, ?_, fun x hx => g_support hk hx, ?_, ?_⟩
  · unfold maxEntDensity
    exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator measurableSet_Ioc)
  · intro x
    unfold maxEntDensity
    refine Finset.sum_nonneg (fun i hi => ?_)
    refine Set.indicator_nonneg (fun y _ => ?_) x
    have hin : i ≤ n := by have := Finset.mem_range.1 hi; omega
    exact div_nonneg (hc.1 i hin) (sub_nonneg.2 (hk (Nat.le_succ i)))
  · rw [integral_eq_sum hk hgi (fun x hx => g_support hk hx),
      sum_masses hk hc (n + 1) le_rfl, cum_last]
  · intro j hj
    have hj' := Finset.mem_Icc.1 hj
    show ∫ t in Set.Iic (v j), maxEntDensity a b n v q t = q j
    rw [← knot_mid a b n v hj'.1 hj'.2,
      iic_sum hk hgi (fun x hx => g_support hk hx) j (by omega),
      sum_masses hk hc j (by omega), cum_mid n q hj'.1 hj'.2]

theorem entropy_g (hk : Monotone (knot a b n v)) :
    ∫ x, Real.negMulLog (maxEntDensity a b n v q x) =
      ∑ i ∈ Finset.range (n + 1),
        (knot a b n v (i + 1) - knot a b n v i) * Real.negMulLog (dens a b n v q i) := by
  have hi := integrable_comp_g (q := q) hk Real.negMulLog Real.negMulLog_zero
  rw [integral_eq_sum hk hi
    (fun x hx => by rw [g_support hk hx]; exact Real.negMulLog_zero)]
  exact Finset.sum_congr rfl (fun i hi' =>
    integral_piece_comp_g hk Real.negMulLog (by have := Finset.mem_range.1 hi'; omega))

/-! ### Jensen on one piece -/

theorem jensen_piece {s t : ℝ} (hst : s < t) {f : ℝ → ℝ} (hf0 : ∀ x ∈ Set.Ioc s t, 0 ≤ f x)
    (hfi : IntegrableOn f (Set.Ioc s t))
    (hgi : IntegrableOn (fun x => Real.negMulLog (f x)) (Set.Ioc s t)) :
    (∫ x in Set.Ioc s t, Real.negMulLog (f x)) ≤
        (t - s) * Real.negMulLog ((∫ x in Set.Ioc s t, f x) / (t - s)) ∧
      ((∫ x in Set.Ioc s t, Real.negMulLog (f x)) =
          (t - s) * Real.negMulLog ((∫ x in Set.Ioc s t, f x) / (t - s)) →
        ∀ᵐ x ∂(volume.restrict (Set.Ioc s t)), f x = (∫ x in Set.Ioc s t, f x) / (t - s)) := by
  have hL : 0 < t - s := sub_pos.2 hst
  have : NeZero (volume.restrict (Set.Ioc s t)) :=
    ⟨by
      rw [Ne, ← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ, Real.volume_Ioc]
      simpa using hst⟩
  have hfs : ∀ᵐ x ∂(volume.restrict (Set.Ioc s t)), f x ∈ Set.Ici (0 : ℝ) :=
    (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hf0)
  have hgi' : Integrable (Real.negMulLog ∘ f) (volume.restrict (Set.Ioc s t)) := hgi
  have J := ConcaveOn.le_map_average Real.concaveOn_negMulLog
    Real.continuous_negMulLog.continuousOn isClosed_Ici hfs hfi hgi'
  have S := StrictConcaveOn.ae_eq_const_or_lt_map_average Real.strictConcaveOn_negMulLog
    Real.continuous_negMulLog.continuousOn isClosed_Ici hfs hfi hgi'
  have eavg1 : (⨍ x in Set.Ioc s t, f x) = (t - s)⁻¹ * ∫ x in Set.Ioc s t, f x := by
    rw [setAverage_eq, Real.volume_real_Ioc_of_le hst.le, smul_eq_mul]
  have eavg2 : (⨍ x in Set.Ioc s t, Real.negMulLog (f x)) =
      (t - s)⁻¹ * ∫ x in Set.Ioc s t, Real.negMulLog (f x) := by
    rw [setAverage_eq, Real.volume_real_Ioc_of_le hst.le, smul_eq_mul]
  have hdiv : (∫ x in Set.Ioc s t, f x) / (t - s) = (t - s)⁻¹ * ∫ x in Set.Ioc s t, f x := by
    rw [div_eq_inv_mul]
  rw [eavg1, eavg2] at J S
  refine ⟨?_, ?_⟩
  · rw [hdiv]
    calc (∫ x in Set.Ioc s t, Real.negMulLog (f x))
        = (t - s) * ((t - s)⁻¹ * ∫ x in Set.Ioc s t, Real.negMulLog (f x)) := by
          field_simp
      _ ≤ (t - s) * Real.negMulLog ((t - s)⁻¹ * ∫ x in Set.Ioc s t, f x) :=
          mul_le_mul_of_nonneg_left J hL.le
  · intro heq
    rcases S with hS | hS
    · filter_upwards [hS] with x hx
      exact hx.trans hdiv.symm
    · exfalso
      rw [hdiv] at heq
      have e : (t - s)⁻¹ * (∫ x in Set.Ioc s t, Real.negMulLog (f x)) =
          Real.negMulLog ((t - s)⁻¹ * ∫ x in Set.Ioc s t, f x) := by
        rw [heq, inv_mul_cancel_left₀ hL.ne']
      exact hS.ne e

theorem piece_le (hk : Monotone (knot a b n v)) {f : ℝ → ℝ} (hf : IsFeasible a b n v q f)
    (hfi : Integrable (fun x => Real.negMulLog (f x))) {i : ℕ} (hi : i ≤ n) :
    ∫ x in piece a b n v i, Real.negMulLog (f x) ≤
      (knot a b n v (i + 1) - knot a b n v i) * Real.negMulLog (dens a b n v q i) := by
  rcases (hk (Nat.le_succ i)).eq_or_lt with h | h
  · have hp : piece a b n v i = ∅ := by
      show Set.Ioc (knot a b n v i) (knot a b n v (i + 1)) = ∅
      rw [← h]
      exact Set.Ioc_self _
    rw [hp, ← h, sub_self, zero_mul]
    simp
  · have J := (jensen_piece h (fun x _ => feas_nonneg hf x) (feas_integrable hf).integrableOn
      hfi.integrableOn).1
    rw [feas_mass hk hf i hi] at J
    exact J

/-! ### Optimality and uniqueness -/

theorem opt (hk : Monotone (knot a b n v)) {f : ℝ → ℝ}
    (hf : IsFeasible a b n v q f) : entropy f ≤ entropy (maxEntDensity a b n v q) := by
  have hgi := integrable_comp_g (q := q) hk Real.negMulLog Real.negMulLog_zero
  by_cases hi : Integrable (fun x => Real.negMulLog (f x))
  · unfold entropy
    rw [if_pos hi, if_pos hgi]
    refine EReal.coe_le_coe_iff.2 ?_
    rw [entropy_g hk, integral_eq_sum hk hi
      (fun x hx => by rw [feas_supp hf hx]; exact Real.negMulLog_zero)]
    exact Finset.sum_le_sum (fun i hi' =>
      piece_le hk hf hi (by have := Finset.mem_range.1 hi'; omega))
  · unfold entropy
    rw [if_neg hi]
    exact bot_le

theorem glue (hk : Monotone (knot a b n v)) {f g : ℝ → ℝ}
    (hpiece : ∀ i ≤ n, ∀ᵐ x ∂(volume.restrict (piece a b n v i)), f x = g x) :
    ∀ j ≤ n + 1, ∀ᵐ x ∂(volume.restrict (Set.Ioc a (knot a b n v j))), f x = g x := by
  intro j
  induction j with
  | zero => intro _; simp [knot_zero]
  | succ j ih =>
    intro hj
    have hu : Set.Ioc a (knot a b n v (j + 1)) =
        Set.Ioc a (knot a b n v j) ∪ piece a b n v j :=
      (Set.Ioc_union_Ioc_eq_Ioc (knot_ge hk j) (hk (Nat.le_succ j))).symm
    rw [hu, ae_restrict_union_iff]
    exact ⟨ih (by omega), hpiece j (by omega)⟩

theorem uniq (hk : Monotone (knot a b n v)) {f : ℝ → ℝ}
    (hf : IsFeasible a b n v q f) (heq : entropy f = entropy (maxEntDensity a b n v q)) :
    f =ᵐ[volume] maxEntDensity a b n v q := by
  have hgi := integrable_comp_g (q := q) hk Real.negMulLog Real.negMulLog_zero
  by_cases hi : Integrable (fun x => Real.negMulLog (f x))
  swap
  · exfalso
    unfold entropy at heq
    rw [if_neg hi, if_pos hgi] at heq
    exact EReal.bot_ne_coe _ heq
  unfold entropy at heq
  rw [if_pos hi, if_pos hgi, EReal.coe_eq_coe_iff] at heq
  have hsum : ∑ i ∈ Finset.range (n + 1), ((knot a b n v (i + 1) - knot a b n v i) *
      Real.negMulLog (dens a b n v q i) - ∫ x in piece a b n v i, Real.negMulLog (f x)) = 0 := by
    rw [Finset.sum_sub_distrib, ← entropy_g hk, ← integral_eq_sum hk hi
      (fun x hx => by rw [feas_supp hf hx]; exact Real.negMulLog_zero), heq, sub_self]
  have hnn : ∀ i ∈ Finset.range (n + 1), 0 ≤ (knot a b n v (i + 1) - knot a b n v i) *
      Real.negMulLog (dens a b n v q i) - ∫ x in piece a b n v i, Real.negMulLog (f x) := by
    intro i hi'
    exact sub_nonneg.2 (piece_le hk hf hi (by have := Finset.mem_range.1 hi'; omega))
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum
  have hpiece : ∀ i ≤ n, ∀ᵐ x ∂(volume.restrict (piece a b n v i)),
      f x = maxEntDensity a b n v q x := by
    intro i hin
    rcases (hk (Nat.le_succ i)).eq_or_lt with h | h
    · have hp : piece a b n v i = ∅ := by
        show Set.Ioc (knot a b n v i) (knot a b n v (i + 1)) = ∅
        rw [← h]
        exact Set.Ioc_self _
      rw [hp]
      simp
    · have hz := hzero i (Finset.mem_range.2 (by omega))
      have hz' : ∫ x in piece a b n v i, Real.negMulLog (f x) =
          (knot a b n v (i + 1) - knot a b n v i) * Real.negMulLog (dens a b n v q i) :=
        (sub_eq_zero.1 hz).symm
      have J := (jensen_piece h (fun x _ => feas_nonneg hf x) (feas_integrable hf).integrableOn
        hi.integrableOn).2
      rw [feas_mass hk hf i hin] at J
      filter_upwards [J hz', ae_restrict_mem (measurableSet_Ioc (a := knot a b n v i)
        (b := knot a b n v (i + 1)))] with x hx hxm
      rw [hx, g_mem hk hin hxm]
  have h1 := glue hk hpiece (n + 1) le_rfl
  rw [knot_last] at h1
  refine ae_of_ae_restrict_of_ae_restrict_compl (Set.Ioc a b) h1 ?_
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a := by
    rw [ae_iff]
    simp
  refine (ae_restrict_iff' measurableSet_Ioc.compl).2 (hne.mono fun x hx hxc => ?_)
  have hxn : x ∉ Set.Icc a b := fun hxI => hxc ⟨lt_of_le_of_ne hxI.1 (Ne.symm hx), hxI.2⟩
  rw [feas_supp hf hxn, g_support hk hxn]

/-! ### Controls: a concrete instance (`n = 2`, `[a, b] = [0, 1]`, `v = (3/10, 6/10)`,
`q = (1/5, 7/10)`) -/

/-- The breakpoints of the control instance. -/
noncomputable def cv (i : ℕ) : ℝ := if i = 1 then 3 / 10 else 6 / 10

/-- The CDF values of the control instance. -/
noncomputable def cq (i : ℕ) : ℝ := if i = 1 then 1 / 5 else 7 / 10

theorem control_hyp_mono : MonotoneOn cv (Set.Icc 1 2) := by
  intro i hi j hj hij
  have hi' := Set.mem_Icc.1 hi
  have hj' := Set.mem_Icc.1 hj
  rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;>
    rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> norm_num [cv] <;> omega

theorem control_hyp_mem : ∀ i ∈ Finset.Icc 1 2, (0 : ℝ) < cv i ∧ cv i < 1 := by
  intro i hi
  have hi' := Finset.mem_Icc.1 hi
  rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> norm_num [cv]

theorem control_consistent :
    Consistent 0 1 2 cv cq := by
  constructor
  · intro i hi
    interval_cases i <;> norm_num [cumProb, cq]
  · intro i hi
    interval_cases i <;> norm_num [knot, cumProb, cv, cq]

/-- The hypothesis of `main` holds for the control instance, so `main` is not vacuous. -/
theorem control_data : ∃ f, IsFeasible 0 1 2 cv cq f :=
  ⟨_, g_feasible (knot_mono 0 1 zero_lt_one 2 cv control_hyp_mono control_hyp_mem)
    control_consistent⟩

/-- The piecewise uniform density of the control instance takes the hand-computed values
`(1/5)/(3/10) = 2/3`, `(1/2)/(3/10) = 5/3`, `(3/10)/(2/5) = 3/4` on the three pieces and `0`
outside `(0, 1]`. -/
theorem control_values :
    maxEntDensity 0 1 2 cv cq (1 / 10) = 2 / 3 ∧ maxEntDensity 0 1 2 cv cq (1 / 2) = 5 / 3 ∧
      maxEntDensity 0 1 2 cv cq (4 / 5) = 3 / 4 ∧ maxEntDensity 0 1 2 cv cq (3 / 2) = 0 ∧
      maxEntDensity 0 1 2 cv cq (-1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [maxEntDensity, Finset.sum_range_succ, Set.indicator, knot, cumProb, cv, cq] <;> norm_num

end OMA.P_mo_253305

theorem OMA.solution : type_of% @OMA.S_mo_253305.main := by
  intro a b hab n v q hmono hv hdata
  have hk := OMA.P_mo_253305.knot_mono a b hab n v hmono hv
  exact ⟨OMA.P_mo_253305.g_feasible hk (OMA.P_mo_253305.consistent_of_data hk hdata),
    fun f hf => OMA.P_mo_253305.opt hk hf,
    fun f hf he => OMA.P_mo_253305.uniq hk hf he⟩
