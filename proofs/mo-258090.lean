import OMAStatements.S_mo_258090
import Mathlib

namespace OMA.P_mo_258090

open OMA.S_mo_258090 (partialDeriv laplacian)

open MeasureTheory Set Filter TopologicalSpace
open Real Function MeasurableEquiv Metric Measure
open scoped Topology BigOperators ENNReal

private abbrev F2 : Type := Fin 2 → ℝ

noncomputable def r2 (x : F2) : ℝ := x 0 ^ 2 + x 1 ^ 2

def Ω : Set (F2) := {x | r2 x < (1 / 2 : ℝ) ^ 2}

noncomputable def L (x : F2) : ℝ := -(1 / 2 : ℝ) * log (r2 x)

noncomputable def u (x : F2) : ℝ :=
  if r2 x = 0 then 0 else x 0 / (r2 x * L x)

noncomputable def v₁ (x : F2) : ℝ :=
  if r2 x = 0 then 0 else x 1 / (r2 x * L x)

noncomputable def f₀ (x : F2) : ℝ :=
  if r2 x = 0 then 0 else 1 / (r2 x * L x ^ 2)

noncomputable def f (i : Fin 2) (x : F2) : ℝ :=
  if i = 0 then f₀ x else 0

lemma q1 (x : F2) : 0 ≤ r2 x := by
  unfold r2
  positivity

lemma q2 (x : F2) : r2 (-x) = r2 x := by
  simp [r2]

lemma q3 (x : F2) : L (-x) = L x := by
  simp [L, q2]

lemma q4 (x : F2) : u (-x) = -u x := by
  simp only [u, q2, q3, Pi.neg_apply]
  split_ifs <;> ring

lemma q5 (x : F2) : f₀ (-x) = f₀ x := by
  simp only [f₀, q2, q3]

lemma q6 (x : F2) : r2 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : x 0 ^ 2 + x 1 ^ 2 = 0 := h
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    ext i
    fin_cases i <;> assumption
  · intro h
    subst h
    simp [r2]

lemma q7 : IsOpen Ω := by
  have hcont : Continuous r2 := (continuous_apply 0).pow 2 |>.add ((continuous_apply 1).pow 2)
  exact isOpen_lt hcont continuous_const

lemma q8 : Measurable r2 :=
  ((continuous_apply 0).pow 2 |>.add ((continuous_apply 1).pow 2)).measurable

lemma q9 : Measurable L :=
  (measurable_log.comp q8).const_mul _

lemma q10 : Measurable u := by
  unfold u
  refine Measurable.ite (measurableSet_eq_fun q8 measurable_const) measurable_const ?_
  exact (continuous_apply 0).measurable.div (q8.mul q9)

lemma q11 : Measurable f₀ := by
  unfold f₀
  refine Measurable.ite (measurableSet_eq_fun q8 measurable_const) measurable_const ?_
  exact measurable_const.div (q8.mul (q9.pow_const 2))

lemma q12 {x : F2} (hx0 : 0 < r2 x) (hx1 : r2 x < 1 / 4) :
    log 2 < L x := by
  unfold L
  have hlog : log (r2 x) < log (1 / 4) := log_lt_log hx0 hx1
  have h4 : log (1 / 4 : ℝ) = -2 * log 2 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, log_zpow]
    push_cast; ring
  linarith

lemma q13 {x : F2} {k : ℕ} (hx0 : 0 < r2 x)
    (hx1 : r2 x < (4⁻¹ : ℝ) ^ k) : (k : ℝ) * log 2 < L x := by
  unfold L
  have hlog : log (r2 x) < log ((4⁻¹ : ℝ) ^ k) := log_lt_log hx0 hx1
  have hpow : log ((4⁻¹ : ℝ) ^ k) = -2 * (k : ℝ) * log 2 := by
    rw [log_pow, show (4⁻¹ : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, log_zpow]
    push_cast; ring
  linarith

lemma q14 {x : F2} {c : ℝ} (hc : 0 < c) (hx : c ≤ r2 x) :
    L x ≤ -(1 / 2 : ℝ) * log c := by
  unfold L
  have := log_le_log hc hx
  linarith

private lemma q15 {y : ℝ} (hy0 : 0 < y) (hy1 : y < (4⁻¹ : ℝ) ^ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ (4⁻¹ : ℝ) ^ (k + 1) ≤ y ∧ y < (4⁻¹ : ℝ) ^ k := by
  have htend : Tendsto (fun m : ℕ => (4⁻¹ : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∃ m : ℕ, (4⁻¹ : ℝ) ^ m ≤ y := by
    have hlt := htend.eventually (gt_mem_nhds hy0)
    obtain ⟨M, hM⟩ := eventually_atTop.mp hlt
    exact ⟨M, (hM M le_rfl).le⟩
  classical
  let m := Nat.find hex
  have hm : (4⁻¹ : ℝ) ^ m ≤ y := Nat.find_spec hex
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    interval_cases m
    · simp only [pow_zero] at hm; linarith
    · simp only [pow_one] at hy1 hm; linarith
  refine ⟨m - 1, by omega, ?_, ?_⟩
  · rwa [show m - 1 + 1 = m by omega]
  · have hlt_m : m - 1 < m := by omega
    exact lt_of_not_ge (Nat.find_min hex hlt_m)

private def q16 (k : ℕ) : Set (F2) :=
  {x | (4⁻¹ : ℝ) ^ (k + 1) ≤ r2 x ∧ r2 x < (4⁻¹ : ℝ) ^ k}

private lemma q17 (k : ℕ) : MeasurableSet (q16 k) :=
  (measurableSet_le measurable_const q8).inter
    (measurableSet_lt q8 measurable_const)

private lemma q18 (k : ℕ) :
    q16 k ⊆ pi univ (fun _ : Fin 2 => Icc (-((2⁻¹ : ℝ) ^ k)) ((2⁻¹ : ℝ) ^ k)) := by
  intro x hx i _
  have hsq : x i ^ 2 ≤ r2 x := by
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have hlt : x i ^ 2 < ((2⁻¹ : ℝ) ^ k) ^ 2 := by
    calc x i ^ 2 ≤ r2 x := hsq
      _ < (4⁻¹ : ℝ) ^ k := hx.2
      _ = ((2⁻¹ : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have habs : |x i| ≤ (2⁻¹ : ℝ) ^ k := by
    rw [← sq_abs (x i)] at hlt
    nlinarith [abs_nonneg (x i), pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) k]
  exact abs_le.mp habs

private lemma q19 (k : ℕ) :
    volume (q16 k) ≤ ENNReal.ofReal (4 * (4⁻¹ : ℝ) ^ k) := by
  calc volume (q16 k)
      ≤ volume (pi univ (fun _ : Fin 2 => Icc (-((2⁻¹ : ℝ) ^ k)) ((2⁻¹ : ℝ) ^ k))) :=
        measure_mono (q18 k)
    _ = ∏ _ : Fin 2, volume (Icc (-((2⁻¹ : ℝ) ^ k)) ((2⁻¹ : ℝ) ^ k)) := by
        change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) _ = _
        rw [Measure.pi_pi]
    _ = (ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ k)) ^ 2 := by
        simp only [volume_Icc, Fin.prod_univ_two, ← sq]
        congr 1; ring_nf
    _ = ENNReal.ofReal ((2 * (2⁻¹ : ℝ) ^ k) ^ 2) := by
        rw [← ENNReal.ofReal_pow (by positivity)]
    _ = ENNReal.ofReal (4 * (4⁻¹ : ℝ) ^ k) := by
        congr 1
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
        norm_num

private lemma q20 (g : (F2) → ℝ≥0∞) :
    ∫⁻ x in Ω, g x ∂volume ≤ ∑' k : ℕ, ∫⁻ x in q16 (k + 1), g x ∂volume := by
  have hsub : Ω \ {(0 : F2)} ⊆ ⋃ k : ℕ, q16 (k + 1) := by
    intro x hx
    have hx0 : x ≠ 0 := by simpa using hx.2
    have hr0 : 0 < r2 x := lt_of_le_of_ne (q1 x) (Ne.symm ((q6 x).not.mpr hx0))
    have hr1 : r2 x < (4⁻¹ : ℝ) ^ 1 := by
      have h : r2 x < (1 / 2 : ℝ) ^ 2 := hx.1
      norm_num at h ⊢; exact h
    obtain ⟨k, hk1, hk2, hk3⟩ := q15 hr0 hr1
    exact mem_iUnion.mpr ⟨k - 1, by
      show (4⁻¹ : ℝ) ^ (k - 1 + 1 + 1) ≤ r2 x ∧ r2 x < (4⁻¹ : ℝ) ^ (k - 1 + 1)
      rw [show k - 1 + 1 = k by omega]
      exact ⟨hk2, hk3⟩⟩
  have hvol0 : volume ({(0 : F2)} : Set (F2)) = 0 := measure_singleton _
  calc ∫⁻ x in Ω, g x ∂volume
      ≤ ∫⁻ x in (Ω \ {(0 : F2)}) ∪ {(0 : F2)}, g x ∂volume :=
        lintegral_mono_set (fun x hx => by by_cases h : x = 0 <;> simp [hx, h])
    _ ≤ ∫⁻ x in Ω \ {(0 : F2)}, g x ∂volume + ∫⁻ x in {(0 : F2)}, g x ∂volume :=
        lintegral_union_le _ _ _
    _ = ∫⁻ x in Ω \ {(0 : F2)}, g x ∂volume := by
        rw [setLIntegral_measure_zero _ _ hvol0, add_zero]
    _ ≤ ∫⁻ x in ⋃ k : ℕ, q16 (k + 1), g x ∂volume := lintegral_mono_set hsub
    _ ≤ ∑' k : ℕ, ∫⁻ x in q16 (k + 1), g x ∂volume := lintegral_iUnion_le _ _

lemma q21 : IntegrableOn u Ω := by
  refine ⟨q10.aestronglyMeasurable, ?_⟩
  change (∫⁻ x in Ω, ‖u x‖ₑ ∂volume) < ⊤
  have hbound : ∀ k : ℕ, ∫⁻ x in q16 (k + 1), ‖u x‖ₑ ∂volume ≤
      ENNReal.ofReal ((16 / log 2) * (2⁻¹ : ℝ) ^ (k + 1)) := by
    intro k
    have hpt : ∀ x ∈ q16 (k + 1), ‖u x‖ₑ ≤
        ENNReal.ofReal ((4 * (2 : ℝ) ^ (k + 1)) / log 2) := by
      intro x hx
      have hr0 : 0 < r2 x := lt_of_lt_of_le (by positivity) hx.1
      have hL : log 2 < L x := by
        have := q13 hr0 hx.2
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
        nlinarith [log_pos (by norm_num : (1 : ℝ) < 2)]
      have hLpos : 0 < L x := lt_trans (log_pos (by norm_num)) hL
      have hx0_le : |x 0| ≤ (2⁻¹ : ℝ) ^ (k + 1) := abs_le.mpr (q18 (k + 1) hx 0 trivial)
      have hu_eq : ‖u x‖ = |x 0| / (r2 x * L x) := by
        rw [u, if_neg hr0.ne', norm_eq_abs, abs_div,
          abs_of_pos (mul_pos hr0 hLpos)]
      rw [← ofReal_norm, hu_eq]
      apply ENNReal.ofReal_le_ofReal
      calc |x 0| / (r2 x * L x)
          ≤ (2⁻¹ : ℝ) ^ (k + 1) / ((4⁻¹ : ℝ) ^ (k + 2) * log 2) := by
            gcongr
            exact hx.1
        _ = (4 * (2 : ℝ) ^ (k + 1)) / log 2 := by
            rw [show (4⁻¹ : ℝ) ^ (k + 2) = (4⁻¹ : ℝ) * ((2⁻¹ : ℝ) ^ (k + 1)) ^ 2 by
              rw [pow_succ', ← pow_mul, mul_comm (k + 1) 2, pow_mul]; norm_num]
            have h2pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) := by positivity
            field_simp
            rw [show (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) = 1 by
              rw [← mul_pow]; norm_num]
    calc ∫⁻ x in q16 (k + 1), ‖u x‖ₑ ∂volume
        ≤ ∫⁻ _ in q16 (k + 1), ENNReal.ofReal ((4 * (2 : ℝ) ^ (k + 1)) / log 2) ∂volume :=
          setLIntegral_mono' (q17 _) hpt
      _ = ENNReal.ofReal ((4 * (2 : ℝ) ^ (k + 1)) / log 2) * volume (q16 (k + 1)) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((4 * (2 : ℝ) ^ (k + 1)) / log 2) *
            ENNReal.ofReal (4 * (4⁻¹ : ℝ) ^ (k + 1)) := by
          gcongr
          exact q19 (k + 1)
      _ = ENNReal.ofReal ((16 / log 2) * (2⁻¹ : ℝ) ^ (k + 1)) := by
          have hlog2 : 0 < log 2 := log_pos (by norm_num)
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show (4⁻¹ : ℝ) ^ (k + 1) = ((2⁻¹ : ℝ) ^ (k + 1)) ^ 2 by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num]
          have hmul : (2 : ℝ) ^ (k + 1) * (2⁻¹ : ℝ) ^ (k + 1) = 1 := by
            rw [← mul_pow]; norm_num
          calc ((4 * (2 : ℝ) ^ (k + 1)) / log 2) * (4 * ((2⁻¹ : ℝ) ^ (k + 1)) ^ 2)
              = (16 / log 2) * ((2 : ℝ) ^ (k + 1) * (2⁻¹ : ℝ) ^ (k + 1)) * (2⁻¹ : ℝ) ^ (k + 1) := by ring
            _ = (16 / log 2) * (2⁻¹ : ℝ) ^ (k + 1) := by rw [hmul, mul_one]
  have hsum : Summable (fun k : ℕ => (16 / log 2) * (2⁻¹ : ℝ) ^ (k + 1)) := by
    have hgeom : Summable (fun k : ℕ => (2⁻¹ : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ'] using (hgeom.mul_left (2⁻¹ : ℝ)).mul_left (16 / log 2)
  refine lt_of_le_of_lt (q20 _) ?_
  calc ∑' k : ℕ, ∫⁻ x in q16 (k + 1), ‖u x‖ₑ ∂volume
      ≤ ∑' k : ℕ, ENNReal.ofReal ((16 / log 2) * (2⁻¹ : ℝ) ^ (k + 1)) :=
        ENNReal.tsum_le_tsum hbound
    _ = ENNReal.ofReal (∑' k : ℕ, (16 / log 2) * (2⁻¹ : ℝ) ^ (k + 1)) := by
        have hlog2 : 0 ≤ log 2 := (log_pos (by norm_num)).le
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
    _ < ⊤ := ENNReal.ofReal_lt_top

lemma q22 : IntegrableOn f₀ Ω := by
  refine ⟨q11.aestronglyMeasurable, ?_⟩
  change (∫⁻ x in Ω, ‖f₀ x‖ₑ ∂volume) < ⊤
  have hbound : ∀ k : ℕ, ∫⁻ x in q16 (k + 1), ‖f₀ x‖ₑ ∂volume ≤
      ENNReal.ofReal ((16 / log 2 ^ 2) * ((k + 1 : ℝ) ^ (-2 : ℝ))) := by
    intro k
    have hlog2 : 0 < log 2 := log_pos (by norm_num)
    have hpt : ∀ x ∈ q16 (k + 1), ‖f₀ x‖ₑ ≤
        ENNReal.ofReal ((4 : ℝ) ^ (k + 2) / (((k + 1 : ℝ) * log 2) ^ 2)) := by
      intro x hx
      have hr0 : 0 < r2 x := lt_of_lt_of_le (by positivity) hx.1
      have hL : ((k + 1 : ℕ) : ℝ) * log 2 < L x := q13 hr0 hx.2
      have hLpos : 0 < L x := lt_trans (mul_pos (by positivity) hlog2) hL
      have hf_eq : ‖f₀ x‖ = 1 / (r2 x * L x ^ 2) := by
        rw [f₀, if_neg hr0.ne', norm_eq_abs, abs_div, abs_one,
          abs_of_pos (mul_pos hr0 (sq_pos_of_pos hLpos))]
      rw [← ofReal_norm, hf_eq]
      apply ENNReal.ofReal_le_ofReal
      calc 1 / (r2 x * L x ^ 2)
          ≤ 1 / ((4⁻¹ : ℝ) ^ (k + 2) * (((k + 1 : ℝ) * log 2) ^ 2)) := by
            gcongr
            · exact hx.1
            · exact_mod_cast hL.le
        _ = (4 : ℝ) ^ (k + 2) / (((k + 1 : ℝ) * log 2) ^ 2) := by
            rw [inv_pow, div_eq_mul_inv, mul_inv, inv_inv]
            ring
    calc ∫⁻ x in q16 (k + 1), ‖f₀ x‖ₑ ∂volume
        ≤ ∫⁻ _ in q16 (k + 1), ENNReal.ofReal ((4 : ℝ) ^ (k + 2) / (((k + 1 : ℝ) * log 2) ^ 2)) ∂volume :=
          setLIntegral_mono' (q17 _) hpt
      _ = ENNReal.ofReal ((4 : ℝ) ^ (k + 2) / (((k + 1 : ℝ) * log 2) ^ 2)) * volume (q16 (k + 1)) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (k + 2) / (((k + 1 : ℝ) * log 2) ^ 2)) *
            ENNReal.ofReal (4 * (4⁻¹ : ℝ) ^ (k + 1)) := by
          gcongr
          exact q19 (k + 1)
      _ = ENNReal.ofReal ((16 / log 2 ^ 2) * ((k + 1 : ℝ) ^ (-2 : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h4 : (4 : ℝ) ^ (k + 2) * (4⁻¹ : ℝ) ^ (k + 1) = 4 := by
            rw [pow_succ', mul_assoc]
            have h1 : (4 : ℝ) ^ (k + 1) * (4⁻¹ : ℝ) ^ (k + 1) = 1 := by
              rw [← mul_pow]; norm_num
            linarith
          rw [rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
          calc ((4 : ℝ) ^ (k + 2) / (((k + 1 : ℝ) * log 2) ^ 2)) * (4 * (4⁻¹ : ℝ) ^ (k + 1))
              = (4 * ((4 : ℝ) ^ (k + 2) * (4⁻¹ : ℝ) ^ (k + 1))) / (((k + 1 : ℝ) ^ 2) * log 2 ^ 2) := by ring
            _ = (16 / log 2 ^ 2) * ((k + 1 : ℝ) ^ 2)⁻¹ := by
                rw [h4]; field_simp; ring
  have hsum : Summable (fun k : ℕ => (16 / log 2 ^ 2) * ((k + 1 : ℝ) ^ (-2 : ℝ))) := by
    have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
      simp
    have hp1 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) :=
      (summable_nat_add_iff 1).mpr hp
    simpa [Nat.cast_add, Nat.cast_one] using hp1.mul_left (16 / log 2 ^ 2)
  refine lt_of_le_of_lt (q20 _) ?_
  calc ∑' k : ℕ, ∫⁻ x in q16 (k + 1), ‖f₀ x‖ₑ ∂volume
      ≤ ∑' k : ℕ, ENNReal.ofReal ((16 / log 2 ^ 2) * ((k + 1 : ℝ) ^ (-2 : ℝ))) :=
        ENNReal.tsum_le_tsum hbound
    _ = ENNReal.ofReal (∑' k : ℕ, (16 / log 2 ^ 2) * ((k + 1 : ℝ) ^ (-2 : ℝ))) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-! ## Part 2: Partial derivatives, IBP, Clairaut, cutoff χ ε, and PDE on Ω \ {0} -/

lemma q23 {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => update x i s) (Pi.single i (1 : ℝ)) t := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hj : j = i
  · subst hj
    simp only [update_self, Pi.single_eq_same]
    exact hasDerivAt_id' t
  · simp only [update_of_ne hj, Pi.single_eq_of_ne hj]
    exact hasDerivAt_const t (x j)

lemma q24 {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : Differentiable ℝ φ)
    (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (update x i s))
      (fderiv ℝ φ (update x i t) (Pi.single i 1)) t :=
  (hφ _).hasFDerivAt.comp_hasDerivAt t (q23 x i t)

lemma q25 {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : Differentiable ℝ φ)
    (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv n i φ x = fderiv ℝ φ x (Pi.single i 1) := by
  unfold partialDeriv
  have h := (q24 hφ x i (x i)).deriv
  simpa [update_eq_self] using h

lemma q26 {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (i : Fin n) : Continuous (partialDeriv n i φ) := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have heq : partialDeriv n i φ = fun x => fderiv ℝ φ x (Pi.single i 1) :=
    funext (q25 hdiff i)
  rw [heq]
  exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

lemma q27 {n : ℕ} {m : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (m + 1 : ℕ) φ) (i : Fin n) : ContDiff ℝ (m : ℕ) (partialDeriv n i φ) := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by positivity)
  have heq : partialDeriv n i φ = fun x => fderiv ℝ φ x (Pi.single i 1) :=
    funext (q25 hdiff i)
  rw [heq]
  have hle : ((m : ℕ) + 1 : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  exact (hφ.fderiv_right (m := m) (by exact_mod_cast hle)).clm_apply contDiff_const

lemma q28 {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv n i (partialDeriv n j φ) x = partialDeriv n j (partialDeriv n i φ) x := by
  have h1 : ContDiff ℝ (1 : ℕ) (partialDeriv n j φ) := q27 (m := 1) hφ j
  have h2 : ContDiff ℝ (1 : ℕ) (partialDeriv n i φ) := q27 (m := 1) hφ i
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hdf : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by simp)
  have hsymm : IsSymmSndFDerivAt ℝ φ x := (hφ.contDiffAt).isSymmSndFDerivAt (by simp)
  have eq_j : partialDeriv n j φ = fun y => fderiv ℝ φ y (Pi.single j 1) :=
    funext (q25 hdφ j)
  have eq_i : partialDeriv n i φ = fun y => fderiv ℝ φ y (Pi.single i 1) :=
    funext (q25 hdφ i)
  rw [q25 (h1.differentiable (by simp)) i x,
      q25 (h2.differentiable (by simp)) j x]
  have hf_j : fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x =
      (fderiv ℝ (fderiv ℝ φ) x).flip (Pi.single j 1) := by
    have hclm : HasFDerivAt (fun y => (fderiv ℝ φ y) (Pi.single j 1))
        ((fderiv ℝ (fderiv ℝ φ) x).flip (Pi.single j 1)) x :=
      ((hdf x).hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).congr_fderiv (by
        ext v; simp)
    exact hclm.fderiv
  have hf_i : fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single i 1)) x =
      (fderiv ℝ (fderiv ℝ φ) x).flip (Pi.single i 1) := by
    have hclm : HasFDerivAt (fun y => (fderiv ℝ φ y) (Pi.single i 1))
        ((fderiv ℝ (fderiv ℝ φ) x).flip (Pi.single i 1)) x :=
      ((hdf x).hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).congr_fderiv (by
        ext v; simp)
    exact hclm.fderiv
  rw [eq_j, eq_i, hf_j, hf_i]
  simp only [ContinuousLinearMap.flip_apply]
  exact hsymm.eq (Pi.single i 1) (Pi.single j 1)

lemma q29 {n : ℕ} {F G : (Fin n → ℝ) → ℝ}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv n i (fun y => F y + G y) x = partialDeriv n i F x + partialDeriv n i G x := by
  unfold partialDeriv
  exact deriv_add ((q24 hF x i (x i)).differentiableAt)
    ((q24 hG x i (x i)).differentiableAt)

lemma q30 {n : ℕ} (c : ℝ) {F : (Fin n → ℝ) → ℝ}
    (hF : Differentiable ℝ F) (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv n i (fun y => c * F y) x = c * partialDeriv n i F x := by
  unfold partialDeriv
  exact deriv_const_mul c ((q24 hF x i (x i)).differentiableAt)

lemma q31 {n : ℕ} {F G : (Fin n → ℝ) → ℝ}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv n i (fun y => F y * G y) x =
      partialDeriv n i F x * G x + F x * partialDeriv n i G x := by
  unfold partialDeriv
  have h := deriv_mul ((q24 hF x i (x i)).differentiableAt)
    ((q24 hG x i (x i)).differentiableAt)
  change deriv ((fun s => F (update x i s)) * fun s => G (update x i s)) (x i) = _
  simpa only [update_eq_self] using h

lemma q32 {n : ℕ} {F G : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)}
    (hs : IsOpen s) (hFG : ∀ y ∈ s, F y = G y) (i : Fin n) {x : Fin n → ℝ} (hx : x ∈ s) :
    partialDeriv n i F x = partialDeriv n i G x := by
  unfold partialDeriv
  refine EventuallyEq.deriv_eq ?_
  have hcont : ContinuousAt (fun t : ℝ => update x i t) (x i) :=
    (q23 x i (x i)).continuousAt
  have hev : ∀ᶠ t in 𝓝 (x i), update x i t ∈ s :=
    hcont.preimage_mem_nhds (by simpa [update_eq_self] using hs.mem_nhds hx)
  exact hev.mono fun t ht => hFG _ ht

lemma q33 {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (i : Fin n) {x : Fin n → ℝ} (hx : x ∉ tsupport G) :
    partialDeriv n i G x = 0 := by
  have hzero : ∀ y ∈ (tsupport G)ᶜ, G y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport hy
  have h := q32 isClosed_closure.isOpen_compl hzero i hx
  simpa [partialDeriv] using h

lemma q34 {n : ℕ} (φ : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv n i (fun y => φ (-y)) x = -partialDeriv n i φ (-x) := by
  unfold partialDeriv
  have hupd : (fun t : ℝ => φ (-update x i t)) =
      (fun t : ℝ => φ (update (-x) i (-t))) := by
    ext t
    congr 1
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [hupd]
  simpa using (deriv_comp_neg (fun s : ℝ => φ (update (-x) i s)) (x i))

lemma q35 (φ : (F2) → ℝ) (hφ : ∀ x, φ (-x) = φ x) (x : F2) :
    laplacian 2 φ (-x) = laplacian 2 φ x := by
  unfold laplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : partialDeriv 2 i φ = fun y => -partialDeriv 2 i φ (-y) := by
    ext y
    have hcomp := q34 φ i y
    have hfun : (fun z => φ (-z)) = φ := funext hφ
    rw [hfun] at hcomp
    linarith
  calc partialDeriv 2 i (partialDeriv 2 i φ) (-x)
      = partialDeriv 2 i (fun y => -partialDeriv 2 i φ (-y)) (-x) := by
          conv_lhs => rw [h1]
    _ = -partialDeriv 2 i (fun y => partialDeriv 2 i φ (-y)) (-x) := by
          unfold partialDeriv
          exact deriv.neg
    _ = -(-partialDeriv 2 i (partialDeriv 2 i φ) (-(-x))) := by
          rw [q34]
    _ = partialDeriv 2 i (partialDeriv 2 i φ) x := by simp

private lemma q36 (a b : ℝ) :
    (finTwoArrow.symm (a, b)) 0 = a ∧
      (finTwoArrow.symm (a, b)) 1 = b := by
  have h : finTwoArrow (finTwoArrow.symm (a, b)) = (a, b) :=
    apply_symm_apply _ _
  have h0 : (finTwoArrow (finTwoArrow.symm (a, b))).1 = a :=
    congrArg Prod.fst h
  have h1 : (finTwoArrow (finTwoArrow.symm (a, b))).2 = b :=
    congrArg Prod.snd h
  simp only [finTwoArrow_apply] at h0 h1
  exact ⟨h0, h1⟩

private lemma q37 (a b t : ℝ) :
    update (finTwoArrow.symm (a, b)) 0 t =
      finTwoArrow.symm (t, b) := by
  ext i
  fin_cases i <;> simp

private lemma q38 (a b t : ℝ) :
    update (finTwoArrow.symm (a, b)) 1 t =
      finTwoArrow.symm (a, t) := by
  ext i
  fin_cases i <;> simp

private lemma q39 {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hG : HasCompactSupport G) (i : Fin n) :
    HasCompactSupport (partialDeriv n i G) := by
  refine HasCompactSupport.of_support_subset_isCompact hG ?_
  intro x hx
  by_contra hnx
  exact hx (q33 i hnx)

private lemma q40 {H : (F2) → ℝ}
    (hH : HasCompactSupport H) (b : ℝ) :
    HasCompactSupport (fun t : ℝ => H (finTwoArrow.symm (t, b))) := by
  obtain ⟨R, hR⟩ := (hH.isCompact.isBounded).subset_closedBall 0
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
  intro t ht
  by_contra hnt
  have hgt : R < |t| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnt
    rcases hnt with h | h
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs t)
    · exact lt_of_lt_of_le h (le_abs_self t)
  have hnorm : R < ‖finTwoArrow.symm (t, b)‖ := by
    have ht_le : |t| ≤ ‖finTwoArrow.symm (t, b)‖ := by
      have := norm_le_pi_norm (finTwoArrow.symm (t, b)) 0
      rwa [(q36 t b).1, norm_eq_abs] at this
    linarith
  have hnot : finTwoArrow.symm (t, b) ∉ tsupport H := by
    intro hm
    have := hR hm
    simp only [mem_closedBall, dist_zero_right] at this
    linarith
  exact ht (image_eq_zero_of_notMem_tsupport hnot)

private lemma q41 {H : (F2) → ℝ}
    (hH : HasCompactSupport H) (a : ℝ) :
    HasCompactSupport (fun t : ℝ => H (finTwoArrow.symm (a, t))) := by
  obtain ⟨R, hR⟩ := (hH.isCompact.isBounded).subset_closedBall 0
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
  intro t ht
  by_contra hnt
  have hgt : R < |t| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnt
    rcases hnt with h | h
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs t)
    · exact lt_of_lt_of_le h (le_abs_self t)
  have hnorm : R < ‖finTwoArrow.symm (a, t)‖ := by
    have ht_le : |t| ≤ ‖finTwoArrow.symm (a, t)‖ := by
      have := norm_le_pi_norm (finTwoArrow.symm (a, t)) 1
      rwa [(q36 a t).2, norm_eq_abs] at this
    linarith
  have hnot : finTwoArrow.symm (a, t) ∉ tsupport H := by
    intro hm
    have := hR hm
    simp only [mem_closedBall, dist_zero_right] at this
    linarith
  exact ht (image_eq_zero_of_notMem_tsupport hnot)

lemma q42 (i : Fin 2) {F G : (F2) → ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (hsG : HasCompactSupport G) :
    (∫ x : F2, F x * partialDeriv 2 i G x) =
      - ∫ x : F2, partialDeriv 2 i F x * G x := by
  have hdF : Differentiable ℝ F := hF.differentiable (by simp)
  have hdG : Differentiable ℝ G := hG.differentiable (by simp)
  have hcF : Continuous F := hF.continuous
  have hcG : Continuous G := hG.continuous
  have hcdF : Continuous (partialDeriv 2 i F) := q26 hF i
  have hcdG : Continuous (partialDeriv 2 i G) := q26 hG i
  have hmp : MeasurePreserving (finTwoArrow.symm : ℝ × ℝ → F2)
      (volume.prod volume) volume := by
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
    exact hvol ▸ (volume_preserving_finTwoArrow ℝ).symm
  have hint1 : Integrable (fun x => F x * partialDeriv 2 i G x) :=
    (hcF.mul hcdG).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (q39 hsG i))
  have hint2 : Integrable (fun x => partialDeriv 2 i F x * G x) :=
    (hcdF.mul hcG).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hsG)
  have hint1p : Integrable (fun p : ℝ × ℝ =>
      F (finTwoArrow.symm p) *
        partialDeriv 2 i G (finTwoArrow.symm p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb finTwoArrow.symm.measurableEmbedding).mpr hint1
  have hint2p : Integrable (fun p : ℝ × ℝ =>
      partialDeriv 2 i F (finTwoArrow.symm p) *
        G (finTwoArrow.symm p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb finTwoArrow.symm.measurableEmbedding).mpr hint2
  rw [← hmp.integral_comp' (g := fun x => F x * partialDeriv 2 i G x),
      ← hmp.integral_comp' (g := fun x => partialDeriv 2 i F x * G x)]
  have hcont_symm : Continuous (finTwoArrow.symm : ℝ × ℝ → F2) := by
    rw [continuous_pi_iff]
    intro j
    fin_cases j
    · simpa [q36] using continuous_fst
    · simpa [q36] using continuous_snd
  fin_cases i
  · rw [integral_prod_symm _ hint1p, integral_prod_symm _ hint2p, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    let u1 : ℝ → ℝ := fun a => F (finTwoArrow.symm (a, b))
    let v1 : ℝ → ℝ := fun a => G (finTwoArrow.symm (a, b))
    let u1' : ℝ → ℝ := fun a => partialDeriv 2 0 F (finTwoArrow.symm (a, b))
    let v1' : ℝ → ℝ := fun a => partialDeriv 2 0 G (finTwoArrow.symm (a, b))
    have hcont_slice : Continuous (fun t : ℝ => finTwoArrow.symm (t, b)) :=
      hcont_symm.comp (continuous_id.prodMk continuous_const)
    have hu1 : ∀ a ∈ tsupport v1, HasDerivAt u1 (u1' a) a := by
      intro a _
      have hd := q24 hdF (finTwoArrow.symm (a, b)) 0 a
      have hupd : (fun s : ℝ => F (update (finTwoArrow.symm (a, b)) 0 s)) = u1 := by
        ext s; dsimp only [u1]; rw [q37]
      rw [hupd] at hd
      have hval : partialDeriv 2 0 F (finTwoArrow.symm (a, b)) =
          fderiv ℝ F (update (finTwoArrow.symm (a, b)) 0 a) (Pi.single 0 1) := by
        rw [q25 hdF 0, q37]
      rwa [← hval] at hd
    have hv1 : ∀ a ∈ tsupport u1, HasDerivAt v1 (v1' a) a := by
      intro a _
      have hd := q24 hdG (finTwoArrow.symm (a, b)) 0 a
      have hupd : (fun s : ℝ => G (update (finTwoArrow.symm (a, b)) 0 s)) = v1 := by
        ext s; dsimp only [v1]; rw [q37]
      rw [hupd] at hd
      have hval : partialDeriv 2 0 G (finTwoArrow.symm (a, b)) =
          fderiv ℝ G (update (finTwoArrow.symm (a, b)) 0 a) (Pi.single 0 1) := by
        rw [q25 hdG 0, q37]
      rwa [← hval] at hd
    have hcs1 : HasCompactSupport (fun a => F (finTwoArrow.symm (a, b)) *
        partialDeriv 2 0 G (finTwoArrow.symm (a, b))) :=
      q40
        (HasCompactSupport.mul_left (q39 hsG 0)) b
    have hcs2 : HasCompactSupport (fun a => partialDeriv 2 0 F (finTwoArrow.symm (a, b)) *
        G (finTwoArrow.symm (a, b))) :=
      q40 (HasCompactSupport.mul_left hsG) b
    have hcs3 : HasCompactSupport (fun a => F (finTwoArrow.symm (a, b)) *
        G (finTwoArrow.symm (a, b))) :=
      q40 (HasCompactSupport.mul_left hsG) b
    exact integral_mul_deriv_eq_deriv_mul_of_integrable hu1 hv1
      (((hcF.comp hcont_slice).mul (hcdG.comp hcont_slice)).integrable_of_hasCompactSupport hcs1)
      (((hcdF.comp hcont_slice).mul (hcG.comp hcont_slice)).integrable_of_hasCompactSupport hcs2)
      (((hcF.comp hcont_slice).mul (hcG.comp hcont_slice)).integrable_of_hasCompactSupport hcs3)
  · rw [integral_prod _ hint1p, integral_prod _ hint2p, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    let u1 : ℝ → ℝ := fun b => F (finTwoArrow.symm (a, b))
    let v1 : ℝ → ℝ := fun b => G (finTwoArrow.symm (a, b))
    let u1' : ℝ → ℝ := fun b => partialDeriv 2 1 F (finTwoArrow.symm (a, b))
    let v1' : ℝ → ℝ := fun b => partialDeriv 2 1 G (finTwoArrow.symm (a, b))
    have hcont_slice : Continuous (fun t : ℝ => finTwoArrow.symm (a, t)) :=
      hcont_symm.comp (continuous_const.prodMk continuous_id)
    have hu1 : ∀ b ∈ tsupport v1, HasDerivAt u1 (u1' b) b := by
      intro b _
      have hd := q24 hdF (finTwoArrow.symm (a, b)) 1 b
      have hupd : (fun s : ℝ => F (update (finTwoArrow.symm (a, b)) 1 s)) = u1 := by
        ext s; dsimp only [u1]; rw [q38]
      rw [hupd] at hd
      have hval : partialDeriv 2 1 F (finTwoArrow.symm (a, b)) =
          fderiv ℝ F (update (finTwoArrow.symm (a, b)) 1 b) (Pi.single 1 1) := by
        rw [q25 hdF 1, q38]
      rwa [← hval] at hd
    have hv1 : ∀ b ∈ tsupport u1, HasDerivAt v1 (v1' b) b := by
      intro b _
      have hd := q24 hdG (finTwoArrow.symm (a, b)) 1 b
      have hupd : (fun s : ℝ => G (update (finTwoArrow.symm (a, b)) 1 s)) = v1 := by
        ext s; dsimp only [v1]; rw [q38]
      rw [hupd] at hd
      have hval : partialDeriv 2 1 G (finTwoArrow.symm (a, b)) =
          fderiv ℝ G (update (finTwoArrow.symm (a, b)) 1 b) (Pi.single 1 1) := by
        rw [q25 hdG 1, q38]
      rwa [← hval] at hd
    have hcs1 : HasCompactSupport (fun b => F (finTwoArrow.symm (a, b)) *
        partialDeriv 2 1 G (finTwoArrow.symm (a, b))) :=
      q41
        (HasCompactSupport.mul_left (q39 hsG 1)) a
    have hcs2 : HasCompactSupport (fun b => partialDeriv 2 1 F (finTwoArrow.symm (a, b)) *
        G (finTwoArrow.symm (a, b))) :=
      q41 (HasCompactSupport.mul_left hsG) a
    have hcs3 : HasCompactSupport (fun b => F (finTwoArrow.symm (a, b)) *
        G (finTwoArrow.symm (a, b))) :=
      q41 (HasCompactSupport.mul_left hsG) a
    exact integral_mul_deriv_eq_deriv_mul_of_integrable hu1 hv1
      (((hcF.comp hcont_slice).mul (hcdG.comp hcont_slice)).integrable_of_hasCompactSupport hcs1)
      (((hcdF.comp hcont_slice).mul (hcG.comp hcont_slice)).integrable_of_hasCompactSupport hcs2)
      (((hcF.comp hcont_slice).mul (hcG.comp hcont_slice)).integrable_of_hasCompactSupport hcs3)

/-! ## Part 3: Smooth radial cutoff χ ε, PDE on Ω \ {0}, and ε → 0⁺ limit -/

lemma q43 : Continuous r2 :=
  (continuous_apply 0).pow 2 |>.add ((continuous_apply 1).pow 2)

lemma q44 : ContDiff ℝ ⊤ r2 :=
  (contDiff_apply ℝ ℝ 0).pow 2 |>.add ((contDiff_apply ℝ ℝ 1).pow 2)

lemma q45 (i : Fin 2) (x : F2) : partialDeriv 2 i r2 x = 2 * x i := by
  unfold partialDeriv
  have hd : HasDerivAt (fun t : ℝ => r2 (update x i t)) (2 * x i) (x i) := by
    fin_cases i
    · have hfn : (fun t : ℝ => r2 (update x 0 t)) = fun t => t ^ 2 + x 1 ^ 2 := by
        ext t; simp [r2]
      change HasDerivAt (fun t : ℝ => r2 (update x 0 t)) (2 * x 0) (x 0)
      rw [hfn]
      simpa using ((hasDerivAt_pow 2 (x 0)).add_const (x 1 ^ 2))
    · have hfn : (fun t : ℝ => r2 (update x 1 t)) = fun t => x 0 ^ 2 + t ^ 2 := by
        ext t; simp [r2]
      change HasDerivAt (fun t : ℝ => r2 (update x 1 t)) (2 * x 1) (x 1)
      rw [hfn]
      simpa using ((hasDerivAt_pow 2 (x 1)).const_add (x 0 ^ 2))
  exact hd.deriv

noncomputable def q46 : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

noncomputable def χ (ε : ℝ) (x : F2) : ℝ := 1 - q46 (r2 x / ε ^ 2)

lemma q47 (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (χ ε) := by
  unfold χ
  exact contDiff_const.sub ((q46.contDiff (n := (⊤ : ℕ∞))).comp
    ((q44.of_le (by exact_mod_cast le_top)).div_const (ε ^ 2)))

lemma q48 (ε : ℝ) (x : F2) : 0 ≤ χ ε x := by
  unfold χ
  linarith [q46.le_one (x := r2 x / ε ^ 2)]

lemma q49 (ε : ℝ) (x : F2) : χ ε x ≤ 1 := by
  unfold χ
  linarith [q46.nonneg (x := r2 x / ε ^ 2)]

lemma q50 (ε : ℝ) (x : F2) : χ ε (-x) = χ ε x := by
  simp [χ, q2]

lemma q51 {ε : ℝ} (hε : 0 < ε) {x : F2} (hx : r2 x ≤ ε ^ 2) :
    χ ε x = 0 := by
  unfold χ
  have hmem : r2 x / ε ^ 2 ∈ closedBall (0 : ℝ) 1 := by
    simp only [mem_closedBall, dist_zero_right, norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (q1 x) (sq_nonneg ε))]
    exact (div_le_one (sq_pos_of_pos hε)).mpr hx
  rw [q46.one_of_mem_closedBall hmem, sub_self]

lemma q52 {ε : ℝ} (hε : 0 < ε) {x : F2} (hx : 2 * ε ^ 2 ≤ r2 x) :
    χ ε x = 1 := by
  unfold χ
  have hdist : (2 : ℝ) ≤ dist (r2 x / ε ^ 2) 0 := by
    simp only [dist_zero_right, norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (q1 x) (sq_nonneg ε))]
    exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr hx
  rw [q46.zero_of_le_dist hdist, sub_zero]

lemma q53 (ε : ℝ) (i : Fin 2) (x : F2) :
    partialDeriv 2 i (χ ε) (-x) = -partialDeriv 2 i (χ ε) x := by
  have h := q34 (χ ε) i (-x)
  have hfun : (fun y => χ ε (-y)) = χ ε := funext (q50 ε)
  rw [hfun, neg_neg] at h
  linarith

lemma q54 (ε : ℝ) (x : F2) :
    laplacian 2 (χ ε) (-x) = laplacian 2 (χ ε) x :=
  q35 (χ ε) (q50 ε) x

private lemma q55 : ContDiff ℝ 1 (deriv q46) := by
  have h2 : ContDiff ℝ 2 q46 := q46.contDiff
  have hd : (deriv q46 : ℝ → ℝ) = fun t => fderiv ℝ q46 t 1 := by
    ext t
    have hf := ((h2.differentiable (by simp)) t).hasFDerivAt
    exact hf.hasDerivAt.deriv
  rw [hd]
  exact (h2.fderiv_right (m := (1 : ℕ)) (by norm_num)).clm_apply contDiff_const

noncomputable def M₁ : ℝ := sSup ((fun t : ℝ => |deriv q46 t|) '' Icc 0 2)
noncomputable def M₂ : ℝ := sSup ((fun t : ℝ => |deriv (deriv q46) t|) '' Icc 0 2)

private lemma q56 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) : |deriv q46 t| ≤ M₁ := by
  have hc : Continuous (fun s : ℝ => |deriv q46 s|) :=
    ((q46.contDiff (n := 2)).continuous_deriv (by simp)).abs
  exact le_csSup (isCompact_Icc.image hc).bddAbove ⟨t, ht, rfl⟩

private lemma q57 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    |deriv (deriv q46) t| ≤ M₂ := by
  have hc : Continuous (fun s : ℝ => |deriv (deriv q46) s|) :=
    (q55.continuous_deriv (by simp)).abs
  exact le_csSup (isCompact_Icc.image hc).bddAbove ⟨t, ht, rfl⟩

lemma q58 : 0 ≤ M₁ :=
  le_trans (abs_nonneg _) (q56 ⟨le_rfl, by norm_num⟩)

lemma q59 : 0 ≤ M₂ :=
  le_trans (abs_nonneg _) (q57 ⟨le_rfl, by norm_num⟩)

lemma q60 {ε : ℝ} (_hε : ε ≠ 0) (i : Fin 2) (x : F2) :
    partialDeriv 2 i (χ ε) x = -deriv q46 (r2 x / ε ^ 2) * (2 * x i / ε ^ 2) := by
  have hb_diff : Differentiable ℝ q46 := (q46.contDiff (n := 1)).differentiable (by simp)
  have hr2_diff : Differentiable ℝ r2 := q44.differentiable (by simp)
  have h1 : HasDerivAt (fun t : ℝ => r2 (update x i t) / ε ^ 2)
      (partialDeriv 2 i r2 x / ε ^ 2) (x i) := by
    have hd := q24 hr2_diff x i (x i)
    rw [update_eq_self, ← q25 hr2_diff i x] at hd
    exact hd.div_const (ε ^ 2)
  have hcomp := (hb_diff (r2 (update x i (x i)) / ε ^ 2)).hasDerivAt.comp (x i) h1
  rw [update_eq_self] at hcomp
  have h2 : HasDerivAt (fun t : ℝ => 1 - q46 (r2 (update x i t) / ε ^ 2))
      (-deriv q46 (r2 x / ε ^ 2) * (partialDeriv 2 i r2 x / ε ^ 2)) (x i) := by
    simpa [neg_mul] using hcomp.const_sub 1
  unfold partialDeriv χ
  rw [h2.deriv, q45]

lemma q61 {ε : ℝ} (hε : 0 < ε) (i : Fin 2) {x : F2}
    (hx : r2 x < ε ^ 2 ∨ 2 * ε ^ 2 < r2 x) :
    partialDeriv 2 i (χ ε) x = 0 := by
  rcases hx with hlt | hgt
  · have hs : IsOpen {y : F2 | r2 y < ε ^ 2} := isOpen_lt q43 continuous_const
    have h := q32 hs (fun y hy => q51 hε hy.le) i hlt
    simpa [partialDeriv] using h
  · have hs : IsOpen {y : F2 | 2 * ε ^ 2 < r2 y} := isOpen_lt continuous_const q43
    have h := q32 hs (fun y hy => q52 hε hy.le) i hgt
    simpa [partialDeriv] using h

lemma q62 {ε : ℝ} (hε : 0 < ε) {x : F2}
    (hx : r2 x < ε ^ 2 ∨ 2 * ε ^ 2 < r2 x) :
    laplacian 2 (χ ε) x = 0 := by
  unfold laplacian
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases hx with hlt | hgt
  · have hs : IsOpen {y : F2 | r2 y < ε ^ 2} := isOpen_lt q43 continuous_const
    have h := q32 hs (fun y hy => q61 hε i (Or.inl hy)) i hlt
    simpa [partialDeriv] using h
  · have hs : IsOpen {y : F2 | 2 * ε ^ 2 < r2 y} := isOpen_lt continuous_const q43
    have h := q32 hs (fun y hy => q61 hε i (Or.inr hy)) i hgt
    simpa [partialDeriv] using h

lemma q63 {ε : ℝ} (hε : 0 < ε) (i : Fin 2) (x : F2) :
    |partialDeriv 2 i (χ ε) x| ≤ 4 * M₁ / ε := by
  by_cases hann : ε ^ 2 ≤ r2 x ∧ r2 x ≤ 2 * ε ^ 2
  · rw [q60 hε.ne' i x]
    have ht : r2 x / ε ^ 2 ∈ Icc (0 : ℝ) 2 :=
      ⟨div_nonneg (q1 x) (sq_nonneg ε), (div_le_iff₀ (sq_pos_of_pos hε)).mpr hann.2⟩
    have hd1 : |deriv q46 (r2 x / ε ^ 2)| ≤ M₁ := q56 ht
    have hxi : |x i| ≤ 2 * ε := by
      have hsq : x i ^ 2 ≤ r2 x := by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact le_add_of_nonneg_right (sq_nonneg _)
        · exact le_add_of_nonneg_left (sq_nonneg _)
      rw [← sq_abs (x i)] at hsq
      nlinarith [abs_nonneg (x i)]
    calc |-deriv q46 (r2 x / ε ^ 2) * (2 * x i / ε ^ 2)|
        = |deriv q46 (r2 x / ε ^ 2)| * (2 * |x i| / ε ^ 2) := by
          rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (sq_pos_of_pos hε)]
      _ ≤ M₁ * (2 * (2 * ε) / ε ^ 2) := by gcongr; exact q58
      _ = 4 * M₁ / ε := by field_simp; ring
  · have hx : r2 x < ε ^ 2 ∨ 2 * ε ^ 2 < r2 x := by
      rw [not_and_or, not_le, not_le] at hann; exact hann
    rw [q61 hε i hx, abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) q58) hε.le

lemma q64 {ε : ℝ} (hε : 0 < ε) (x : F2) :
    |laplacian 2 (χ ε) x| ≤ (16 * M₂ + 4 * M₁) / ε ^ 2 := by
  by_cases hann : ε ^ 2 ≤ r2 x ∧ r2 x ≤ 2 * ε ^ 2
  · have hd1_diff : Differentiable ℝ (deriv q46) := q55.differentiable (by simp)
    have hr2_diff : Differentiable ℝ r2 := q44.differentiable (by simp)
    have ht : r2 x / ε ^ 2 ∈ Icc (0 : ℝ) 2 :=
      ⟨div_nonneg (q1 x) (sq_nonneg ε), (div_le_iff₀ (sq_pos_of_pos hε)).mpr hann.2⟩
    have hd1 : |deriv q46 (r2 x / ε ^ 2)| ≤ M₁ := q56 ht
    have hd2 : |deriv (deriv q46) (r2 x / ε ^ 2)| ≤ M₂ := q57 ht
    have hterm : ∀ i : Fin 2,
        |partialDeriv 2 i (partialDeriv 2 i (χ ε)) x| ≤ (8 * M₂ + 2 * M₁) / ε ^ 2 := by
      intro i
      have hfn : partialDeriv 2 i (χ ε) =
          fun y => -deriv q46 (r2 y / ε ^ 2) * (2 * y i / ε ^ 2) :=
        funext (q60 hε.ne' i)
      have hA : HasDerivAt (fun t : ℝ => -deriv q46 (r2 (update x i t) / ε ^ 2))
          (-deriv (deriv q46) (r2 x / ε ^ 2) * (2 * x i / ε ^ 2)) (x i) := by
        have h1 : HasDerivAt (fun t : ℝ => r2 (update x i t) / ε ^ 2)
            (partialDeriv 2 i r2 x / ε ^ 2) (x i) := by
          have hd := q24 hr2_diff x i (x i)
          rw [update_eq_self, ← q25 hr2_diff i x] at hd
          exact hd.div_const (ε ^ 2)
        have hcomp := (hd1_diff (r2 (update x i (x i)) / ε ^ 2)).hasDerivAt.comp (x i) h1
        rw [update_eq_self, q45] at hcomp
        simpa [neg_mul] using hcomp.const_mul (-1)
      have hB : HasDerivAt (fun t : ℝ => 2 * (update x i t i) / ε ^ 2)
          (2 / ε ^ 2) (x i) := by
        have hfnB : (fun t : ℝ => 2 * (update x i t i) / ε ^ 2) =
            fun t => (2 / ε ^ 2) * t := by
          ext t; simp only [update_self]; ring
        rw [hfnB]
        simpa using (hasDerivAt_id (x i)).const_mul (2 / ε ^ 2)
      have hAB := hA.mul hB
      have hpd : partialDeriv 2 i (partialDeriv 2 i (χ ε)) x =
          (-deriv (deriv q46) (r2 x / ε ^ 2) * (2 * x i / ε ^ 2)) * (2 * x i / ε ^ 2) +
            (-deriv q46 (r2 x / ε ^ 2)) * (2 / ε ^ 2) := by
        rw [hfn]
        unfold partialDeriv
        have hfn_eq : (fun t : ℝ => -deriv q46 (r2 (update x i t) / ε ^ 2) *
            (2 * update x i t i / ε ^ 2)) =
            (fun t => -deriv q46 (r2 (update x i t) / ε ^ 2)) *
              (fun t => 2 * update x i t i / ε ^ 2) := rfl
        rw [hfn_eq]
        simpa [update_eq_self] using hAB.deriv
      have hxi2 : (2 * x i) ^ 2 ≤ 8 * ε ^ 2 := by
        have hsq : x i ^ 2 ≤ r2 x := by
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · exact le_add_of_nonneg_right (sq_nonneg _)
          · exact le_add_of_nonneg_left (sq_nonneg _)
        nlinarith [hann.2]
      rw [hpd]
      calc |(-deriv (deriv q46) (r2 x / ε ^ 2) * (2 * x i / ε ^ 2)) * (2 * x i / ε ^ 2) +
              (-deriv q46 (r2 x / ε ^ 2)) * (2 / ε ^ 2)|
          ≤ |(-deriv (deriv q46) (r2 x / ε ^ 2) * (2 * x i / ε ^ 2)) * (2 * x i / ε ^ 2)| +
              |(-deriv q46 (r2 x / ε ^ 2)) * (2 / ε ^ 2)| := abs_add_le _ _
        _ = |deriv (deriv q46) (r2 x / ε ^ 2)| * ((2 * x i) ^ 2 / ε ^ 4) +
              |deriv q46 (r2 x / ε ^ 2)| * (2 / ε ^ 2) := by
            have h1 : |(-deriv (deriv q46) (r2 x / ε ^ 2) * (2 * x i / ε ^ 2)) * (2 * x i / ε ^ 2)| =
                |deriv (deriv q46) (r2 x / ε ^ 2)| * ((2 * x i) ^ 2 / ε ^ 4) := by
              rw [show (-deriv (deriv q46) (r2 x / ε ^ 2) * (2 * x i / ε ^ 2)) * (2 * x i / ε ^ 2) =
                  (-deriv (deriv q46) (r2 x / ε ^ 2)) * ((2 * x i) ^ 2 / ε ^ 4) by ring,
                abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ (2 * x i) ^ 2 / ε ^ 4 by positivity)]
            have h2' : |(-deriv q46 (r2 x / ε ^ 2)) * (2 / ε ^ 2)| =
                |deriv q46 (r2 x / ε ^ 2)| * (2 / ε ^ 2) := by
              rw [abs_mul, abs_neg, abs_of_pos (show 0 < 2 / ε ^ 2 by positivity)]
            rw [h1, h2']
        _ ≤ M₂ * ((8 * ε ^ 2) / ε ^ 4) + M₁ * (2 / ε ^ 2) := by
            gcongr; exact q59
        _ = (8 * M₂ + 2 * M₁) / ε ^ 2 := by field_simp
    unfold laplacian
    calc |∑ i : Fin 2, partialDeriv 2 i (partialDeriv 2 i (χ ε)) x|
        ≤ ∑ i : Fin 2, |partialDeriv 2 i (partialDeriv 2 i (χ ε)) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 2, ((8 * M₂ + 2 * M₁) / ε ^ 2) := Finset.sum_le_sum fun i _ => hterm i
      _ = (16 * M₂ + 4 * M₁) / ε ^ 2 := by simp; ring
  · have hx : r2 x < ε ^ 2 ∨ 2 * ε ^ 2 < r2 x := by
      rw [not_and_or, not_le, not_le] at hann; exact hann
    rw [q62 hε hx, abs_zero]
    have hm1 := q58; have hm2 := q59
    positivity

/-! ## Part 4: Smoothness & PDE on Ω \ {0}, smooth cutoff PDE, and ε → 0⁺ limit -/

private lemma q65 {x : F2} (hr0 : 0 < r2 x) :
    ContDiffAt ℝ (⊤ : ℕ∞) L x := by
  unfold L
  exact (contDiffAt_const).mul ((q44.contDiffAt.of_le (by exact_mod_cast le_top)).log hr0.ne')

private lemma q66 {x : F2} (hr0 : 0 < r2 x) (hr1 : r2 x < 1 / 4) :
    ContDiffAt ℝ (⊤ : ℕ∞) u x := by
  have hL : 0 < L x := lt_trans (log_pos (by norm_num)) (q12 hr0 hr1)
  have hneq : r2 x * L x ≠ 0 := mul_ne_zero hr0.ne' hL.ne'
  have hs : IsOpen {y : F2 | 0 < r2 y} := isOpen_lt continuous_const q43
  have hev : u =ᶠ[𝓝 x] fun y => y 0 / (r2 y * L y) :=
    Filter.Eventually.mono (hs.mem_nhds hr0) fun y hy => if_neg hy.ne'
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact (((contDiff_apply ℝ ℝ 0).contDiffAt.of_le (by exact_mod_cast le_top)).div
    ((q44.contDiffAt.of_le (by exact_mod_cast le_top)).mul (q65 hr0)) hneq)

private lemma q67 {x : F2} (hr0 : 0 < r2 x) (hr1 : r2 x < 1 / 4) :
    ContDiffAt ℝ (⊤ : ℕ∞) v₁ x := by
  have hL : 0 < L x := lt_trans (log_pos (by norm_num)) (q12 hr0 hr1)
  have hneq : r2 x * L x ≠ 0 := mul_ne_zero hr0.ne' hL.ne'
  have hs : IsOpen {y : F2 | 0 < r2 y} := isOpen_lt continuous_const q43
  have hev : v₁ =ᶠ[𝓝 x] fun y => y 1 / (r2 y * L y) :=
    Filter.Eventually.mono (hs.mem_nhds hr0) fun y hy => if_neg hy.ne'
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact (((contDiff_apply ℝ ℝ 1).contDiffAt.of_le (by exact_mod_cast le_top)).div
    ((q44.contDiffAt.of_le (by exact_mod_cast le_top)).mul (q65 hr0)) hneq)

private lemma q68 (i : Fin 2) {x : F2} (hr0 : 0 < r2 x) :
    HasDerivAt (fun t : ℝ => L (update x i t)) (-x i / r2 x) (x i) := by
  have hr2_diff : Differentiable ℝ r2 := q44.differentiable (by simp)
  have hdr2 : HasDerivAt (fun t : ℝ => r2 (update x i t)) (2 * x i) (x i) := by
    have hd := q24 hr2_diff x i (x i)
    rw [update_eq_self, ← q25 hr2_diff i x, q45] at hd
    exact hd
  have hlog := hdr2.log (by simpa [update_eq_self] using hr0.ne')
  have hmul := hlog.const_mul (-(1 / 2 : ℝ))
  have hval : -(1 / 2 : ℝ) * (2 * x i / r2 (update x i (x i))) = -x i / r2 x := by
    rw [update_eq_self]; ring
  rw [hval] at hmul
  exact hmul

private lemma q69 (i : Fin 2) {x : F2} (hr0 : 0 < r2 x) :
    HasDerivAt (fun t : ℝ => r2 (update x i t) * L (update x i t))
      (x i * (2 * L x - 1)) (x i) := by
  have hr2_diff : Differentiable ℝ r2 := q44.differentiable (by simp)
  have hdr2 : HasDerivAt (fun t : ℝ => r2 (update x i t)) (2 * x i) (x i) := by
    have hd := q24 hr2_diff x i (x i)
    rw [update_eq_self, ← q25 hr2_diff i x, q45] at hd
    exact hd
  have hdL := q68 i hr0
  have hmul := hdr2.mul hdL
  have hval : 2 * x i * L (update x i (x i)) +
      r2 (update x i (x i)) * (-x i / r2 x) = x i * (2 * L x - 1) := by
    rw [update_eq_self]
    have : r2 x ≠ 0 := hr0.ne'
    field_simp; ring
  rw [hval] at hmul
  exact hmul

private lemma q70 {x : F2} (hr0 : 0 < r2 x) (hr1 : r2 x < 1 / 4) :
    partialDeriv 2 0 u x = ((x 1 ^ 2 - x 0 ^ 2) * L x + x 0 ^ 2) / (r2 x * L x) ^ 2 := by
  have hL : 0 < L x := lt_trans (log_pos (by norm_num)) (q12 hr0 hr1)
  have hneq : r2 x * L x ≠ 0 := mul_ne_zero hr0.ne' hL.ne'
  have hnum : HasDerivAt (fun t : ℝ => update x 0 t 0) 1 (x 0) := by
    have : (fun t : ℝ => update x 0 t 0) = fun t => t := by ext t; simp
    rw [this]; exact hasDerivAt_id' (x 0)
  have hden := q69 0 hr0
  have hdiv := hnum.div hden (by simpa [update_eq_self] using hneq)
  have hval : (1 * (r2 (update x 0 (x 0)) * L (update x 0 (x 0))) -
      update x 0 (x 0) 0 * (x 0 * (2 * L x - 1))) /
      (r2 (update x 0 (x 0)) * L (update x 0 (x 0))) ^ 2 =
      ((x 1 ^ 2 - x 0 ^ 2) * L x + x 0 ^ 2) / (r2 x * L x) ^ 2 := by
    rw [update_eq_self]
    unfold r2; ring
  rw [hval] at hdiv
  have hs : IsOpen {y : F2 | 0 < r2 y} := isOpen_lt continuous_const q43
  have hev : (fun t : ℝ => u (update x 0 t)) =ᶠ[𝓝 (x 0)]
      fun t => update x 0 t 0 / (r2 (update x 0 t) * L (update x 0 t)) := by
    have hcont : ContinuousAt (fun t : ℝ => update x 0 t) (x 0) :=
      (q23 x 0 (x 0)).continuousAt
    have hmem : (fun t : ℝ => update x 0 t) ⁻¹' {y : F2 | 0 < r2 y} ∈ 𝓝 (x 0) :=
      hcont.preimage_mem_nhds (by simpa only [update_eq_self] using hs.mem_nhds hr0)
    exact Filter.Eventually.mono hmem fun t (ht : 0 < r2 (update x 0 t)) => by
      simp [u, ht.ne']
  unfold partialDeriv
  rw [hev.deriv_eq]
  exact hdiv.deriv

private lemma q71 {x : F2} (hr0 : 0 < r2 x) (hr1 : r2 x < 1 / 4) :
    partialDeriv 2 1 u x = -(x 0 * x 1 * (2 * L x - 1)) / (r2 x * L x) ^ 2 := by
  have hL : 0 < L x := lt_trans (log_pos (by norm_num)) (q12 hr0 hr1)
  have hneq : r2 x * L x ≠ 0 := mul_ne_zero hr0.ne' hL.ne'
  have hnum : HasDerivAt (fun t : ℝ => update x 1 t 0) 0 (x 1) := by
    have : (fun t : ℝ => update x 1 t 0) = fun _ => x 0 := by ext t; simp
    rw [this]; exact hasDerivAt_const (x 1) (x 0)
  have hden := q69 1 hr0
  have hdiv := hnum.div hden (by simpa [update_eq_self] using hneq)
  have hval : (0 * (r2 (update x 1 (x 1)) * L (update x 1 (x 1))) -
      update x 1 (x 1) 0 * (x 1 * (2 * L x - 1))) /
      (r2 (update x 1 (x 1)) * L (update x 1 (x 1))) ^ 2 =
      -(x 0 * x 1 * (2 * L x - 1)) / (r2 x * L x) ^ 2 := by
    rw [update_eq_self]; ring
  rw [hval] at hdiv
  have hs : IsOpen {y : F2 | 0 < r2 y} := isOpen_lt continuous_const q43
  have hev : (fun t : ℝ => u (update x 1 t)) =ᶠ[𝓝 (x 1)]
      fun t => update x 1 t 0 / (r2 (update x 1 t) * L (update x 1 t)) := by
    have hcont : ContinuousAt (fun t : ℝ => update x 1 t) (x 1) :=
      (q23 x 1 (x 1)).continuousAt
    have hmem : (fun t : ℝ => update x 1 t) ⁻¹' {y : F2 | 0 < r2 y} ∈ 𝓝 (x 1) :=
      hcont.preimage_mem_nhds (by simpa only [update_eq_self] using hs.mem_nhds hr0)
    exact Filter.Eventually.mono hmem fun t (ht : 0 < r2 (update x 1 t)) => by
      simp [u, ht.ne']
  unfold partialDeriv
  rw [hev.deriv_eq]
  exact hdiv.deriv

private lemma q72 {x : F2} (hr0 : 0 < r2 x) (hr1 : r2 x < 1 / 4) :
    partialDeriv 2 0 v₁ x = -(x 0 * x 1 * (2 * L x - 1)) / (r2 x * L x) ^ 2 := by
  have hL : 0 < L x := lt_trans (log_pos (by norm_num)) (q12 hr0 hr1)
  have hneq : r2 x * L x ≠ 0 := mul_ne_zero hr0.ne' hL.ne'
  have hnum : HasDerivAt (fun t : ℝ => update x 0 t 1) 0 (x 0) := by
    have : (fun t : ℝ => update x 0 t 1) = fun _ => x 1 := by ext t; simp
    rw [this]; exact hasDerivAt_const (x 0) (x 1)
  have hden := q69 0 hr0
  have hdiv := hnum.div hden (by simpa [update_eq_self] using hneq)
  have hval : (0 * (r2 (update x 0 (x 0)) * L (update x 0 (x 0))) -
      update x 0 (x 0) 1 * (x 0 * (2 * L x - 1))) /
      (r2 (update x 0 (x 0)) * L (update x 0 (x 0))) ^ 2 =
      -(x 0 * x 1 * (2 * L x - 1)) / (r2 x * L x) ^ 2 := by
    rw [update_eq_self]; ring
  rw [hval] at hdiv
  have hs : IsOpen {y : F2 | 0 < r2 y} := isOpen_lt continuous_const q43
  have hev : (fun t : ℝ => v₁ (update x 0 t)) =ᶠ[𝓝 (x 0)]
      fun t => update x 0 t 1 / (r2 (update x 0 t) * L (update x 0 t)) := by
    have hcont : ContinuousAt (fun t : ℝ => update x 0 t) (x 0) :=
      (q23 x 0 (x 0)).continuousAt
    have hmem : (fun t : ℝ => update x 0 t) ⁻¹' {y : F2 | 0 < r2 y} ∈ 𝓝 (x 0) :=
      hcont.preimage_mem_nhds (by simpa only [update_eq_self] using hs.mem_nhds hr0)
    exact Filter.Eventually.mono hmem fun t (ht : 0 < r2 (update x 0 t)) => by
      simp [v₁, ht.ne']
  unfold partialDeriv
  rw [hev.deriv_eq]
  exact hdiv.deriv

private lemma q73 {x : F2} (hr0 : 0 < r2 x) (hr1 : r2 x < 1 / 4) :
    partialDeriv 2 1 v₁ x = ((x 0 ^ 2 - x 1 ^ 2) * L x + x 1 ^ 2) / (r2 x * L x) ^ 2 := by
  have hL : 0 < L x := lt_trans (log_pos (by norm_num)) (q12 hr0 hr1)
  have hneq : r2 x * L x ≠ 0 := mul_ne_zero hr0.ne' hL.ne'
  have hnum : HasDerivAt (fun t : ℝ => update x 1 t 1) 1 (x 1) := by
    have : (fun t : ℝ => update x 1 t 1) = fun t => t := by ext t; simp
    rw [this]; exact hasDerivAt_id' (x 1)
  have hden := q69 1 hr0
  have hdiv := hnum.div hden (by simpa [update_eq_self] using hneq)
  have hval : (1 * (r2 (update x 1 (x 1)) * L (update x 1 (x 1))) -
      update x 1 (x 1) 1 * (x 1 * (2 * L x - 1))) /
      (r2 (update x 1 (x 1)) * L (update x 1 (x 1))) ^ 2 =
      ((x 0 ^ 2 - x 1 ^ 2) * L x + x 1 ^ 2) / (r2 x * L x) ^ 2 := by
    rw [update_eq_self]
    unfold r2; ring
  rw [hval] at hdiv
  have hs : IsOpen {y : F2 | 0 < r2 y} := isOpen_lt continuous_const q43
  have hev : (fun t : ℝ => v₁ (update x 1 t)) =ᶠ[𝓝 (x 1)]
      fun t => update x 1 t 1 / (r2 (update x 1 t) * L (update x 1 t)) := by
    have hcont : ContinuousAt (fun t : ℝ => update x 1 t) (x 1) :=
      (q23 x 1 (x 1)).continuousAt
    have hmem : (fun t : ℝ => update x 1 t) ⁻¹' {y : F2 | 0 < r2 y} ∈ 𝓝 (x 1) :=
      hcont.preimage_mem_nhds (by simpa only [update_eq_self] using hs.mem_nhds hr0)
    exact Filter.Eventually.mono hmem fun t (ht : 0 < r2 (update x 1 t)) => by
      simp [v₁, ht.ne']
  unfold partialDeriv
  rw [hev.deriv_eq]
  exact hdiv.deriv

private lemma q74 {x : F2} (hr0 : 0 < r2 x) (hr1 : r2 x < 1 / 4) :
    partialDeriv 2 1 u x = partialDeriv 2 0 v₁ x ∧
      partialDeriv 2 0 u x + partialDeriv 2 1 v₁ x = f₀ x := by
  constructor
  · rw [q71 hr0 hr1, q72 hr0 hr1]
  · rw [q70 hr0 hr1, q73 hr0 hr1, f₀, if_neg hr0.ne']
    have hL : 0 < L x := lt_trans (log_pos (by norm_num)) (q12 hr0 hr1)
    have hr0ne : r2 x ≠ 0 := hr0.ne'
    have hLne : L x ≠ 0 := hL.ne'
    have hr2_def : x 0 ^ 2 + x 1 ^ 2 = r2 x := rfl
    calc ((x 1 ^ 2 - x 0 ^ 2) * L x + x 0 ^ 2) / (r2 x * L x) ^ 2 +
          ((x 0 ^ 2 - x 1 ^ 2) * L x + x 1 ^ 2) / (r2 x * L x) ^ 2
        = (x 0 ^ 2 + x 1 ^ 2) / (r2 x ^ 2 * L x ^ 2) := by ring
      _ = r2 x / (r2 x ^ 2 * L x ^ 2) := by rw [hr2_def]
      _ = 1 / (r2 x * L x ^ 2) := by field_simp

noncomputable def q75 (R : ℝ) (hR0 : 0 < R) (hR1 : R < 1 / 4) : ContDiffBump (0 : ℝ) :=
  ⟨R, (R + 1 / 4) / 2, hR0, by linarith⟩

noncomputable def q76 (R : ℝ) (hR0 : 0 < R) (hR1 : R < 1 / 4) (x : F2) : ℝ :=
  q75 R hR0 hR1 (r2 x)

private lemma q77 {R : ℝ} {hR0 : 0 < R} {hR1 : R < 1 / 4} {x : F2}
    (hx : r2 x ≤ R) : q76 R hR0 hR1 x = 1 := by
  unfold q76
  apply (q75 R hR0 hR1).one_of_mem_closedBall
  simp only [mem_closedBall, dist_zero_right, norm_eq_abs, abs_of_nonneg (q1 x)]
  exact hx

private lemma q78 {R : ℝ} {hR0 : 0 < R} {hR1 : R < 1 / 4} {x : F2}
    (hx : (R + 1 / 4) / 2 ≤ r2 x) : q76 R hR0 hR1 x = 0 := by
  unfold q76
  apply (q75 R hR0 hR1).zero_of_le_dist
  simp only [dist_zero_right, norm_eq_abs, abs_of_nonneg (q1 x)]
  exact hx

noncomputable def q79 (ε R : ℝ) (hR0 : 0 < R) (hR1 : R < 1 / 4) (x : F2) : ℝ :=
  χ (ε / 2) x * q76 R hR0 hR1 x * u x

noncomputable def q80 (ε R : ℝ) (hR0 : 0 < R) (hR1 : R < 1 / 4) (x : F2) : ℝ :=
  χ (ε / 2) x * q76 R hR0 hR1 x * v₁ x

private lemma q81 {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1 / 4) :
    ContDiff ℝ (⊤ : ℕ∞) (q76 R hR0 hR1) :=
  ((q75 R hR0 hR1).contDiff (n := (⊤ : ℕ∞))).comp (q44.of_le (by exact_mod_cast le_top))

private lemma q82 {ε R : ℝ} (hε : 0 < ε) (hR0 : 0 < R) (hR1 : R < 1 / 4) :
    ContDiff ℝ (⊤ : ℕ∞) (q79 ε R hR0 hR1) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h1 : r2 x < (ε / 2) ^ 2
  · have hs : IsOpen {y : F2 | r2 y < (ε / 2) ^ 2} := isOpen_lt q43 continuous_const
    have hev : q79 ε R hR0 hR1 =ᶠ[𝓝 x] 0 :=
      Filter.Eventually.mono (hs.mem_nhds h1) fun y hy => by
        simp [q79, q51 (by positivity : 0 < ε / 2) hy.le]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · by_cases h2 : (R + 1 / 4) / 2 < r2 x
    · have hs : IsOpen {y : F2 | (R + 1 / 4) / 2 < r2 y} :=
        isOpen_lt continuous_const q43
      have hev : q79 ε R hR0 hR1 =ᶠ[𝓝 x] 0 :=
        Filter.Eventually.mono (hs.mem_nhds h2) fun y hy => by simp [q79, q78 hy.le]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hr0 : 0 < r2 x := lt_of_lt_of_le (by positivity) (not_lt.mp h1)
      have hr1 : r2 x < 1 / 4 := lt_of_le_of_lt (not_lt.mp h2) (by linarith)
      exact (((q47 (ε / 2)).contDiffAt.mul (q81 hR0 hR1).contDiffAt).mul
        (q66 hr0 hr1))

private lemma q83 {ε R : ℝ} (hε : 0 < ε) (hR0 : 0 < R) (hR1 : R < 1 / 4) :
    ContDiff ℝ (⊤ : ℕ∞) (q80 ε R hR0 hR1) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h1 : r2 x < (ε / 2) ^ 2
  · have hs : IsOpen {y : F2 | r2 y < (ε / 2) ^ 2} := isOpen_lt q43 continuous_const
    have hev : q80 ε R hR0 hR1 =ᶠ[𝓝 x] 0 :=
      Filter.Eventually.mono (hs.mem_nhds h1) fun y hy => by
        simp [q80, q51 (by positivity : 0 < ε / 2) hy.le]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · by_cases h2 : (R + 1 / 4) / 2 < r2 x
    · have hs : IsOpen {y : F2 | (R + 1 / 4) / 2 < r2 y} :=
        isOpen_lt continuous_const q43
      have hev : q80 ε R hR0 hR1 =ᶠ[𝓝 x] 0 :=
        Filter.Eventually.mono (hs.mem_nhds h2) fun y hy => by simp [q80, q78 hy.le]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hr0 : 0 < r2 x := lt_of_lt_of_le (by positivity) (not_lt.mp h1)
      have hr1 : r2 x < 1 / 4 := lt_of_le_of_lt (not_lt.mp h2) (by linarith)
      exact (((q47 (ε / 2)).contDiffAt.mul (q81 hR0 hR1).contDiffAt).mul
        (q67 hr0 hr1))

private lemma q84 {ε R : ℝ} (hε : 0 < ε) {hR0 : 0 < R} {hR1 : R < 1 / 4} :
    let S : Set (F2) := {y | ε ^ 2 / 2 < r2 y ∧ r2 y < R}
    IsOpen S ∧ ∀ y ∈ S, q79 ε R hR0 hR1 y = u y ∧ q80 ε R hR0 hR1 y = v₁ y := by
  refine ⟨(isOpen_lt continuous_const q43).inter (isOpen_lt q43 continuous_const),
    fun y hy => ?_⟩
  have hχ : χ (ε / 2) y = 1 := q52 (by positivity) (by linarith [hy.1])
  have hη : q76 R hR0 hR1 y = 1 := q77 hy.2.le
  simp [q79, q80, hχ, hη]

private lemma q85 {n : ℕ} (φ : (Fin n → ℝ) → ℝ) (i : Fin n) :
    tsupport (partialDeriv n i φ) ⊆ tsupport φ := by
  refine closure_minimal (fun y (hy : partialDeriv n i φ y ≠ 0) => ?_) isClosed_closure
  by_contra hny
  exact hy (q33 i hny)

lemma q86 {ε R : ℝ} (hε : 0 < ε) {hR0 : 0 < R} {hR1 : R < 1 / 4}
    {ψ : (F2) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hsψ : HasCompactSupport ψ)
    (hsupp : ∀ x ∈ tsupport ψ, ε ^ 2 ≤ r2 x ∧ r2 x < R) :
    (∫ x in Ω, u x * laplacian 2 ψ x) =
      - ∑ i : Fin 2, ∫ x in Ω, f i x * partialDeriv 2 i ψ x := by
  classical
  let uc := q79 ε R hR0 hR1
  let vc := q80 ε R hR0 hR1
  have hle_top : ∀ k : ℕ, ((k : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun k => by
    exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
  have huc : ContDiff ℝ 1 uc := (q82 hε hR0 hR1).of_le (hle_top 1)
  have hvc : ContDiff ℝ 1 vc := (q83 hε hR0 hR1).of_le (hle_top 1)
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (hle_top 2)
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (hle_top 1)
  have hdψ0 : ContDiff ℝ 1 (partialDeriv 2 0 ψ) := q27 (m := 1) hψ2 0
  have hdψ1 : ContDiff ℝ 1 (partialDeriv 2 1 ψ) := q27 (m := 1) hψ2 1
  have hs0 : HasCompactSupport (partialDeriv 2 0 ψ) := q39 hsψ 0
  have hs1 : HasCompactSupport (partialDeriv 2 1 ψ) := q39 hsψ 1
  obtain ⟨hS_open, hS_eq⟩ := q84 hε (hR0 := hR0) (hR1 := hR1)
  have ht_in_S : ∀ x ∈ tsupport ψ, x ∈ {y : F2 | ε ^ 2 / 2 < r2 y ∧ r2 y < R} := by
    intro x hx
    exact ⟨by nlinarith [(hsupp x hx).1], (hsupp x hx).2⟩
  have h_eq_L : ∀ x, Ω.indicator (fun x => u x * laplacian 2 ψ x) x = uc x * laplacian 2 ψ x := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · have hxS := ht_in_S x hx
      have hxΩ : x ∈ Ω := show r2 x < (1 / 2 : ℝ) ^ 2 by linarith [hxS.2, hR1]
      rw [indicator_of_mem hxΩ]
      dsimp only [uc]
      rw [(hS_eq x hxS).1]
    · have h0 : partialDeriv 2 0 (partialDeriv 2 0 ψ) x = 0 :=
        q33 0 fun hm =>
          hx (q85 ψ 0 hm)
      have h1 : partialDeriv 2 1 (partialDeriv 2 1 ψ) x = 0 :=
        q33 1 fun hm =>
          hx (q85 ψ 1 hm)
      have hL0 : laplacian 2 ψ x = 0 := by simp [laplacian, Fin.sum_univ_two, h0, h1]
      rw [indicator_apply]
      split_ifs <;> simp [hL0]
  have h_eq_R : ∀ x, Ω.indicator (fun x => f₀ x * partialDeriv 2 0 ψ x) x =
      (partialDeriv 2 0 uc x + partialDeriv 2 1 vc x) * partialDeriv 2 0 ψ x := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · have hxS := ht_in_S x hx
      have hxΩ : x ∈ Ω := show r2 x < (1 / 2 : ℝ) ^ 2 by linarith [hxS.2, hR1]
      have hr0 : 0 < r2 x := lt_trans (by positivity) hxS.1
      have hr1 : r2 x < 1 / 4 := lt_trans hxS.2 hR1
      have hpde := (q74 hr0 hr1).2
      have hdu : partialDeriv 2 0 uc x = partialDeriv 2 0 u x :=
        q32 hS_open (fun y hy => (hS_eq y hy).1) 0 hxS
      have hdv : partialDeriv 2 1 vc x = partialDeriv 2 1 v₁ x :=
        q32 hS_open (fun y hy => (hS_eq y hy).2) 1 hxS
      rw [indicator_of_mem hxΩ, hdu, hdv, hpde]
    · have h0 : partialDeriv 2 0 ψ x = 0 := q33 0 hx
      rw [indicator_apply]
      split_ifs <;> simp [h0]
  have h_du1_dv0 : ∀ x, partialDeriv 2 1 uc x * partialDeriv 2 1 ψ x =
      partialDeriv 2 0 vc x * partialDeriv 2 1 ψ x := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · have hxS := ht_in_S x hx
      have hr0 : 0 < r2 x := lt_trans (by positivity) hxS.1
      have hr1 : r2 x < 1 / 4 := lt_trans hxS.2 hR1
      have hdu : partialDeriv 2 1 uc x = partialDeriv 2 1 u x :=
        q32 hS_open (fun y hy => (hS_eq y hy).1) 1 hxS
      have hdv : partialDeriv 2 0 vc x = partialDeriv 2 0 v₁ x :=
        q32 hS_open (fun y hy => (hS_eq y hy).2) 0 hxS
      rw [hdu, hdv, (q74 hr0 hr1).1]
    · simp [q33 1 hx]
  have hL_rew : (∫ x in Ω, u x * laplacian 2 ψ x) = ∫ x, uc x * laplacian 2 ψ x := by
    rw [← integral_indicator q7.measurableSet]
    exact integral_congr_ae (ae_of_all _ h_eq_L)
  have hR_rew : (∑ i : Fin 2, ∫ x in Ω, f i x * partialDeriv 2 i ψ x) =
      ∫ x, (partialDeriv 2 0 uc x + partialDeriv 2 1 vc x) * partialDeriv 2 0 ψ x := by
    rw [Fin.sum_univ_two]
    have h0 : ∫ x in Ω, f 0 x * partialDeriv 2 0 ψ x =
        ∫ x in Ω, f₀ x * partialDeriv 2 0 ψ x := by simp [f]
    have h1 : ∫ x in Ω, f 1 x * partialDeriv 2 1 ψ x = 0 := by simp [f]
    rw [h0, h1, add_zero, ← integral_indicator q7.measurableSet]
    exact integral_congr_ae (ae_of_all _ h_eq_R)
  rw [hL_rew, hR_rew]
  have hint0 : Integrable (fun x => uc x * partialDeriv 2 0 (partialDeriv 2 0 ψ) x) :=
    (huc.continuous.mul (q26 hdψ0 0)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (q39 hs0 0))
  have hint1 : Integrable (fun x => uc x * partialDeriv 2 1 (partialDeriv 2 1 ψ) x) :=
    (huc.continuous.mul (q26 hdψ1 1)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (q39 hs1 1))
  have hint_du0 : Integrable (fun x => partialDeriv 2 0 uc x * partialDeriv 2 0 ψ x) :=
    ((q26 huc 0).mul (q26 hψ1 0)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left hs0)
  have hint_dv1 : Integrable (fun x => partialDeriv 2 1 vc x * partialDeriv 2 0 ψ x) :=
    ((q26 hvc 1).mul (q26 hψ1 0)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left hs0)
  have hsplit_L : (∫ x, uc x * laplacian 2 ψ x) =
      (∫ x, uc x * partialDeriv 2 0 (partialDeriv 2 0 ψ) x) +
        (∫ x, uc x * partialDeriv 2 1 (partialDeriv 2 1 ψ) x) := by
    have hfun : (fun x => uc x * laplacian 2 ψ x) =
        (fun x => uc x * partialDeriv 2 0 (partialDeriv 2 0 ψ) x +
          uc x * partialDeriv 2 1 (partialDeriv 2 1 ψ) x) := by
      ext x; simp [laplacian, Fin.sum_univ_two, mul_add]
    rw [hfun]
    exact integral_add hint0 hint1
  have hsplit_R : (∫ x, (partialDeriv 2 0 uc x + partialDeriv 2 1 vc x) * partialDeriv 2 0 ψ x) =
      (∫ x, partialDeriv 2 0 uc x * partialDeriv 2 0 ψ x) +
        (∫ x, partialDeriv 2 1 vc x * partialDeriv 2 0 ψ x) := by
    have hfun : (fun x => (partialDeriv 2 0 uc x + partialDeriv 2 1 vc x) * partialDeriv 2 0 ψ x) =
        (fun x => partialDeriv 2 0 uc x * partialDeriv 2 0 ψ x +
          partialDeriv 2 1 vc x * partialDeriv 2 0 ψ x) := by
      ext x; ring
    rw [hfun]
    exact integral_add hint_du0 hint_dv1
  rw [hsplit_L, hsplit_R]
  have hibp0 := q42 0 huc hdψ0 hs0
  have hibp1 := q42 1 huc hdψ1 hs1
  have hibp2 := q42 0 hvc hdψ1 hs1
  have hibp3 := q42 1 hvc hdψ0 hs0
  have hclairaut : (∫ x, vc x * partialDeriv 2 0 (partialDeriv 2 1 ψ) x) =
      ∫ x, vc x * partialDeriv 2 1 (partialDeriv 2 0 ψ) x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [q28 hψ2 0 1 x]
  have heq_swap : (∫ x, partialDeriv 2 1 uc x * partialDeriv 2 1 ψ x) =
      ∫ x, partialDeriv 2 0 vc x * partialDeriv 2 1 ψ x :=
    integral_congr_ae (ae_of_all _ h_du1_dv0)
  linarith

/-! ## Part 5: Passage to the limit ε → 0⁺ for any φ ∈ C_c^∞(Ω) -/

private lemma q87 {H : (F2) → ℝ} (hH : ∀ x, H (-x) = -H x) :
    ∫ x in Ω, H x = 0 := by
  have hmp : MeasurePreserving Neg.neg (volume : Measure (F2)) volume :=
    measurePreserving_neg volume
  have hind : ∀ x, Ω.indicator H (-x) = -Ω.indicator H x := by
    intro x
    by_cases hx : x ∈ Ω
    · have hnx : -x ∈ Ω := by simpa [Ω, q2] using hx
      rw [indicator_of_mem hnx, indicator_of_mem hx, hH x]
    · have hnx : -x ∉ Ω := by simpa [Ω, q2] using hx
      rw [indicator_of_notMem hnx, indicator_of_notMem hx, neg_zero]
  have heq : (∫ x in Ω, H x) = - ∫ x in Ω, H x := by
    rw [← integral_indicator q7.measurableSet]
    calc ∫ x, Ω.indicator H x
        = ∫ x, Ω.indicator H (-x) := (integral_neg_eq_self (Ω.indicator H) volume).symm
      _ = ∫ x, -Ω.indicator H x := integral_congr_ae (ae_of_all _ hind)
      _ = - ∫ x, Ω.indicator H x := integral_neg _
  linarith

private def ann (ε : ℝ) : Set (F2) := {x | ε ^ 2 ≤ r2 x ∧ r2 x ≤ 2 * ε ^ 2}

private lemma q88 (ε : ℝ) : MeasurableSet (ann ε) :=
  (measurableSet_le measurable_const q8).inter
    (measurableSet_le q8 measurable_const)

private lemma q89 {ε : ℝ} (hε : 0 ≤ ε) :
    volume (ann ε) ≤ ENNReal.ofReal (16 * ε ^ 2) := by
  have hsub : ann ε ⊆ pi univ (fun _ : Fin 2 => Icc (-(2 * ε)) (2 * ε)) := by
    intro x hx i _
    have hsq : x i ^ 2 ≤ r2 x := by
      fin_cases i
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    have hlt : x i ^ 2 ≤ (2 * ε) ^ 2 := by nlinarith [hx.2, sq_nonneg ε]
    rw [← sq_abs (x i)] at hlt
    exact abs_le.mp (by nlinarith [abs_nonneg (x i)])
  calc volume (ann ε)
      ≤ volume (pi univ (fun _ : Fin 2 => Icc (-(2 * ε)) (2 * ε))) :=
        measure_mono hsub
    _ = ∏ _ : Fin 2, volume (Icc (-(2 * ε)) (2 * ε)) := by
        change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) _ = _
        rw [Measure.pi_pi]
    _ = (ENNReal.ofReal (4 * ε)) ^ 2 := by
        simp only [volume_Icc, Fin.prod_univ_two, ← sq]
        congr 1; ring_nf
    _ = ENNReal.ofReal ((4 * ε) ^ 2) := by
        rw [← ENNReal.ofReal_pow (by positivity)]
    _ = ENNReal.ofReal (16 * ε ^ 2) := by congr 1; ring

private lemma q90 {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    {H : (F2) → ℝ} (hHint : IntegrableOn H Ω)
    (hzero : ∀ x ∈ Ω, x ∉ ann ε → H x = 0)
    (hbound : ∀ x ∈ Ω, x ∈ ann ε → |H x| ≤ C) :
    |∫ x in Ω, H x| ≤ 16 * ε ^ 2 * C := by
  classical
  have hnorm : IntegrableOn (fun x => ‖H x‖) Ω := Integrable.norm hHint
  have hint_ind : Integrable (Ω.indicator (fun x => ‖H x‖)) :=
    hnorm.integrable_indicator q7.measurableSet
  have hfin_ann : volume (ann ε) < ⊤ := lt_of_le_of_lt (q89 hε) ENNReal.ofReal_lt_top
  have hint_const : Integrable ((ann ε).indicator (fun _ : F2 => C)) :=
    (integrableOn_const hfin_ann.ne).integrable_indicator (q88 ε)
  have hpt : ∀ x, Ω.indicator (fun y => ‖H y‖) x ≤ (ann ε).indicator (fun _ => C) x := by
    intro x
    by_cases hxΩ : x ∈ Ω
    · rw [indicator_of_mem hxΩ]
      by_cases hxA : x ∈ ann ε
      · rw [indicator_of_mem hxA, norm_eq_abs]
        exact hbound x hxΩ hxA
      · rw [indicator_of_notMem hxA, hzero x hxΩ hxA, norm_zero]
    · rw [indicator_of_notMem hxΩ, indicator_apply]
      split_ifs <;> linarith
  have hvol_real : (volume.real (ann ε)) ≤ 16 * ε ^ 2 := by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (q89 hε)
  calc |∫ x in Ω, H x|
      = ‖∫ x in Ω, H x‖ := (norm_eq_abs _).symm
    _ ≤ ∫ x in Ω, ‖H x‖ := norm_integral_le_integral_norm _
    _ = ∫ x, Ω.indicator (fun y => ‖H y‖) x := (integral_indicator q7.measurableSet).symm
    _ ≤ ∫ x, (ann ε).indicator (fun _ => C) x := integral_mono hint_ind hint_const hpt
    _ = ∫ x in ann ε, C := integral_indicator (q88 ε)
    _ = volume.real (ann ε) * C := by simp [smul_eq_mul]
    _ ≤ (16 * ε ^ 2) * C := by gcongr

private lemma q91 {ε : ℝ} (hε : 0 ≤ ε) {x : F2} (hx : x ∈ ann ε) :
    ‖x‖ ≤ 2 * ε := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hsq : x i ^ 2 ≤ r2 x := by
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have hlt : x i ^ 2 ≤ (2 * ε) ^ 2 := by nlinarith [hx.2, sq_nonneg ε]
  rw [norm_eq_abs, ← sq_abs (x i)] at *
  nlinarith [abs_nonneg (x i)]

private lemma q92 {N : ℕ} {x : F2}
    (hx : x ∈ ann ((1 : ℝ) / (N + 8))) :
    (1 / 2 : ℝ) * log (N + 8) ≤ L x := by
  have hN : (8 : ℝ) ≤ (N + 8 : ℝ) := by exact_mod_cast Nat.le_add_left 8 N
  have hε : 0 < (1 : ℝ) / (N + 8) := by positivity
  have hr0 : 0 < r2 x := lt_of_lt_of_le (sq_pos_of_pos hε) hx.1
  have hlog : log (r2 x) ≤ log (2 * ((1 : ℝ) / (N + 8)) ^ 2) :=
    log_le_log hr0 hx.2
  have hcalc : log (2 * ((1 : ℝ) / (N + 8)) ^ 2) =
      log 2 - 2 * log (N + 8) := by
    rw [log_mul (by norm_num) (by positivity), log_pow, log_div (by norm_num) (by positivity),
      log_one, zero_sub]
    push_cast; ring
  have hlog2 : log 2 ≤ log (N + 8) := log_le_log (by norm_num) (by linarith)
  unfold L
  rw [hcalc] at hlog
  linarith

private lemma q93 {n : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i : Fin n) : Continuous (partialDeriv n i φ) :=
  q26 (hφ.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) i

private lemma q94 {n : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : Continuous (laplacian n φ) := by
  unfold laplacian
  refine continuous_finsetSum _ fun i _ => ?_
  have h2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  exact q26 (q27 (m := 1) h2 i) i

private lemma q95 {φ : (F2) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsφ : HasCompactSupport φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |φ x - φ 0| ≤ K * ‖x‖ := by
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hcf : Continuous (fun x => ‖fderiv ℝ φ x‖₊) := (h1.continuous_fderiv (by simp)).nnnorm
  obtain ⟨K0, hK0⟩ : ∃ K0 : NNReal, ∀ x, ‖fderiv ℝ φ x‖₊ ≤ K0 := by
    by_cases hne : (tsupport φ).Nonempty
    · obtain ⟨x₀, _, hx₀_max⟩ := hsφ.isCompact.exists_isMaxOn hne hcf.continuousOn
      refine ⟨‖fderiv ℝ φ x₀‖₊, fun x => ?_⟩
      by_cases hx : x ∈ tsupport φ
      · exact hx₀_max hx
      · have hev : φ =ᶠ[𝓝 x] (0 : (F2) → ℝ) :=
          Filter.Eventually.mono (isClosed_closure.isOpen_compl.mem_nhds hx)
            fun y hy => image_eq_zero_of_notMem_tsupport hy
        have hf0 : fderiv ℝ φ x = 0 := by simp [hev.fderiv_eq]
        rw [hf0, nnnorm_zero]
        exact bot_le
    · refine ⟨0, fun x => ?_⟩
      have hx : x ∉ tsupport φ := fun hm => hne ⟨x, hm⟩
      have hev : φ =ᶠ[𝓝 x] (0 : (F2) → ℝ) :=
        Filter.Eventually.mono (isClosed_closure.isOpen_compl.mem_nhds hx)
          fun y hy => image_eq_zero_of_notMem_tsupport hy
      have hf0 : fderiv ℝ φ x = 0 := by simp [hev.fderiv_eq]
      rw [hf0, nnnorm_zero]
  have hlip := lipschitzWith_of_nnnorm_fderiv_le (h1.differentiable (by simp)) hK0
  refine ⟨(K0 : ℝ), K0.coe_nonneg, fun x => ?_⟩
  simpa [dist_eq, dist_zero_right] using hlip.dist_le_mul x 0

private lemma q96 {H : (F2) → ℝ}
    (hHc : Continuous H) (hHcs : HasCompactSupport H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |H x| ≤ B := by
  by_cases hne : (tsupport H).Nonempty
  · obtain ⟨x₀, _, hx₀_max⟩ := hHcs.isCompact.exists_isMaxOn hne (continuous_abs.comp hHc).continuousOn
    refine ⟨|H x₀|, abs_nonneg _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport H
    · exact hx₀_max hx
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact abs_nonneg _
  · refine ⟨0, le_rfl, fun x => ?_⟩
    have hx : x ∉ tsupport H := fun hm => hne ⟨x, hm⟩
    rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]

private lemma q97 {G H : (F2) → ℝ}
    (hG : IntegrableOn G Ω) (hHc : Continuous H) (hHcs : HasCompactSupport H) :
    IntegrableOn (fun x => G x * H x) Ω := by
  obtain ⟨B, _, hB⟩ := q96 hHc hHcs
  have hmul : IntegrableOn (fun x => H x * G x) Ω :=
    hG.bdd_mul (hHc.aestronglyMeasurable.mono_measure restrict_le_self)
      (Filter.Eventually.of_forall fun x => by simpa [norm_eq_abs] using hB x)
  simpa only [mul_comm] using hmul

lemma q98 (φ : (F2) → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsφ : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) :
    (∫ x in Ω, u x * laplacian 2 φ x) =
      - ∑ i : Fin 2, ∫ x in Ω, f i x * partialDeriv 2 i φ x := by
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨x₀, hx₀, hR0_max⟩ := hsφ.isCompact.exists_isMaxOn hne q43.continuousOn
    have hR0_lt : r2 x₀ < 1 / 4 := by
      have h := hsupp hx₀
      simp only [Ω, mem_ofPred_eq] at h
      norm_num at h
      exact h
    let R : ℝ := (r2 x₀ + 1 / 4) / 2
    have hR0 : 0 < R := by dsimp [R]; linarith [q1 x₀]
    have hR1 : R < 1 / 4 := by dsimp [R]; linarith
    have hφ_lt_R : ∀ x ∈ tsupport φ, r2 x < R := fun x hx => by
      have hle : r2 x ≤ r2 x₀ := hR0_max hx
      dsimp [R]; linarith [hle, hR0_lt]
    let ε : ℕ → ℝ := fun N => (1 : ℝ) / (N + 8)
    let ψ : ℕ → (F2) → ℝ := fun N x => χ (ε N) x * φ x
    have hε_pos : ∀ N : ℕ, 0 < ε N := fun N => by simp [ε]; positivity
    have hε_le : ∀ N : ℕ, ε N ≤ 1 / 8 := fun N => by
      dsimp [ε]; rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    have hψ_smooth : ∀ N : ℕ, ContDiff ℝ (⊤ : ℕ∞) (ψ N) := fun N =>
      (q47 (ε N)).mul hφ
    have hψ_cs : ∀ N : ℕ, HasCompactSupport (ψ N) := fun N => hsφ.mul_left
    have hψ_supp : ∀ N : ℕ, ∀ x ∈ tsupport (ψ N), ε N ^ 2 ≤ r2 x ∧ r2 x < R := by
      intro N x hx
      have hxφ : x ∈ tsupport φ := by
        refine closure_minimal (fun y (hy : χ (ε N) y * φ y ≠ 0) => ?_) isClosed_closure hx
        by_contra hny
        simp [image_eq_zero_of_notMem_tsupport hny] at hy
      refine ⟨?_, hφ_lt_R x hxφ⟩
      by_contra hlt
      rw [not_le] at hlt
      have hs : IsOpen {y : F2 | r2 y < ε N ^ 2} := isOpen_lt q43 continuous_const
      have hnot : x ∉ tsupport (ψ N) := by
        intro hm
        have hsub : tsupport (ψ N) ⊆ {y : F2 | r2 y < ε N ^ 2}ᶜ :=
          closure_minimal (fun y hy => by
            intro hmem
            simp [ψ, q51 (hε_pos N) hmem.le] at hy)
            hs.isClosed_compl
        exact hsub hm hlt
      exact hnot hx
    have hpde_N : ∀ N : ℕ, (∫ x in Ω, u x * laplacian 2 (ψ N) x) =
        - ∑ i : Fin 2, ∫ x in Ω, f i x * partialDeriv 2 i (ψ N) x :=
      fun N => q86 (hε_pos N) (hR0 := hR0) (hR1 := hR1)
        (hψ_smooth N) (hψ_cs N) (hψ_supp N)
    -- Expand LHS and RHS for ψ N
    have hχ_1 : ∀ N : ℕ, ContDiff ℝ 1 (χ (ε N)) := fun N =>
      (q47 (ε N)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hχ_2 : ∀ N : ℕ, ContDiff ℝ 2 (χ (ε N)) := fun N =>
      (q47 (ε N)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hφ_1 : ContDiff ℝ 1 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
    have hφ_2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
    have hχ_diff : ∀ N : ℕ, Differentiable ℝ (χ (ε N)) := fun N =>
      (hχ_1 N).differentiable (by simp)
    have hφ_diff : Differentiable ℝ φ := hφ_1.differentiable (by simp)
    have hdχ_diff : ∀ N : ℕ, ∀ i : Fin 2, Differentiable ℝ (partialDeriv 2 i (χ (ε N))) := fun N i =>
      (q27 (m := 1) (hχ_2 N) i).differentiable (by simp)
    have hdφ_diff : ∀ i : Fin 2, Differentiable ℝ (partialDeriv 2 i φ) := fun i =>
      (q27 (m := 1) hφ_2 i).differentiable (by simp)
    have hpd_ψ : ∀ N : ℕ, ∀ i : Fin 2, ∀ x,
        partialDeriv 2 i (ψ N) x =
          partialDeriv 2 i (χ (ε N)) x * φ x + χ (ε N) x * partialDeriv 2 i φ x :=
      fun N i x => q31 (hχ_diff N) hφ_diff i x
    have hlap_ψ : ∀ N : ℕ, ∀ x,
        laplacian 2 (ψ N) x =
          laplacian 2 (χ (ε N)) x * φ x +
            2 * partialDeriv 2 0 (χ (ε N)) x * partialDeriv 2 0 φ x +
            2 * partialDeriv 2 1 (χ (ε N)) x * partialDeriv 2 1 φ x +
            χ (ε N) x * laplacian 2 φ x := by
      intro N x
      unfold laplacian
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      have hd0 : partialDeriv 2 0 (ψ N) =
          fun y => partialDeriv 2 0 (χ (ε N)) y * φ y + χ (ε N) y * partialDeriv 2 0 φ y :=
        funext (hpd_ψ N 0)
      have hd1 : partialDeriv 2 1 (ψ N) =
          fun y => partialDeriv 2 1 (χ (ε N)) y * φ y + χ (ε N) y * partialDeriv 2 1 φ y :=
        funext (hpd_ψ N 1)
      have ha0 := q29
        (F := fun y => partialDeriv 2 0 (χ (ε N)) y * φ y)
        (G := fun y => χ (ε N) y * partialDeriv 2 0 φ y)
        ((hdχ_diff N 0).mul hφ_diff) ((hχ_diff N).mul (hdφ_diff 0)) 0 x
      have ha1 := q29
        (F := fun y => partialDeriv 2 1 (χ (ε N)) y * φ y)
        (G := fun y => χ (ε N) y * partialDeriv 2 1 φ y)
        ((hdχ_diff N 1).mul hφ_diff) ((hχ_diff N).mul (hdφ_diff 1)) 1 x
      rw [hd0, hd1, ha0, ha1,
        q31 (hdχ_diff N 0) hφ_diff 0 x,
        q31 (hχ_diff N) (hdφ_diff 0) 0 x,
        q31 (hdχ_diff N 1) hφ_diff 1 x,
        q31 (hχ_diff N) (hdφ_diff 1) 1 x]
      simp [Fin.sum_univ_two]
      ring
    -- Integrability helpers
    have hcs_dφ : ∀ i : Fin 2, HasCompactSupport (partialDeriv 2 i φ) :=
      fun i => q39 hsφ i
    have hcs_lapφ : HasCompactSupport (laplacian 2 φ) := by
      refine HasCompactSupport.of_support_subset_isCompact hsφ ?_
      intro x hx
      by_contra hnx
      have h0 : partialDeriv 2 0 (partialDeriv 2 0 φ) x = 0 :=
        q33 0 fun hm => hnx (q85 φ 0 hm)
      have h1 : partialDeriv 2 1 (partialDeriv 2 1 φ) x = 0 :=
        q33 1 fun hm => hnx (q85 φ 1 hm)
      exact hx (by simp [laplacian, Fin.sum_univ_two, h0, h1])
    have hc_lapφ : Continuous (laplacian 2 φ) := q94 hφ
    have hc_dφ : ∀ i : Fin 2, Continuous (partialDeriv 2 i φ) :=
      fun i => q93 hφ i
    have hc_dχ : ∀ N i, Continuous (partialDeriv 2 i (χ (ε N))) :=
      fun N i => q93 (q47 (ε N)) i
    have hc_lapχ : ∀ N, Continuous (laplacian 2 (χ (ε N))) :=
      fun N => q94 (q47 (ε N))
    -- Dominated convergence for main terms
    have hlim_L_main : Tendsto
        (fun N : ℕ => ∫ x in Ω, u x * (χ (ε N) x * laplacian 2 φ x)) atTop
        (𝓝 (∫ x in Ω, u x * laplacian 2 φ x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖u x * laplacian 2 φ x‖)
        (fun N => (q97 q21
          ((q47 (ε N)).continuous.mul hc_lapφ) (hcs_lapφ.mul_left)).aestronglyMeasurable)
        (q97 q21 hc_lapφ hcs_lapφ).norm
        ?_ ?_
      · intro N
        filter_upwards with x
        have hχabs : |χ (ε N) x| ≤ 1 := abs_le.mpr ⟨by linarith [q48 (ε N) x], q49 (ε N) x⟩
        rw [norm_eq_abs, norm_eq_abs, abs_mul, abs_mul, abs_mul]
        calc |u x| * (|χ (ε N) x| * |laplacian 2 φ x|)
            ≤ |u x| * (1 * |laplacian 2 φ x|) := by gcongr
          _ = |u x| * |laplacian 2 φ x| := by rw [one_mul]
      · have hne0 : ∀ᵐ x ∂(volume.restrict Ω), x ≠ (0 : F2) := by
          rw [ae_iff]
          have : {x : F2 | ¬x ≠ 0} = {(0 : F2)} := by ext x; simp
          rw [this]
          exact le_antisymm (le_trans (restrict_apply_le _ _) (by simp)) bot_le
        filter_upwards [hne0] with x hx0
        have hr0 : 0 < r2 x := lt_of_le_of_ne (q1 x) (Ne.symm ((q6 x).not.mpr hx0))
        have htend_ε : Tendsto (fun N : ℕ => 2 * ε N ^ 2) atTop (𝓝 0) := by
          have h1 : Tendsto ε atTop (𝓝 0) := by
            have hadd : Tendsto (fun N : ℕ => (N : ℝ) + 8) atTop atTop :=
              tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
            have hinv : Tendsto (fun N : ℕ => ((N : ℝ) + 8)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp hadd
            simpa only [ε, one_div] using hinv
          simpa using (tendsto_const_nhds.mul (h1.pow 2))
        have hev : ∀ᶠ N in atTop, 2 * ε N ^ 2 ≤ r2 x :=
          (htend_ε.eventually (gt_mem_nhds hr0)).mono fun N h => h.le
        refine tendsto_const_nhds.congr' (hev.mono fun N hN => ?_)
        dsimp only
        rw [q52 (hε_pos N) hN, one_mul]
    have hlim_R_main : Tendsto
        (fun N : ℕ => ∫ x in Ω, f₀ x * (χ (ε N) x * partialDeriv 2 0 φ x)) atTop
        (𝓝 (∫ x in Ω, f₀ x * partialDeriv 2 0 φ x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖f₀ x * partialDeriv 2 0 φ x‖)
        (fun N => (q97 q22
          ((q47 (ε N)).continuous.mul (hc_dφ 0)) ((hcs_dφ 0).mul_left)).aestronglyMeasurable)
        (q97 q22 (hc_dφ 0) (hcs_dφ 0)).norm
        ?_ ?_
      · intro N
        filter_upwards with x
        have hχabs : |χ (ε N) x| ≤ 1 := abs_le.mpr ⟨by linarith [q48 (ε N) x], q49 (ε N) x⟩
        rw [norm_eq_abs, norm_eq_abs, abs_mul, abs_mul, abs_mul]
        calc |f₀ x| * (|χ (ε N) x| * |partialDeriv 2 0 φ x|)
            ≤ |f₀ x| * (1 * |partialDeriv 2 0 φ x|) := by gcongr
          _ = |f₀ x| * |partialDeriv 2 0 φ x| := by rw [one_mul]
      · have hne0 : ∀ᵐ x ∂(volume.restrict Ω), x ≠ (0 : F2) := by
          rw [ae_iff]
          have : {x : F2 | ¬x ≠ 0} = {(0 : F2)} := by ext x; simp
          rw [this]
          exact le_antisymm (le_trans (restrict_apply_le _ _) (by simp)) bot_le
        filter_upwards [hne0] with x hx0
        have hr0 : 0 < r2 x := lt_of_le_of_ne (q1 x) (Ne.symm ((q6 x).not.mpr hx0))
        have htend_ε : Tendsto (fun N : ℕ => 2 * ε N ^ 2) atTop (𝓝 0) := by
          have h1 : Tendsto ε atTop (𝓝 0) := by
            have hadd : Tendsto (fun N : ℕ => (N : ℝ) + 8) atTop atTop :=
              tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
            have hinv : Tendsto (fun N : ℕ => ((N : ℝ) + 8)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp hadd
            simpa only [ε, one_div] using hinv
          simpa using (tendsto_const_nhds.mul (h1.pow 2))
        have hev : ∀ᶠ N in atTop, 2 * ε N ^ 2 ≤ r2 x :=
          (htend_ε.eventually (gt_mem_nhds hr0)).mono fun N h => h.le
        refine tendsto_const_nhds.congr' (hev.mono fun N hN => ?_)
        dsimp only
        rw [q52 (hε_pos N) hN, one_mul]
    -- Bounds for error terms on ann (ε N)
    obtain ⟨K_φ, hK_nonneg, hK_lip⟩ := q95 hφ hsφ
    obtain ⟨B₀, hB₀_nonneg, hB₀⟩ := q96 (hc_dφ 0) (hcs_dφ 0)
    obtain ⟨B₁, hB₁_nonneg, hB₁⟩ := q96 (hc_dφ 1) (hcs_dφ 1)
    have htend_inv_log : Tendsto (fun N : ℕ => (1 : ℝ) / log (N + 8)) atTop (𝓝 0) := by
      have hlog : Tendsto (fun N : ℕ => log ((N : ℝ) + 8)) atTop atTop :=
        tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hinv : Tendsto (fun N : ℕ => (log ((N : ℝ) + 8))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hlog
      simpa only [one_div] using hinv
    have hlim_u_dχ : ∀ i : Fin 2, ∀ B ≥ 0, ∀ G : (F2) → ℝ,
        Continuous G → HasCompactSupport G → (∀ x, |G x| ≤ B) →
        Tendsto (fun N : ℕ => ∫ x in Ω, u x * partialDeriv 2 i (χ (ε N)) x * G x) atTop (𝓝 0) := by
      intro i B hB G hGc hGcs hGB
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_
        (by simpa [one_div] using htend_inv_log.const_mul (256 * M₁ * B)))
      intro N
      rw [norm_eq_abs]
      have hint : IntegrableOn (fun x => u x * partialDeriv 2 i (χ (ε N)) x * G x) Ω := by
        have hfn : (fun x => u x * partialDeriv 2 i (χ (ε N)) x * G x) =
            fun x => u x * (partialDeriv 2 i (χ (ε N)) x * G x) := by ext x; ring
        rw [hfn]
        exact q97 q21
          ((hc_dχ N i).mul hGc) hGcs.mul_left
      have hm1 := q58
      have hle := q90 (hε_pos N).le
        (show 0 ≤ (16 * M₁ * B) / (ε N ^ 2 * log (N + 8)) by
          have : 0 < log ((N : ℝ) + 8) := log_pos (by
            have : (8 : ℝ) ≤ N + 8 := by exact_mod_cast Nat.le_add_left 8 N
            linarith)
          positivity)
        hint
        (fun x _ hxA => by
          have hnot : r2 x < ε N ^ 2 ∨ 2 * ε N ^ 2 < r2 x := by
            simp only [ann, mem_ofPred_eq, not_and_or, not_le] at hxA; exact hxA
          rw [q61 (hε_pos N) i hnot, mul_zero, zero_mul])
        (fun x _ hxA => by
          have hlog_pos : 0 < log ((N : ℝ) + 8) := log_pos (by
            have : (8 : ℝ) ≤ N + 8 := by exact_mod_cast Nat.le_add_left 8 N
            linarith)
          have hL : (1 / 2 : ℝ) * log (N + 8) ≤ L x := q92 hxA
          have hLpos : 0 < L x := lt_of_lt_of_le (by positivity) hL
          have hr0 : 0 < r2 x := lt_of_lt_of_le (sq_pos_of_pos (hε_pos N)) hxA.1
          have hx0_le : |x 0| ≤ 2 * ε N := by
            have := q91 (hε_pos N).le hxA
            exact le_trans (by simpa [norm_eq_abs] using norm_le_pi_norm x 0) this
          have hu_le : |u x| ≤ 4 / (ε N * log (N + 8)) := by
            rw [u, if_neg hr0.ne', abs_div, abs_of_pos (mul_pos hr0 hLpos)]
            calc |x 0| / (r2 x * L x)
                ≤ (2 * ε N) / (ε N ^ 2 * ((1 / 2 : ℝ) * log (N + 8))) := by
                  gcongr
                  exact hxA.1
              _ = 4 / (ε N * log (N + 8)) := by
                  have hε0 := (hε_pos N).ne'
                  field_simp; ring
          have hdχ_le := q63 (hε_pos N) i x
          have hG_le := hGB x
          rw [abs_mul, abs_mul]
          calc |u x| * |partialDeriv 2 i (χ (ε N)) x| * |G x|
              ≤ (4 / (ε N * log (N + 8))) * (4 * M₁ / ε N) * B := by gcongr
            _ = (16 * M₁ * B) / (ε N ^ 2 * log (N + 8)) := by ring)
      calc |∫ x in Ω, u x * partialDeriv 2 i (χ (ε N)) x * G x|
          ≤ 16 * ε N ^ 2 * ((16 * M₁ * B) / (ε N ^ 2 * log (N + 8))) := hle
        _ = 256 * M₁ * B * (log (N + 8))⁻¹ := by
            have hε0 := (hε_pos N).ne'
            field_simp; ring
    have hcs_dχ : ∀ N i, HasCompactSupport (partialDeriv 2 i (χ (ε N))) := by
      intro N i
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : F2) (2 * ε N)) ?_
      intro x hx
      by_contra hnb
      have hnot : x ∉ ann (ε N) := fun hA => hnb (by
        simpa [mem_closedBall, dist_zero_right] using q91 (hε_pos N).le hA)
      have hnot' : r2 x < ε N ^ 2 ∨ 2 * ε N ^ 2 < r2 x := by
        simp only [ann, mem_ofPred_eq, not_and_or, not_le] at hnot; exact hnot
      exact hx (q61 (hε_pos N) i hnot')
    have hcs_lapχ : ∀ N, HasCompactSupport (laplacian 2 (χ (ε N))) := by
      intro N
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : F2) (2 * ε N)) ?_
      intro x hx
      by_contra hnb
      have hnot : x ∉ ann (ε N) := fun hA => hnb (by
        simpa [mem_closedBall, dist_zero_right] using q91 (hε_pos N).le hA)
      have hnot' : r2 x < ε N ^ 2 ∨ 2 * ε N ^ 2 < r2 x := by
        simp only [ann, mem_ofPred_eq, not_and_or, not_le] at hnot; exact hnot
      exact hx (q62 (hε_pos N) hnot')
    have hlim_u_lapχ : Tendsto
        (fun N : ℕ => ∫ x in Ω, u x * (laplacian 2 (χ (ε N)) x * φ x)) atTop (𝓝 0) := by
      have hsplit : ∀ N : ℕ, (∫ x in Ω, u x * (laplacian 2 (χ (ε N)) x * φ x)) =
          ∫ x in Ω, u x * laplacian 2 (χ (ε N)) x * (φ x - φ 0) := by
        intro N
        have hint1 : IntegrableOn (fun x => u x * laplacian 2 (χ (ε N)) x * (φ x - φ 0)) Ω := by
          have hfn : (fun x => u x * laplacian 2 (χ (ε N)) x * (φ x - φ 0)) =
              fun x => u x * (laplacian 2 (χ (ε N)) x * (φ x - φ 0)) := by ext x; ring
          rw [hfn]
          exact q97 q21
            ((hc_lapχ N).mul (hφ.continuous.sub continuous_const)) (hcs_lapχ N).mul_right
        have hint0 : IntegrableOn (fun x => u x * laplacian 2 (χ (ε N)) x * φ 0) Ω := by
          have hfn : (fun x => u x * laplacian 2 (χ (ε N)) x * φ 0) =
              fun x => u x * (laplacian 2 (χ (ε N)) x * φ 0) := by ext x; ring
          rw [hfn]
          exact q97 q21
            ((hc_lapχ N).mul continuous_const) (hcs_lapχ N).mul_right
        have hodd : (∫ x in Ω, u x * laplacian 2 (χ (ε N)) x * φ 0) = 0 :=
          q87 fun x => by
            rw [q4, q54]; ring
        have hsum : (fun x => u x * (laplacian 2 (χ (ε N)) x * φ x)) =
            fun x => u x * laplacian 2 (χ (ε N)) x * (φ x - φ 0) +
              u x * laplacian 2 (χ (ε N)) x * φ 0 := by ext x; ring
        rw [hsum, integral_add hint1 hint0, hodd, add_zero]
      simp_rw [hsplit]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_
        (by simpa [one_div] using htend_inv_log.const_mul (128 * (16 * M₂ + 4 * M₁) * K_φ)))
      intro N
      rw [norm_eq_abs]
      have hint1 : IntegrableOn (fun x => u x * laplacian 2 (χ (ε N)) x * (φ x - φ 0)) Ω := by
        have hfn : (fun x => u x * laplacian 2 (χ (ε N)) x * (φ x - φ 0)) =
            fun x => u x * (laplacian 2 (χ (ε N)) x * (φ x - φ 0)) := by ext x; ring
        rw [hfn]
        exact q97 q21
          ((hc_lapχ N).mul (hφ.continuous.sub continuous_const)) (hcs_lapχ N).mul_right
      have hlog_pos : 0 < log ((N : ℝ) + 8) := log_pos (by
        have : (8 : ℝ) ≤ N + 8 := by exact_mod_cast Nat.le_add_left 8 N
        linarith)
      have hm1 := q58; have hm2 := q59
      have hle := q90 (hε_pos N).le
        (show 0 ≤ (8 * (16 * M₂ + 4 * M₁) * K_φ) / (ε N ^ 2 * log (N + 8)) by positivity)
        hint1
        (fun x _ hxA => by
          have hnot : r2 x < ε N ^ 2 ∨ 2 * ε N ^ 2 < r2 x := by
            simp only [ann, mem_ofPred_eq, not_and_or, not_le] at hxA; exact hxA
          rw [q62 (hε_pos N) hnot, mul_zero, zero_mul])
        (fun x _ hxA => by
          have hL : (1 / 2 : ℝ) * log (N + 8) ≤ L x := q92 hxA
          have hLpos : 0 < L x := lt_of_lt_of_le (by positivity) hL
          have hr0 : 0 < r2 x := lt_of_lt_of_le (sq_pos_of_pos (hε_pos N)) hxA.1
          have hx0_le : |x 0| ≤ 2 * ε N := by
            have := q91 (hε_pos N).le hxA
            exact le_trans (by simpa [norm_eq_abs] using norm_le_pi_norm x 0) this
          have hu_le : |u x| ≤ 4 / (ε N * log (N + 8)) := by
            rw [u, if_neg hr0.ne', abs_div, abs_of_pos (mul_pos hr0 hLpos)]
            calc |x 0| / (r2 x * L x)
                ≤ (2 * ε N) / (ε N ^ 2 * ((1 / 2 : ℝ) * log (N + 8))) := by
                  gcongr; exact hxA.1
              _ = 4 / (ε N * log (N + 8)) := by
                  have hε0 := (hε_pos N).ne'; field_simp; ring
          have hlap_le := q64 (hε_pos N) x
          have hφ_le : |φ x - φ 0| ≤ K_φ * (2 * ε N) :=
            le_trans (hK_lip x) (mul_le_mul_of_nonneg_left
              (q91 (hε_pos N).le hxA) hK_nonneg)
          rw [abs_mul, abs_mul]
          calc |u x| * |laplacian 2 (χ (ε N)) x| * |φ x - φ 0|
              ≤ (4 / (ε N * log (N + 8))) * ((16 * M₂ + 4 * M₁) / ε N ^ 2) * (K_φ * (2 * ε N)) := by
                gcongr
            _ = (8 * (16 * M₂ + 4 * M₁) * K_φ) / (ε N ^ 2 * log (N + 8)) := by
                have hε0 := (hε_pos N).ne'; field_simp; ring)
      calc |∫ x in Ω, u x * laplacian 2 (χ (ε N)) x * (φ x - φ 0)|
          ≤ 16 * ε N ^ 2 * ((8 * (16 * M₂ + 4 * M₁) * K_φ) / (ε N ^ 2 * log (N + 8))) := hle
        _ = 128 * (16 * M₂ + 4 * M₁) * K_φ * (log (N + 8))⁻¹ := by
            have hε0 := (hε_pos N).ne'; field_simp; ring
    have hlim_f₀_dχ : Tendsto
        (fun N : ℕ => ∫ x in Ω, f₀ x * (partialDeriv 2 0 (χ (ε N)) x * φ x)) atTop (𝓝 0) := by
      have hsplit : ∀ N : ℕ, (∫ x in Ω, f₀ x * (partialDeriv 2 0 (χ (ε N)) x * φ x)) =
          ∫ x in Ω, f₀ x * partialDeriv 2 0 (χ (ε N)) x * (φ x - φ 0) := by
        intro N
        have hint1 : IntegrableOn (fun x => f₀ x * partialDeriv 2 0 (χ (ε N)) x * (φ x - φ 0)) Ω := by
          have hfn : (fun x => f₀ x * partialDeriv 2 0 (χ (ε N)) x * (φ x - φ 0)) =
              fun x => f₀ x * (partialDeriv 2 0 (χ (ε N)) x * (φ x - φ 0)) := by ext x; ring
          rw [hfn]
          exact q97 q22
            ((hc_dχ N 0).mul (hφ.continuous.sub continuous_const)) (hcs_dχ N 0).mul_right
        have hint0 : IntegrableOn (fun x => f₀ x * partialDeriv 2 0 (χ (ε N)) x * φ 0) Ω := by
          have hfn : (fun x => f₀ x * partialDeriv 2 0 (χ (ε N)) x * φ 0) =
              fun x => f₀ x * (partialDeriv 2 0 (χ (ε N)) x * φ 0) := by ext x; ring
          rw [hfn]
          exact q97 q22
            ((hc_dχ N 0).mul continuous_const) (hcs_dχ N 0).mul_right
        have hodd : (∫ x in Ω, f₀ x * partialDeriv 2 0 (χ (ε N)) x * φ 0) = 0 :=
          q87 fun x => by
            rw [q5, q53]; ring
        have hsum : (fun x => f₀ x * (partialDeriv 2 0 (χ (ε N)) x * φ x)) =
            fun x => f₀ x * partialDeriv 2 0 (χ (ε N)) x * (φ x - φ 0) +
              f₀ x * partialDeriv 2 0 (χ (ε N)) x * φ 0 := by ext x; ring
        rw [hsum, integral_add hint1 hint0, hodd, add_zero]
      simp_rw [hsplit]
      have htend_inv_log2 : Tendsto (fun N : ℕ => (1 : ℝ) / log (N + 8) ^ 2) atTop (𝓝 0) := by
        simpa [pow_two] using htend_inv_log.mul htend_inv_log
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_
        (by simpa [one_div] using htend_inv_log2.const_mul (512 * M₁ * K_φ)))
      intro N
      rw [norm_eq_abs]
      have hint1 : IntegrableOn (fun x => f₀ x * partialDeriv 2 0 (χ (ε N)) x * (φ x - φ 0)) Ω := by
        have hfn : (fun x => f₀ x * partialDeriv 2 0 (χ (ε N)) x * (φ x - φ 0)) =
            fun x => f₀ x * (partialDeriv 2 0 (χ (ε N)) x * (φ x - φ 0)) := by ext x; ring
        rw [hfn]
        exact q97 q22
          ((hc_dχ N 0).mul (hφ.continuous.sub continuous_const)) (hcs_dχ N 0).mul_right
      have hlog_pos : 0 < log ((N : ℝ) + 8) := log_pos (by
        have : (8 : ℝ) ≤ N + 8 := by exact_mod_cast Nat.le_add_left 8 N
        linarith)
      have hm1 := q58
      have hle := q90 (hε_pos N).le
        (show 0 ≤ (32 * M₁ * K_φ) / (ε N ^ 2 * log (N + 8) ^ 2) by positivity)
        hint1
        (fun x _ hxA => by
          have hnot : r2 x < ε N ^ 2 ∨ 2 * ε N ^ 2 < r2 x := by
            simp only [ann, mem_ofPred_eq, not_and_or, not_le] at hxA; exact hxA
          rw [q61 (hε_pos N) 0 hnot, mul_zero, zero_mul])
        (fun x _ hxA => by
          have hL : (1 / 2 : ℝ) * log (N + 8) ≤ L x := q92 hxA
          have hLpos : 0 < L x := lt_of_lt_of_le (by positivity) hL
          have hr0 : 0 < r2 x := lt_of_lt_of_le (sq_pos_of_pos (hε_pos N)) hxA.1
          have hf_le : |f₀ x| ≤ 4 / (ε N ^ 2 * log (N + 8) ^ 2) := by
            rw [f₀, if_neg hr0.ne', abs_div, abs_one, abs_of_pos (mul_pos hr0 (sq_pos_of_pos hLpos))]
            calc 1 / (r2 x * L x ^ 2)
                ≤ 1 / (ε N ^ 2 * ((1 / 2 : ℝ) * log (N + 8)) ^ 2) := by
                  gcongr; exact hxA.1
              _ = 4 / (ε N ^ 2 * log (N + 8) ^ 2) := by
                  have hε0 := (hε_pos N).ne'; field_simp; ring
          have hdχ_le := q63 (hε_pos N) 0 x
          have hφ_le : |φ x - φ 0| ≤ K_φ * (2 * ε N) :=
            le_trans (hK_lip x) (mul_le_mul_of_nonneg_left
              (q91 (hε_pos N).le hxA) hK_nonneg)
          rw [abs_mul, abs_mul]
          calc |f₀ x| * |partialDeriv 2 0 (χ (ε N)) x| * |φ x - φ 0|
              ≤ (4 / (ε N ^ 2 * log (N + 8) ^ 2)) * (4 * M₁ / ε N) * (K_φ * (2 * ε N)) := by
                gcongr
            _ = (32 * M₁ * K_φ) / (ε N ^ 2 * log (N + 8) ^ 2) := by
                have hε0 := (hε_pos N).ne'; field_simp; ring)
      calc |∫ x in Ω, f₀ x * partialDeriv 2 0 (χ (ε N)) x * (φ x - φ 0)|
          ≤ 16 * ε N ^ 2 * ((32 * M₁ * K_φ) / (ε N ^ 2 * log (N + 8) ^ 2)) := hle
        _ = 512 * M₁ * K_φ * (log (N + 8) ^ 2)⁻¹ := by
            have hε0 := (hε_pos N).ne'; field_simp; ring
    have hL_full : Tendsto (fun N : ℕ => ∫ x in Ω, u x * laplacian 2 (ψ N) x) atTop
        (𝓝 (∫ x in Ω, u x * laplacian 2 φ x)) := by
      have hrew : ∀ N : ℕ, (∫ x in Ω, u x * laplacian 2 (ψ N) x) =
          (∫ x in Ω, u x * (laplacian 2 (χ (ε N)) x * φ x)) +
            2 * (∫ x in Ω, u x * partialDeriv 2 0 (χ (ε N)) x * partialDeriv 2 0 φ x) +
            2 * (∫ x in Ω, u x * partialDeriv 2 1 (χ (ε N)) x * partialDeriv 2 1 φ x) +
            (∫ x in Ω, u x * (χ (ε N) x * laplacian 2 φ x)) := by
        intro N
        have hi0 : IntegrableOn (fun x => u x * (laplacian 2 (χ (ε N)) x * φ x)) Ω :=
          q97 q21
            ((hc_lapχ N).mul hφ.continuous) hsφ.mul_left
        have hi1 : IntegrableOn (fun x => 2 * (u x * partialDeriv 2 0 (χ (ε N)) x * partialDeriv 2 0 φ x)) Ω := by
          have hfn : (fun x => 2 * (u x * partialDeriv 2 0 (χ (ε N)) x * partialDeriv 2 0 φ x)) =
              fun x => u x * (2 * partialDeriv 2 0 (χ (ε N)) x * partialDeriv 2 0 φ x) := by ext x; ring
          rw [hfn]
          exact q97 q21
            ((continuous_const.mul (hc_dχ N 0)).mul (hc_dφ 0)) (hcs_dφ 0).mul_left
        have hi2 : IntegrableOn (fun x => 2 * (u x * partialDeriv 2 1 (χ (ε N)) x * partialDeriv 2 1 φ x)) Ω := by
          have hfn : (fun x => 2 * (u x * partialDeriv 2 1 (χ (ε N)) x * partialDeriv 2 1 φ x)) =
              fun x => u x * (2 * partialDeriv 2 1 (χ (ε N)) x * partialDeriv 2 1 φ x) := by ext x; ring
          rw [hfn]
          exact q97 q21
            ((continuous_const.mul (hc_dχ N 1)).mul (hc_dφ 1)) (hcs_dφ 1).mul_left
        have hi3 : IntegrableOn (fun x => u x * (χ (ε N) x * laplacian 2 φ x)) Ω :=
          q97 q21
            ((q47 (ε N)).continuous.mul hc_lapφ) hcs_lapφ.mul_left
        have hi01 : IntegrableOn (fun x => u x * (laplacian 2 (χ (ε N)) x * φ x) +
            2 * (u x * partialDeriv 2 0 (χ (ε N)) x * partialDeriv 2 0 φ x)) Ω := hi0.add hi1
        have hi012 : IntegrableOn (fun x => (u x * (laplacian 2 (χ (ε N)) x * φ x) +
            2 * (u x * partialDeriv 2 0 (χ (ε N)) x * partialDeriv 2 0 φ x)) +
            2 * (u x * partialDeriv 2 1 (χ (ε N)) x * partialDeriv 2 1 φ x)) Ω := hi01.add hi2
        have hfun : (fun x => u x * laplacian 2 (ψ N) x) =
            fun x => ((u x * (laplacian 2 (χ (ε N)) x * φ x) +
              2 * (u x * partialDeriv 2 0 (χ (ε N)) x * partialDeriv 2 0 φ x)) +
              2 * (u x * partialDeriv 2 1 (χ (ε N)) x * partialDeriv 2 1 φ x)) +
              u x * (χ (ε N) x * laplacian 2 φ x) := by
          ext x; rw [hlap_ψ]; ring
        rw [hfun, integral_add hi012 hi3, integral_add hi01 hi2,
          integral_add hi0 hi1, integral_const_mul, integral_const_mul]
      simp_rw [hrew]
      have h0 := hlim_u_lapχ
      have h1 := (hlim_u_dχ 0 B₀ hB₀_nonneg (partialDeriv 2 0 φ) (hc_dφ 0) (hcs_dφ 0) hB₀).const_mul 2
      have h2 := (hlim_u_dχ 1 B₁ hB₁_nonneg (partialDeriv 2 1 φ) (hc_dφ 1) (hcs_dφ 1) hB₁).const_mul 2
      simpa using ((h0.add h1).add h2).add hlim_L_main
    have hR_full : Tendsto (fun N : ℕ => - ∑ i : Fin 2, ∫ x in Ω, f i x * partialDeriv 2 i (ψ N) x)
        atTop (𝓝 (- ∑ i : Fin 2, ∫ x in Ω, f i x * partialDeriv 2 i φ x)) := by
      have hrew : ∀ N : ℕ, (- ∑ i : Fin 2, ∫ x in Ω, f i x * partialDeriv 2 i (ψ N) x) =
          -((∫ x in Ω, f₀ x * (partialDeriv 2 0 (χ (ε N)) x * φ x)) +
            (∫ x in Ω, f₀ x * (χ (ε N) x * partialDeriv 2 0 φ x))) := by
        intro N
        rw [Fin.sum_univ_two]
        have hf1 : (∫ x in Ω, f 1 x * partialDeriv 2 1 (ψ N) x) = 0 := by simp [f]
        have hf0 : (∫ x in Ω, f 0 x * partialDeriv 2 0 (ψ N) x) =
            ∫ x in Ω, (f₀ x * (partialDeriv 2 0 (χ (ε N)) x * φ x) +
              f₀ x * (χ (ε N) x * partialDeriv 2 0 φ x)) := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only; rw [hpd_ψ]; simp [f]; ring
        have hi_a : IntegrableOn (fun x => f₀ x * (partialDeriv 2 0 (χ (ε N)) x * φ x)) Ω :=
          q97 q22
            ((hc_dχ N 0).mul hφ.continuous) hsφ.mul_left
        have hi_b : IntegrableOn (fun x => f₀ x * (χ (ε N) x * partialDeriv 2 0 φ x)) Ω :=
          q97 q22
            ((q47 (ε N)).continuous.mul (hc_dφ 0)) (hcs_dφ 0).mul_left
        rw [hf1, add_zero, hf0, integral_add hi_a hi_b]
      have htarget : (- ∑ i : Fin 2, ∫ x in Ω, f i x * partialDeriv 2 i φ x) =
          -(0 + (∫ x in Ω, f₀ x * partialDeriv 2 0 φ x)) := by
        rw [Fin.sum_univ_two]
        have hf1 : (∫ x in Ω, f 1 x * partialDeriv 2 1 φ x) = 0 := by simp [f]
        have hf0 : (∫ x in Ω, f 0 x * partialDeriv 2 0 φ x) =
            ∫ x in Ω, f₀ x * partialDeriv 2 0 φ x := by simp [f]
        rw [hf1, add_zero, hf0, zero_add]
      have hconv : (fun N : ℕ => - ∑ i : Fin 2, ∫ x in Ω, f i x * partialDeriv 2 i (ψ N) x) =
          fun N => -((∫ x in Ω, f₀ x * (partialDeriv 2 0 (χ (ε N)) x * φ x)) +
            (∫ x in Ω, f₀ x * (χ (ε N) x * partialDeriv 2 0 φ x))) := funext hrew
      rw [hconv, htarget]
      exact (hlim_f₀_dχ.add hlim_R_main).neg
    have hL_eq : (fun N : ℕ => ∫ x in Ω, u x * laplacian 2 (ψ N) x) =
        fun N : ℕ => - ∑ i : Fin 2, ∫ x in Ω, f i x * partialDeriv 2 i (ψ N) x := funext hpde_N
    rw [hL_eq] at hL_full
    exact tendsto_nhds_unique hL_full hR_full
  · -- Empty tsupport means φ = 0 everywhere
    have h0 : φ = 0 := by
      ext x
      by_contra h
      exact hne ⟨x, subset_tsupport φ h⟩
    subst h0
    have hd0 : ∀ i : Fin 2, partialDeriv 2 i (0 : (F2) → ℝ) = 0 := fun i => by
      ext x; simp [partialDeriv]
    have hl0 : laplacian 2 (0 : (F2) → ℝ) = 0 := by
      ext x; simp [laplacian, hd0]
    simp [hl0, hd0]

/-! ## Part 6: Disproof via harmonic divergence on dyadic boxes -/

noncomputable def q99 : ContDiffBump (0 : ℝ) :=
  ⟨(1 / 4 : ℝ) ^ 2, (3 / 8 : ℝ) ^ 2, by positivity, by norm_num⟩

noncomputable def q100 (x : F2) : ℝ := q99 (r2 x)

lemma q101 (x : F2) : 0 ≤ q100 x := q99.nonneg
lemma q102 (x : F2) : q100 x ≤ 1 := q99.le_one

lemma q103 {x : F2} (hx : r2 x ≤ (1 / 4 : ℝ) ^ 2) : q100 x = 1 := by
  unfold q100
  apply q99.one_of_mem_closedBall
  simpa [q99, mem_closedBall, dist_zero_right, norm_eq_abs, abs_of_nonneg (q1 x)] using hx

lemma q104 {x : F2} (hx : (3 / 8 : ℝ) ^ 2 ≤ r2 x) : q100 x = 0 := by
  unfold q100
  apply q99.zero_of_le_dist
  simpa [q99, dist_zero_right, norm_eq_abs, abs_of_nonneg (q1 x)] using hx

private lemma q105 : ContDiff ℝ (⊤ : ℕ∞) q100 :=
  (q99.contDiff (n := (⊤ : ℕ∞))).comp (q44.of_le le_top)

noncomputable def q106 (N : ℕ) (x : F2) : ℝ :=
  if r2 x = 0 then 0 else χ ((1 : ℝ) / (N + 8)) x * q100 x * ((x 1 ^ 2 - x 0 ^ 2) / r2 x)

private lemma q107 (N : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (q106 N) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let ε : ℝ := (1 : ℝ) / (N + 8)
  have hε : 0 < ε := by positivity
  by_cases h1 : r2 x < ε ^ 2
  · have hs : IsOpen {y : F2 | r2 y < ε ^ 2} := isOpen_lt q43 continuous_const
    have hev : q106 N =ᶠ[𝓝 x] 0 :=
      Filter.Eventually.mono (hs.mem_nhds h1) fun y hy => by
        by_cases hy0 : r2 y = 0
        · simp [q106, hy0]
        · rw [Pi.zero_apply, q106, if_neg hy0]
          change χ ε y * q100 y * ((y 1 ^ 2 - y 0 ^ 2) / r2 y) = 0
          rw [q51 hε hy.le, zero_mul, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hr0 : 0 < r2 x := lt_of_lt_of_le (sq_pos_of_pos hε) (not_lt.mp h1)
    have hs : IsOpen {y : F2 | 0 < r2 y} := isOpen_lt continuous_const q43
    have hev : q106 N =ᶠ[𝓝 x]
        fun y => χ ε y * q100 y * ((y 1 ^ 2 - y 0 ^ 2) / r2 y) :=
      Filter.Eventually.mono (hs.mem_nhds hr0) fun y hy => if_neg hy.ne'
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hnum : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : F2 => y 1 ^ 2 - y 0 ^ 2) x :=
      ((contDiff_apply ℝ ℝ 1).contDiffAt.of_le le_top |>.pow 2).sub
        ((contDiff_apply ℝ ℝ 0).contDiffAt.of_le le_top |>.pow 2)
    have hden : ContDiffAt ℝ (⊤ : ℕ∞) r2 x :=
      (q44.of_le le_top).contDiffAt
    exact (((q47 ε).contDiffAt.mul q105.contDiffAt).mul (hnum.div hden hr0.ne'))

def q108 : Set (F2) := {x | r2 x ≤ (3 / 8 : ℝ) ^ 2}

private lemma q109 : IsCompact q108 := by
  have hclosed : IsClosed q108 := isClosed_le q43 continuous_const
  have hsub : q108 ⊆ closedBall (0 : F2) (3 / 8) := by
    intro x hx
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    have hsq : x i ^ 2 ≤ r2 x := by
      fin_cases i
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    have hle : x i ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := le_trans hsq hx
    rw [norm_eq_abs, ← sq_abs (x i)] at *
    nlinarith [abs_nonneg (x i)]
  exact (isCompact_closedBall (0 : F2) (3 / 8)).of_isClosed_subset hclosed hsub

private lemma q110 : q108 ⊆ Ω := fun x hx => by
  simp only [q108, Ω, mem_ofPred_eq] at hx ⊢
  linarith

private lemma q111 (N : ℕ) :
    HasCompactSupport (q106 N) ∧ tsupport (q106 N) ⊆ q108 ∧
      ∀ x ∈ tsupport (q106 N), ((1 : ℝ) / (N + 8)) ^ 2 ≤ r2 x ∧ r2 x < (13 / 64 : ℝ) := by
  let ε : ℝ := (1 : ℝ) / (N + 8)
  have hε : 0 < ε := by positivity
  have hts_K : tsupport (q106 N) ⊆ q108 := by
    refine closure_minimal (fun y hy => ?_) (isClosed_le q43 continuous_const)
    by_contra hnot
    have hgt : (3 / 8 : ℝ) ^ 2 ≤ r2 y := (not_le.mp hnot).le
    by_cases hy0 : r2 y = 0
    · exact hy (by simp [q106, hy0])
    · exact hy (by simp [q106, hy0, q104 hgt])
  have hcs : HasCompactSupport (q106 N) :=
    HasCompactSupport.of_support_subset_isCompact q109 fun x hx =>
      hts_K (subset_tsupport _ hx)
  refine ⟨hcs, hts_K, fun x hx => ⟨?_, ?_⟩⟩
  · by_contra hlt
    rw [not_le] at hlt
    have hs : IsOpen {y : F2 | r2 y < ε ^ 2} := isOpen_lt q43 continuous_const
    have hsub : tsupport (q106 N) ⊆ {y : F2 | r2 y < ε ^ 2}ᶜ :=
      closure_minimal (fun y hy hmem => by
        by_cases hy0 : r2 y = 0
        · simp [q106, hy0] at hy
        · apply hy
          rw [q106, if_neg hy0]
          change χ ε y * q100 y * ((y 1 ^ 2 - y 0 ^ 2) / r2 y) = 0
          rw [q51 hε hmem.le, zero_mul, zero_mul])
        hs.isClosed_compl
    exact hsub hx hlt
  · have hle : r2 x ≤ (3 / 8 : ℝ) ^ 2 := hts_K hx
    linarith

private lemma q112 (N : ℕ) (x : F2) : |q106 N x| ≤ 1 := by
  by_cases hx0 : r2 x = 0
  · simp [q106, hx0]
  · have hr0 : 0 < r2 x := lt_of_le_of_ne (q1 x) (Ne.symm hx0)
    have hχ : |χ ((1 : ℝ) / (N + 8)) x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [q48 ((1 : ℝ) / (N + 8)) x], q49 _ _⟩
    have hη : |q100 x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [q101 x], q102 x⟩
    have hang : |(x 1 ^ 2 - x 0 ^ 2) / r2 x| ≤ 1 := by
      rw [abs_div, abs_of_pos hr0, div_le_one hr0]
      calc |x 1 ^ 2 - x 0 ^ 2|
          ≤ |x 1 ^ 2| + |x 0 ^ 2| := abs_sub _ _
        _ = x 1 ^ 2 + x 0 ^ 2 := by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
        _ = r2 x := by unfold r2; ring
    rw [q106, if_neg hx0, abs_mul, abs_mul]
    calc |χ (1 / (↑N + 8)) x| * |q100 x| * |(x 1 ^ 2 - x 0 ^ 2) / r2 x|
        ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num

private noncomputable def q113 (N : ℕ) (x : F2) : ℝ :=
  if r2 x = 0 then 0 else χ ((1 : ℝ) / (N + 8)) x * q100 x * ((x 1 ^ 2 - x 0 ^ 2) ^ 2 / (r2 x ^ 3 * L x))

private noncomputable def q114 (N : ℕ) (x : F2) : ℝ :=
  if r2 x = 0 then 0 else χ ((1 : ℝ) / (N + 8)) x * q100 x * ((x 0 ^ 2 * (x 1 ^ 2 - x 0 ^ 2)) / (r2 x ^ 3 * L x ^ 2))

private lemma q115 (N : ℕ) : Measurable (q114 N) := by
  unfold q114
  refine Measurable.ite (measurableSet_eq_fun q8 measurable_const) measurable_const ?_
  have hc1 : Measurable (χ ((1 : ℝ) / (N + 8))) := (q47 _).continuous.measurable
  have hc2 : Measurable q100 := q105.continuous.measurable
  have hnum : Measurable (fun x : F2 => x 0 ^ 2 * (x 1 ^ 2 - x 0 ^ 2)) :=
    ((continuous_apply 0).pow 2 |>.mul (((continuous_apply 1).pow 2).sub ((continuous_apply 0).pow 2))).measurable
  exact (hc1.mul hc2).mul (hnum.div ((q8.pow_const 3).mul (q9.pow_const 2)))

private def q116 (k : ℕ) : Set (F2) :=
  {x | (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ k ≤ x 0 ∧ x 0 ≤ (3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k ∧
       0 ≤ x 1 ∧ x 1 ≤ (1 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k}

private lemma q117 (k : ℕ) : MeasurableSet (q116 k) := by
  have hc0 : Continuous (fun x : F2 => x 0) := continuous_apply 0
  have hc1 : Continuous (fun x : F2 => x 1) := continuous_apply 1
  unfold q116
  exact (measurableSet_le measurable_const hc0.measurable).inter
    ((measurableSet_le hc0.measurable measurable_const).inter
    ((measurableSet_le measurable_const hc1.measurable).inter
    (measurableSet_le hc1.measurable measurable_const)))

private lemma q118 (k : ℕ) :
    volume (q116 k) = ENNReal.ofReal ((1 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k) := by
  let S : Fin 2 → Set ℝ := fun i =>
    if i = 0 then Icc ((1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ k) ((3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k)
    else Icc (0 : ℝ) ((1 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k)
  have heq : q116 k = pi univ S := by
    ext x
    simp [q116, S, Fin.forall_fin_two, mem_Icc, and_assoc]
  rw [heq]
  change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) (pi univ S) = _
  rw [Measure.pi_pi, Fin.prod_univ_two]
  simp only [S, ↓reduceIte, one_ne_zero, volume_Icc, sub_zero]
  have hdiff : 0 ≤ (3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k - (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ k := by
    have : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ k := by positivity
    linarith
  rw [← ENNReal.ofReal_mul hdiff]
  congr 1
  rw [show (4⁻¹ : ℝ) ^ k = ((2⁻¹ : ℝ) ^ k) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  ring

private lemma q119 : (Ici (3 : ℕ)).PairwiseDisjoint q116 := by
  intro j hj k hk hjk
  rw [onFun, disjoint_left]
  intro x hxj hxk
  wlog hlt : j < k generalizing j k
  · have hkj : k < j := lt_of_le_of_ne (not_lt.mp hlt) hjk.symm
    exact this hk hj hjk.symm hxk hxj hkj
  have hpow : (2⁻¹ : ℝ) ^ k ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
  have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ j := by positivity
  rw [pow_succ'] at hpow
  linarith [hxj.1, hxk.2.1, hpow, hpos]

theorem main_disproof :
    ¬ (∀ (n : ℕ) (_hn : 2 ≤ n) (Ω : Set (Fin n → ℝ)), IsOpen Ω →
      ∀ (u : (Fin n → ℝ) → ℝ) (f : Fin n → (Fin n → ℝ) → ℝ),
        LocallyIntegrableOn u Ω →
        (∀ i : Fin n, LocallyIntegrableOn (f i) Ω) →
        (∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          (∫ x in Ω, u x * laplacian n φ x) =
            - ∑ i : Fin n, ∫ x in Ω, f i x * partialDeriv n i φ x) →
        ∃ g : Fin n → (Fin n → ℝ) → ℝ,
          (∀ i : Fin n, LocallyIntegrableOn (g i) Ω) ∧
          ∀ (i : Fin n) (φ : (Fin n → ℝ) → ℝ),
            ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
            (∫ x in Ω, u x * partialDeriv n i φ x) = - ∫ x in Ω, g i x * φ x) := by
  intro hmain
  have hf_loc : ∀ i : Fin 2, LocallyIntegrableOn (f i) Ω := by
    intro i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have h0 : f 0 = f₀ := funext fun x => by simp [f]
      rw [h0]
      exact q22.locallyIntegrableOn
    · have h1 : f 1 = 0 := funext fun x => by simp [f]
      rw [h1]
      exact (integrableOn_zero : IntegrableOn (fun _ : F2 => (0 : ℝ)) Ω).locallyIntegrableOn
  obtain ⟨g, hg_loc, hg_ibp⟩ := hmain 2 (by norm_num) Ω q7 u f
    q21.locallyIntegrableOn hf_loc q98
  have hg0_K : IntegrableOn (g 0) q108 :=
    ((hg_loc 0).mono_set q110).integrableOn_isCompact q109
  let C_g : ℝ := ∫ x in q108, |g 0 x|
  let C_f : ℝ := ∫ x in Ω, |f₀ x|
  have hCg_nonneg : 0 ≤ C_g := integral_nonneg fun _ => abs_nonneg _
  have hCf_nonneg : 0 ≤ C_f := integral_nonneg fun _ => abs_nonneg _
  have hterm1_bound : ∀ N : ℕ,
      IntegrableOn (q113 N) Ω ∧ (∀ x ∈ Ω, 0 ≤ q113 N x) ∧ (∫ x in Ω, q113 N x) ≤ C_g + C_f := by
    intro N
    classical
    let ε : ℝ := (1 : ℝ) / (N + 8)
    have hε : 0 < ε := by positivity
    obtain ⟨hφ_cs, hφ_sub_K, hφ_supp⟩ := q111 N
    have hφ_sub_Ω : tsupport (q106 N) ⊆ Ω := hφ_sub_K.trans q110
    have hg_eq_K : (∫ x in Ω, g 0 x * q106 N x) = ∫ x in q108, g 0 x * q106 N x := by
      rw [← integral_indicator q7.measurableSet, ← integral_indicator q109.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hxK : x ∈ q108
      · rw [indicator_of_mem (q110 hxK), indicator_of_mem hxK]
      · have hnot : x ∉ tsupport (q106 N) := fun hm => hxK (hφ_sub_K hm)
        rw [indicator_apply, indicator_apply]
        simp only [image_eq_zero_of_notMem_tsupport hnot, mul_zero, ite_self]
    have hg_le : |∫ x in Ω, g 0 x * q106 N x| ≤ C_g := by
      rw [hg_eq_K]
      have hint_mul : IntegrableOn (fun x => g 0 x * q106 N x) q108 := by
        have hmul : IntegrableOn (fun x => q106 N x * g 0 x) q108 :=
          hg0_K.bdd_mul ((q107 N).continuous.aestronglyMeasurable.mono_measure
            restrict_le_self) (Filter.Eventually.of_forall fun x => by
              simpa [norm_eq_abs] using q112 N x)
        simpa only [mul_comm] using hmul
      calc |∫ x in q108, g 0 x * q106 N x|
          = ‖∫ x in q108, g 0 x * q106 N x‖ := (norm_eq_abs _).symm
        _ ≤ ∫ x in q108, ‖g 0 x * q106 N x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in q108, |g 0 x| := by
            refine setIntegral_mono hint_mul.norm hg0_K.abs fun x => ?_
            rw [norm_eq_abs, abs_mul]
            calc |g 0 x| * |q106 N x| ≤ |g 0 x| * 1 := by
                  exact mul_le_mul_of_nonneg_left (q112 N x) (abs_nonneg _)
              _ = |g 0 x| := mul_one _
    -- IBP with uc
    let R : ℝ := 13 / 64
    have hR0 : 0 < R := by norm_num
    have hR1 : R < 1 / 4 := by norm_num
    let uc := q79 ε R hR0 hR1
    have huc : ContDiff ℝ 1 uc := (q82 hε hR0 hR1).of_le (WithTop.coe_le_coe.mpr le_top)
    have hφ1 : ContDiff ℝ 1 (q106 N) := (q107 N).of_le (WithTop.coe_le_coe.mpr le_top)
    obtain ⟨hS_open, hS_eq⟩ := q84 hε (hR0 := hR0) (hR1 := hR1)
    have ht_in_S : ∀ x ∈ tsupport (q106 N), x ∈ {y : F2 | ε ^ 2 / 2 < r2 y ∧ r2 y < R} :=
      fun x hx => ⟨by nlinarith [(hφ_supp x hx).1], (hφ_supp x hx).2⟩
    have hibp_g : (∫ x in Ω, g 0 x * q106 N x) = ∫ x in Ω, partialDeriv 2 0 uc x * q106 N x := by
      have h1 := hg_ibp 0 (q106 N) (q107 N) hφ_cs hφ_sub_Ω
      have h2 : (∫ x in Ω, u x * partialDeriv 2 0 (q106 N) x) =
          ∫ x, uc x * partialDeriv 2 0 (q106 N) x := by
        rw [← integral_indicator q7.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ tsupport (q106 N)
        · have hxS := ht_in_S x hx
          rw [indicator_of_mem (hφ_sub_Ω hx)]
          dsimp only [uc]
          rw [(hS_eq x hxS).1]
        · have hpd0 : partialDeriv 2 0 (q106 N) x = 0 := q33 0 hx
          rw [indicator_apply]; split_ifs <;> simp [hpd0]
      have h3 := q42 0 huc hφ1 hφ_cs
      have h4 : (∫ x, partialDeriv 2 0 uc x * q106 N x) =
          ∫ x in Ω, partialDeriv 2 0 uc x * q106 N x := by
        rw [← integral_indicator q7.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ tsupport (q106 N)
        · rw [indicator_of_mem (hφ_sub_Ω hx)]
        · rw [indicator_apply]
          simp [image_eq_zero_of_notMem_tsupport hx]
      linarith
    have hint_uc : IntegrableOn (fun x => partialDeriv 2 0 uc x * q106 N x) Ω :=
      ((q26 huc 0).mul (q107 N).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.mul_left hφ_cs) |>.integrableOn
    have hint_t2_bound : ∀ᵐ x ∂(volume.restrict Ω), ‖q114 N x‖ ≤ |f₀ x| := by
      rw [ae_restrict_iff' q7.measurableSet]
      refine ae_of_all _ fun x hxΩ => ?_
      by_cases hx0 : r2 x = 0
      · simp [q114, f₀, hx0]
      · have hr0 : 0 < r2 x := lt_of_le_of_ne (q1 x) (Ne.symm hx0)
        have hr1 : r2 x < 1 / 4 := by
          simp only [Ω, mem_ofPred_eq] at hxΩ; norm_num at hxΩ; exact hxΩ
        have hL : 0 < L x := lt_trans (log_pos (by norm_num)) (q12 hr0 hr1)
        have hχ : |χ ε x| ≤ 1 := abs_le.mpr ⟨by linarith [q48 ε x], q49 ε x⟩
        have hη : |q100 x| ≤ 1 := abs_le.mpr ⟨by linarith [q101 x], q102 x⟩
        have hx0sq : x 0 ^ 2 ≤ r2 x := le_add_of_nonneg_right (sq_nonneg _)
        have hdiff_le : |x 1 ^ 2 - x 0 ^ 2| ≤ r2 x := by
          calc |x 1 ^ 2 - x 0 ^ 2| ≤ |x 1 ^ 2| + |x 0 ^ 2| := abs_sub _ _
            _ = r2 x := by
                rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]; unfold r2; ring
        have hfrac : |x 0 ^ 2 * (x 1 ^ 2 - x 0 ^ 2) / (r2 x ^ 3 * L x ^ 2)| ≤ 1 / (r2 x * L x ^ 2) := by
          rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _),
            abs_of_pos (mul_pos (pow_pos hr0 3) (sq_pos_of_pos hL))]
          calc x 0 ^ 2 * |x 1 ^ 2 - x 0 ^ 2| / (r2 x ^ 3 * L x ^ 2)
              ≤ r2 x * r2 x / (r2 x ^ 3 * L x ^ 2) := by gcongr
            _ = 1 / (r2 x * L x ^ 2) := by have := hr0.ne'; field_simp
        rw [q114, if_neg hx0, f₀, if_neg hx0, norm_eq_abs, abs_mul, abs_mul]
        calc |χ ε x| * |q100 x| * |x 0 ^ 2 * (x 1 ^ 2 - x 0 ^ 2) / (r2 x ^ 3 * L x ^ 2)|
            ≤ 1 * 1 * (1 / (r2 x * L x ^ 2)) := by gcongr
          _ = 1 / (r2 x * L x ^ 2) := by ring
          _ ≤ |1 / (r2 x * L x ^ 2)| := le_abs_self _
    have hint_t2 : IntegrableOn (q114 N) Ω :=
      q22.mono' (q115 N).aestronglyMeasurable
        (hint_t2_bound.mono fun x hx => by
          by_cases hx0 : r2 x = 0
          · simpa [f₀, hx0] using hx
          · have hr0 : 0 < r2 x := lt_of_le_of_ne (q1 x) (Ne.symm hx0)
            have hL0 : 0 ≤ f₀ x := by
              rw [f₀, if_neg hx0]
              exact div_nonneg one_pos.le (mul_nonneg hr0.le (sq_nonneg _))
            rwa [abs_of_nonneg hL0] at hx)
    have hsplit_uc : ∀ x ∈ Ω, partialDeriv 2 0 uc x * q106 N x = q113 N x + q114 N x := by
      intro x hxΩ
      by_cases hx : x ∈ tsupport (q106 N)
      · have hxS := ht_in_S x hx
        have hr0 : 0 < r2 x := lt_trans (by positivity) hxS.1
        have hr1 : r2 x < 1 / 4 := lt_trans hxS.2 hR1
        have hdu : partialDeriv 2 0 uc x = partialDeriv 2 0 u x :=
          q32 hS_open (fun y hy => (hS_eq y hy).1) 0 hxS
        have hL : 0 < L x := lt_trans (log_pos (by norm_num)) (q12 hr0 hr1)
        have hLne : L x ≠ 0 := hL.ne'
        have hrne : r2 x ≠ 0 := hr0.ne'
        rw [hdu, q70 hr0 hr1, q106, if_neg hrne, q113, if_neg hrne, q114, if_neg hrne]
        field_simp
      · have hzero : q106 N x = 0 := image_eq_zero_of_notMem_tsupport hx
        by_cases hx0 : r2 x = 0
        · simp [hzero, q113, q114, hx0]
        · have hzero' : χ ((1 : ℝ) / (N + 8)) x * q100 x * ((x 1 ^ 2 - x 0 ^ 2) / r2 x) = 0 := by
            simpa [q106, hx0] using hzero
          rcases mul_eq_zero.mp hzero' with hxy | hdiv
          · rcases mul_eq_zero.mp hxy with hχ0 | hη0
            · simp only [hzero, q113, q114, if_neg hx0]
              rw [hχ0]; ring
            · simp only [hzero, q113, q114, if_neg hx0]
              rw [hη0]; ring
          · have hsq : x 1 ^ 2 - x 0 ^ 2 = 0 := by
              have := div_eq_zero_iff.mp hdiv
              exact this.resolve_right hx0
            simp only [hzero, q113, q114, if_neg hx0]
            rw [hsq]; ring
    have hterm1_eq : ∀ x ∈ Ω, q113 N x = partialDeriv 2 0 uc x * q106 N x - q114 N x :=
      fun x hxΩ => by linarith [hsplit_uc x hxΩ]
    have hint_t1 : IntegrableOn (q113 N) Ω := by
      refine (hint_uc.sub hint_t2).congr_fun (fun x hx => (hterm1_eq x hx).symm) q7.measurableSet
    have hterm1_nonneg : ∀ x ∈ Ω, 0 ≤ q113 N x := by
      intro x hxΩ
      by_cases hx0 : r2 x = 0
      · simp [q113, hx0]
      · have hr0 : 0 < r2 x := lt_of_le_of_ne (q1 x) (Ne.symm hx0)
        have hr1 : r2 x < 1 / 4 := by
          simp only [Ω, mem_ofPred_eq] at hxΩ; norm_num at hxΩ; exact hxΩ
        have hL : 0 < L x := lt_trans (log_pos (by norm_num)) (q12 hr0 hr1)
        rw [q113, if_neg hx0]
        have hχ := q48 ((1 : ℝ) / (N + 8)) x
        have hη := q101 x
        positivity
    have ht2_le : |∫ x in Ω, q114 N x| ≤ C_f := by
      calc |∫ x in Ω, q114 N x|
          = ‖∫ x in Ω, q114 N x‖ := (norm_eq_abs _).symm
        _ ≤ ∫ x in Ω, ‖q114 N x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ω, |f₀ x| := integral_mono_ae hint_t2.norm q22.abs hint_t2_bound
    have hsum_int : (∫ x in Ω, q113 N x) = (∫ x in Ω, g 0 x * q106 N x) - ∫ x in Ω, q114 N x := by
      rw [hibp_g]
      have hsub : (∫ x in Ω, partialDeriv 2 0 uc x * q106 N x - q114 N x) =
          (∫ x in Ω, partialDeriv 2 0 uc x * q106 N x) - ∫ x in Ω, q114 N x :=
        integral_sub hint_uc hint_t2
      rw [← hsub]
      exact setIntegral_congr_fun q7.measurableSet fun x hx => hterm1_eq x hx
    refine ⟨hint_t1, hterm1_nonneg, ?_⟩
    linarith [abs_le.mp hg_le, abs_le.mp ht2_le]
  -- Now choose M large so harmonic sum exceeds C_g + C_f
  have hnot_sum : ¬ Summable (fun k : ℕ => (1 : ℝ) / (k + 1)) := by
    intro hsum
    have hnat : Summable (fun n : ℕ => (n : ℝ)⁻¹) := by
      rw [← summable_nat_add_iff (k := 1)]
      simpa [Nat.cast_add, Nat.cast_one, one_div] using hsum
    exact not_summable_natCast_inv hnat
  have htend_harm : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, (1 : ℝ) / (k + 1)) atTop atTop :=
    not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => by positivity) |>.mp hnot_sum
  let c0 : ℝ := 9 / (4096 * log 2)
  have hc0_pos : 0 < c0 := by
    have : 0 < log 2 := log_pos (by norm_num)
    positivity
  have htarget_div : ∃ M : ℕ, C_g + C_f < c0 * ∑ k ∈ Finset.Icc 3 (M + 3), (1 : ℝ) / (k + 1) := by
    let B0 : ℝ := ∑ k ∈ Finset.range 3, (1 : ℝ) / (k + 1)
    have hgt := (htend_harm.eventually_gt_atTop ((C_g + C_f) / c0 + B0)).exists
    obtain ⟨M0, hM0⟩ := hgt
    refine ⟨M0, ?_⟩
    have hsum_split : ∑ k ∈ Finset.range (M0 + 4), (1 : ℝ) / (k + 1) =
        B0 + ∑ k ∈ Finset.Icc 3 (M0 + 3), (1 : ℝ) / (k + 1) := by
      have hdisj : Disjoint (Finset.range 3) (Finset.Icc 3 (M0 + 3)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Icc] at hx2; omega
      have hunion : Finset.range 3 ∪ Finset.Icc 3 (M0 + 3) = Finset.range (M0 + 4) := by
        ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
      rw [← hunion, Finset.sum_union hdisj]
    have hmono : ∑ k ∈ Finset.range M0, (1 : ℝ) / (k + 1) ≤
        ∑ k ∈ Finset.range (M0 + 4), (1 : ℝ) / (k + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by positivity
    have hlt : (C_g + C_f) / c0 < ∑ k ∈ Finset.Icc 3 (M0 + 3), (1 : ℝ) / (k + 1) := by linarith
    exact (div_lt_iff₀' hc0_pos).mp hlt
  obtain ⟨M, hM⟩ := htarget_div
  let N : ℕ := Nat.ceil ((2 : ℝ) ^ (M + 3) * 4)
  have hN_ge : (2 : ℝ) ^ (M + 3) * 4 ≤ (N + 8 : ℝ) := by
    have := Nat.le_ceil ((2 : ℝ) ^ (M + 3) * 4)
    linarith
  obtain ⟨hint_t1, hterm1_nonneg, hterm1_le⟩ := hterm1_bound N
  have hbox_sub : ∀ k ∈ Finset.Icc 3 (M + 3), q116 k ⊆ Ω := by
    intro k hk x hx
    rw [Finset.mem_Icc] at hk
    have hx0 : x 0 ^ 2 ≤ (9 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by
      calc x 0 ^ 2 ≤ ((3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k) ^ 2 := by
            nlinarith [hx.1, hx.2.1, show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ k by positivity]
        _ = (9 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have hx1 : x 1 ^ 2 ≤ (1 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by
      calc x 1 ^ 2 ≤ ((1 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k) ^ 2 := by nlinarith [hx.2.2.1, hx.2.2.2]
        _ = (1 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have hr2_le : r2 x ≤ (10 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by unfold r2; linarith
    have h4_le : (4⁻¹ : ℝ) ^ k ≤ (4⁻¹ : ℝ) ^ 3 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hk.1
    simp only [Ω, mem_ofPred_eq]
    linarith
  have hbox_lower : ∀ k ∈ Finset.Icc 3 (M + 3),
      c0 / (k + 1 : ℝ) ≤ ∫ x in q116 k, q113 N x := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hpt : ∀ x ∈ q116 k,
        (9 / (256 * log 2)) * ((4 : ℝ) ^ k / (k + 1 : ℝ)) ≤ q113 N x := by
      intro x hx
      have hx0_sq_ge : (1 / 4 : ℝ) * (4⁻¹ : ℝ) ^ k ≤ x 0 ^ 2 := by
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ k := by positivity
        calc (1 / 4 : ℝ) * (4⁻¹ : ℝ) ^ k
            = ((1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ k) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
          _ ≤ x 0 ^ 2 := by nlinarith [hx.1]
      have hx0_sq_le : x 0 ^ 2 ≤ (9 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by
        calc x 0 ^ 2 ≤ ((3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k) ^ 2 := by
              nlinarith [hx.1, hx.2.1, show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ k by positivity]
          _ = (9 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by
              rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      have hx1_sq_le : x 1 ^ 2 ≤ (1 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by
        calc x 1 ^ 2 ≤ ((1 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k) ^ 2 := by nlinarith [hx.2.2.1, hx.2.2.2]
          _ = (1 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by
              rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      have hr2_ge : (1 / 4 : ℝ) * (4⁻¹ : ℝ) ^ k ≤ r2 x := by
        unfold r2; linarith [sq_nonneg (x 1)]
      have hr2_le : r2 x ≤ (10 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by unfold r2; linarith
      have hr0 : 0 < r2 x := lt_of_lt_of_le (by positivity) hr2_ge
      have h4_le : (4⁻¹ : ℝ) ^ k ≤ (4⁻¹ : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hk.1
      have hη : q100 x = 1 := q103 (by linarith)
      have hε_le_k : 4 * ((1 : ℝ) / (N + 8)) ≤ (2⁻¹ : ℝ) ^ k := by
        have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (M + 3) :=
          pow_le_pow_right₀ (by norm_num) hk.2
        have hmul : (2 : ℝ) ^ k * 4 ≤ (N + 8 : ℝ) := by linarith
        rw [inv_pow]
        have hdiv : 4 / (N + 8 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ := by
          rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
          linarith
        calc 4 * ((1 : ℝ) / (N + 8)) = 4 / (N + 8 : ℝ) := by ring
          _ ≤ ((2 : ℝ) ^ k)⁻¹ := hdiv
      have hχ : χ ((1 : ℝ) / (N + 8)) x = 1 := by
        apply q52 (by positivity)
        have hsq : 16 * ((1 : ℝ) / (N + 8)) ^ 2 ≤ (4⁻¹ : ℝ) ^ k := by
          calc 16 * ((1 : ℝ) / (N + 8)) ^ 2 = (4 * ((1 : ℝ) / (N + 8))) ^ 2 := by ring
            _ ≤ ((2⁻¹ : ℝ) ^ k) ^ 2 := by
                nlinarith [hε_le_k, show (0 : ℝ) ≤ (1 : ℝ) / (N + 8) by positivity,
                  show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ k by positivity]
            _ = (4⁻¹ : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        linarith
      have hdiff_ge : (3 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k ≤ x 0 ^ 2 - x 1 ^ 2 := by linarith
      have hsq_diff : (9 / 256 : ℝ) * (4⁻¹ : ℝ) ^ (2 * k) ≤ (x 1 ^ 2 - x 0 ^ 2) ^ 2 := by
        have h1 : (3 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k ≤ -(x 1 ^ 2 - x 0 ^ 2) := by linarith
        calc (9 / 256 : ℝ) * (4⁻¹ : ℝ) ^ (2 * k)
            = ((3 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm k 2]; norm_num
          _ ≤ (-(x 1 ^ 2 - x 0 ^ 2)) ^ 2 := by nlinarith
          _ = (x 1 ^ 2 - x 0 ^ 2) ^ 2 := neg_sq _
      have hr3_le : r2 x ^ 3 ≤ (4⁻¹ : ℝ) ^ (3 * k) := by
        have hle1 : r2 x ≤ (4⁻¹ : ℝ) ^ k := by linarith
        calc r2 x ^ 3 ≤ ((4⁻¹ : ℝ) ^ k) ^ 3 := pow_le_pow_left₀ hr0.le hle1 3
          _ = (4⁻¹ : ℝ) ^ (3 * k) := by rw [← pow_mul, mul_comm]
      have hL_pos : 0 < L x :=
        lt_trans (log_pos (by norm_num)) (q12 hr0 (by linarith))
      have hL_le : L x ≤ (k + 1 : ℝ) * log 2 := by
        have hlog := q14 (by positivity : (0 : ℝ) < (1 / 4 : ℝ) * (4⁻¹ : ℝ) ^ k) hr2_ge
        have hpow_log : -(1 / 2 : ℝ) * log ((1 / 4 : ℝ) * (4⁻¹ : ℝ) ^ k) =
            (k + 1 : ℝ) * log 2 := by
          rw [log_mul (by norm_num) (by positivity), log_pow,
            show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, log_zpow,
            show (4⁻¹ : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, log_zpow]
          push_cast; ring
        linarith
      rw [q113, if_neg hr0.ne', hχ, hη, one_mul, one_mul]
      calc (9 / (256 * log 2)) * ((4 : ℝ) ^ k / (k + 1 : ℝ))
          = ((9 / 256 : ℝ) * (4⁻¹ : ℝ) ^ (2 * k)) / ((4⁻¹ : ℝ) ^ (3 * k) * ((k + 1 : ℝ) * log 2)) := by
            have hinv : (4⁻¹ : ℝ) ^ (2 * k) / (4⁻¹ : ℝ) ^ (3 * k) = (4 : ℝ) ^ k := by
              rw [inv_pow, inv_pow, div_eq_mul_inv, inv_inv, show 3 * k = 2 * k + k by omega, pow_add]
              have h4ne : ((4 : ℝ) ^ (2 * k)) ≠ 0 := by positivity
              field_simp
            have h43 : ((4⁻¹ : ℝ) ^ (3 * k)) ≠ 0 := by positivity
            have hlog2ne : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
            have hk1ne : (k + 1 : ℝ) ≠ 0 := by positivity
            calc (9 / (256 * log 2)) * ((4 : ℝ) ^ k / (k + 1 : ℝ))
                = (9 / (256 * log 2)) * (((4⁻¹ : ℝ) ^ (2 * k) / (4⁻¹ : ℝ) ^ (3 * k)) / (k + 1 : ℝ)) := by
                  rw [hinv]
              _ = _ := by field_simp
        _ ≤ (x 1 ^ 2 - x 0 ^ 2) ^ 2 / (r2 x ^ 3 * L x) := by gcongr
    let mval : ℝ := (9 / (256 * log 2)) * ((4 : ℝ) ^ k / (k + 1 : ℝ))
    have hfin : volume (q116 k) < ⊤ := by rw [q118]; exact ENNReal.ofReal_lt_top
    have hint_c : IntegrableOn (fun _ : F2 => mval) (q116 k) := integrableOn_const hfin.ne
    have hmono_int : (∫ _ in q116 k, mval) ≤ ∫ x in q116 k, q113 N x :=
      setIntegral_mono_on hint_c (hint_t1.mono_set (hbox_sub k (Finset.mem_Icc.mpr hk)))
        (q117 k) hpt
    have hvol_real : volume.real (q116 k) = (1 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by
      rw [Measure.real, q118, ENNReal.toReal_ofReal (by positivity)]
    have hconst_eq : (∫ _ in q116 k, mval) = c0 / (k + 1 : ℝ) := by
      simp only [setIntegral_const, smul_eq_mul, hvol_real]
      dsimp only [mval, c0]
      have h41 : (4⁻¹ : ℝ) ^ k * (4 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      calc ((1 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k) * ((9 / (256 * log 2)) * ((4 : ℝ) ^ k / (k + 1 : ℝ)))
          = (9 / (4096 * log 2)) * (((4⁻¹ : ℝ) ^ k * (4 : ℝ) ^ k) / (k + 1 : ℝ)) := by ring
        _ = (9 / (4096 * log 2)) / (k + 1 : ℝ) := by rw [h41]; ring
    linarith
  have hsum_box : c0 * (∑ k ∈ Finset.Icc 3 (M + 3), (1 : ℝ) / (k + 1)) ≤
      ∫ x in Ω, q113 N x := by
    have hunion_sub : (⋃ k ∈ Finset.Icc 3 (M + 3), q116 k) ⊆ Ω := by
      intro x hx
      rw [mem_iUnion₂] at hx
      obtain ⟨k, hk, hxk⟩ := hx
      exact hbox_sub k hk hxk
    have hmono : (∫ x in ⋃ k ∈ Finset.Icc 3 (M + 3), q116 k, q113 N x) ≤
        ∫ x in Ω, q113 N x :=
      setIntegral_mono_set hint_t1
        ((ae_restrict_iff' q7.measurableSet).mpr (ae_of_all _ hterm1_nonneg))
        hunion_sub.eventuallyLE
    have hbi : (∫ x in ⋃ k ∈ Finset.Icc 3 (M + 3), q116 k, q113 N x) =
        ∑ k ∈ Finset.Icc 3 (M + 3), ∫ x in q116 k, q113 N x :=
      integral_biUnion_finset (Finset.Icc 3 (M + 3))
        (fun k _ => q117 k)
        (q119.subset (fun k hk => by simp only [Finset.coe_Icc, mem_Icc] at hk; exact hk.1))
        (fun k hk => hint_t1.mono_set (hbox_sub k hk))
    calc c0 * (∑ k ∈ Finset.Icc 3 (M + 3), (1 : ℝ) / (k + 1))
        = ∑ k ∈ Finset.Icc 3 (M + 3), c0 / (k + 1 : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k ∈ Finset.Icc 3 (M + 3), ∫ x in q116 k, q113 N x :=
          Finset.sum_le_sum fun k hk => hbox_lower k hk
      _ = ∫ x in ⋃ k ∈ Finset.Icc 3 (M + 3), q116 k, q113 N x := hbi.symm
      _ ≤ ∫ x in Ω, q113 N x := hmono
  linarith

end OMA.P_mo_258090

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258090.main) :=
  OMA.P_mo_258090.main_disproof
