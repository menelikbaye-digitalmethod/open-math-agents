import OMAStatements.S_mo_480236

/-!
# Proof of mo-480236

We refute `OMA.S_mo_480236.main` in dimension `d = 3` (`E := EuclideanSpace ℝ (Fin 3)`),
where `2 * d / (d + 2) = 6 / 5`.

Define the radial, even, nonnegative function `u₀ : E -> R` supported on `{0 < ||xi|| <= 1/4}` by
`u₀ xi = ||xi|| ^ (-5/2) * (-log ||xi||) ^ (-5/6)`, set `u xi := (u₀ xi : C)` and `f := F^- u`.
Partitioning `{0 < ||xi|| <= 1/4}` into dyadic shells `S k = {(1/2)^(k+1) < ||xi|| <= (1/2)^k}`
(`k >= 2`) and embedding disjoint cuboids `Q k subset S k` of volume `(1/6)^3 * 2^(-3k)` yields:
1. `u` and `xi -> ||xi|| * ||u xi||` lie in `L^1(E)` (geometric sum `2^(-k/2)`), so `f in C^1` and
   `f x -> 0` as `x -> cocompact` by the Riemann-Lebesgue lemma.
2. `xi -> ||xi|| * ||u xi||` lies in `L^2(E)` (`sum k^(-5/3) < inf`), so each partial derivative
   of `f` is the inverse Fourier transform of an `L^1 cap L^2` function; using the `L^2` Fourier
   isometry via tempered distributions, `fderiv R f in L^2(E)`.
3. On `Q k` (`k >= 2`), `u₀ xi ^ (6/5) * vol(Q k) >= c / (k + 1)`, so `sum 1/(k+1) = inf` gives
   `not MemLp u (6/5)`.
4. Fubini + Fourier inversion on Schwartz space gives `int (F phi) * f = int phi * u`.
-/

namespace OMA.P_mo_480236

open MeasureTheory Filter Complex Real
open scoped FourierTransform SchwartzMap Topology ENNReal RealInnerProductSpace ContDiff

private abbrev E := EuclideanSpace ℝ (Fin 3)

private noncomputable def u₀ (ξ : E) : ℝ :=
  if 0 < ‖ξ‖ ∧ ‖ξ‖ ≤ (1 / 4 : ℝ) then
    ‖ξ‖ ^ (-(5 / 2 : ℝ)) * (-Real.log ‖ξ‖) ^ (-(5 / 6 : ℝ))
  else 0

private noncomputable def u (ξ : E) : ℂ := (u₀ ξ : ℂ)

private noncomputable def f (x : E) : ℂ := 𝓕⁻ u x

private lemma u₀_nonneg (ξ : E) : 0 ≤ u₀ ξ := by
  dsimp [u₀]
  split_ifs with h
  · have hlog : Real.log ‖ξ‖ ≤ Real.log (1 / 4 : ℝ) := Real.log_le_log h.1 h.2
    have hlog4 : Real.log (1 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hneglog : 0 ≤ -Real.log ‖ξ‖ := by linarith
    positivity
  · exact le_rfl

private lemma u_norm_eq (ξ : E) : ‖u ξ‖ = u₀ ξ := by
  dsimp [u]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (u₀_nonneg ξ)]

private lemma measurable_u₀ : Measurable u₀ := by
  have hs : MeasurableSet {ξ : E | 0 < ‖ξ‖ ∧ ‖ξ‖ ≤ (1 / 4 : ℝ)} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  refine Measurable.ite hs ?_ measurable_const
  exact (measurable_norm.pow_const _).mul
    ((Real.measurable_log.comp measurable_norm).neg.pow_const _)

private lemma measurable_u : Measurable u :=
  Complex.continuous_ofReal.measurable.comp measurable_u₀

private def S (k : ℕ) : Set E :=
  {ξ : E | (1 / 2 : ℝ) ^ (k + 1) < ‖ξ‖ ∧ ‖ξ‖ ≤ (1 / 2 : ℝ) ^ k}

private def Q (k : ℕ) : Set E :=
  {ξ : E | ∀ i : Fin 3,
    (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ k < ξ i ∧ ξ i < (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k}

private lemma measurableSet_S (k : ℕ) : MeasurableSet (S k) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

private lemma measurableSet_Q (k : ℕ) : MeasurableSet (Q k) := by
  have hQ : Q k = ⋂ i : Fin 3,
      (fun ξ : E => ξ i) ⁻¹' Set.Ioo ((1 / 3 : ℝ) * (1 / 2 : ℝ) ^ k)
        ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) := by
    ext ξ
    simp [Q]
  rw [hQ]
  refine MeasurableSet.iInter fun i => measurableSet_preimage ?_ measurableSet_Ioo
  exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable

private lemma Q_subset_S (k : ℕ) : Q k ⊆ S k := by
  intro ξ hξ
  have hr : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hsq : ‖ξ‖ ^ 2 = ∑ i : Fin 3, (ξ i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hlo : ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 < ‖ξ‖ ^ 2 := by
    have hsum : ∑ i : Fin 3, ((1 / 3 : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 < ∑ i : Fin 3, (ξ i) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by
        have hi := hξ i
        nlinarith [hi.1, hi.2]
    calc
      ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
          rw [pow_succ]; ring
      _ < (1 / 3 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by nlinarith [sq_pos_of_pos hr]
      _ = ∑ _i : Fin 3, ((1 / 3 : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 := by
          simp; ring
      _ < ‖ξ‖ ^ 2 := hsq ▸ hsum
  have hhi : ‖ξ‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := by
    have hsum : ∑ i : Fin 3, (ξ i) ^ 2 ≤ ∑ _i : Fin 3, ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 :=
      Finset.sum_le_sum fun i _ => by
        have hi := hξ i
        nlinarith [hi.1, hi.2]
    calc
      ‖ξ‖ ^ 2 ≤ ∑ _i : Fin 3, ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 := hsq ▸ hsum
      _ = (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by simp; ring
      _ ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := by nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ k)]
  refine ⟨?_, ?_⟩
  · nlinarith [norm_nonneg ξ, pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 1)]
  · nlinarith [norm_nonneg ξ, hr]

private lemma Q_pairwiseDisjoint : Pairwise (fun i j => Disjoint (Q (i + 2)) (Q (j + 2))) := by
  intro i j hij
  wlog hij_lt : i < j
  · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt hij_lt) hij.symm)).symm
  rw [Set.disjoint_left]
  intro ξ hi hj
  have hSi := Q_subset_S (i + 2) hi
  have hSj := Q_subset_S (j + 2) hj
  have hpow : (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2 : ℝ) ^ (i + 2 + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith [hSi.1, hSj.2]

private lemma mem_S_of_pos_le {ξ : E} (h0 : 0 < ‖ξ‖) (hle : ‖ξ‖ ≤ (1 / 4 : ℝ)) :
    ∃ k : ℕ, ξ ∈ S (k + 2) := by
  classical
  have hex : ∃ n : ℕ, 2 ≤ n ∧ (1 / 2 : ℝ) ^ (n + 1) < ‖ξ‖ := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one h0 (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨m + 2, by omega, ?_⟩
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hm
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  have hk2 : 2 ≤ k := hk_spec.1
  have hupper : ‖ξ‖ ≤ (1 / 2 : ℝ) ^ k := by
    by_cases hk_eq : k = 2
    · rw [hk_eq]
      linarith
    · have hk1 : 2 ≤ k - 1 := by omega
      have hmin := Nat.find_min hex (show k - 1 < k by omega)
      have hnot : ¬ (1 / 2 : ℝ) ^ (k - 1 + 1) < ‖ξ‖ := fun h => hmin ⟨hk1, h⟩
      rw [Nat.sub_add_cancel (by omega)] at hnot
      exact le_of_not_gt hnot
  refine ⟨k - 2, ?_⟩
  rw [Nat.sub_add_cancel hk2]
  exact ⟨hk_spec.2, hupper⟩

private noncomputable def ballConst : ℝ :=
  √π ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)

private lemma volume_S_le (k : ℕ) :
    volume (S k) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (3 * k)) * ENNReal.ofReal ballConst := by
  have hsub : S k ⊆ Metric.closedBall (0 : E) ((1 / 2 : ℝ) ^ k) := fun ξ hξ => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hξ.2
  calc
    volume (S k) ≤ volume (Metric.closedBall (0 : E) ((1 / 2 : ℝ) ^ k)) := measure_mono hsub
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ^ 3 * ENNReal.ofReal ballConst := by
        simpa [ballConst] using EuclideanSpace.volume_closedBall (Fin 3) 0 ((1 / 2 : ℝ) ^ k)
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (3 * k)) * ENNReal.ofReal ballConst := by
        rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm k 3]

private lemma volume_Q_eq (k : ℕ) :
    volume (Q k) = ENNReal.ofReal ((1 / 216 : ℝ) * (1 / 2 : ℝ) ^ (3 * k)) := by
  have hmp : MeasurePreserving (@WithLp.toLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  rw [← hmp.measure_preimage (measurableSet_Q k).nullMeasurableSet]
  have hpre :
      (@WithLp.toLp 2 (Fin 3 → ℝ)) ⁻¹' Q k =
        Set.pi Set.univ (fun _ : Fin 3 =>
          Set.Ioo ((1 / 3 : ℝ) * (1 / 2 : ℝ) ^ k) ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k)) := by
    ext x
    simp [Q]
  rw [hpre, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi, Finset.prod_const, Finset.card_fin,
    Real.volume_Ioo]
  have hnn : 0 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k - (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ k := by
    have hr : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    linarith
  rw [← ENNReal.ofReal_pow hnn]
  congr 1
  rw [mul_comm 3 k, pow_mul]
  ring

private lemma inv_two_pow_rpow (m : ℕ) (a : ℝ) :
    ((1 / 2 : ℝ) ^ m) ^ a = (2 : ℝ) ^ (-a * (m : ℝ)) := by
  rw [← Real.rpow_natCast (1 / 2 : ℝ) m, ← Real.rpow_mul (by norm_num),
    one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_mul]
  ring_nf

private lemma two_pow_three_mul_cancel (m : ℕ) :
    (1 / 2 : ℝ) ^ (3 * m) * (2 : ℝ) ^ (3 * (m : ℝ)) = 1 := by
  rw [← Real.rpow_natCast (1 / 2 : ℝ) (3 * m), Nat.cast_mul, Nat.cast_ofNat,
    one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
    ← Real.rpow_add zero_lt_two]
  simp

private lemma shell_log_bounds {k : ℕ} (hk : 2 ≤ k) {ξ : E} (hξ : ξ ∈ S k) :
    0 < ‖ξ‖ ∧ ‖ξ‖ ≤ (1 / 4 : ℝ) ∧
      (k : ℝ) * Real.log 2 ≤ -Real.log ‖ξ‖ ∧
      -Real.log ‖ξ‖ ≤ ((k : ℝ) + 1) * Real.log 2 := by
  have hpos : 0 < ‖ξ‖ := lt_trans (by positivity) hξ.1
  have hle14 : ‖ξ‖ ≤ (1 / 4 : ℝ) :=
    hξ.2.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans (by norm_num))
  have hlog1 : Real.log ((1 / 2 : ℝ) ^ (k + 1)) < Real.log ‖ξ‖ :=
    Real.log_lt_log (by positivity) hξ.1
  have hlog2 : Real.log ‖ξ‖ ≤ Real.log ((1 / 2 : ℝ) ^ k) :=
    Real.log_le_log hpos hξ.2
  have hpow_log : ∀ m : ℕ, Real.log ((1 / 2 : ℝ) ^ m) = -(m : ℝ) * Real.log 2 := fun m => by
    rw [Real.log_pow, one_div, Real.log_inv]
    ring
  rw [hpow_log (k + 1), Nat.cast_add, Nat.cast_one] at hlog1
  rw [hpow_log k] at hlog2
  exact ⟨hpos, hle14, by linarith, by linarith⟩

private lemma u₀_le_on_S {k : ℕ} (hk : 2 ≤ k) {ξ : E} (hξ : ξ ∈ S k) :
    u₀ ξ ≤ (2 : ℝ) ^ (5 / 2 : ℝ) * (2 * Real.log 2) ^ (-(5 / 6 : ℝ)) *
      ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ k := by
  obtain ⟨hpos, hle14, hlog_lo, _⟩ := shell_log_bounds hk hξ
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrpow1 : ‖ξ‖ ^ (-(5 / 2 : ℝ)) ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ (-(5 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (pow_pos (by norm_num) (k + 1)) hξ.1.le (by norm_num)
  have hrpow1_eq : ((1 / 2 : ℝ) ^ (k + 1)) ^ (-(5 / 2 : ℝ)) =
      (2 : ℝ) ^ (5 / 2 : ℝ) * ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ k := by
    rw [inv_two_pow_rpow]
    push_cast
    rw [neg_neg, mul_add, mul_one, Real.rpow_add zero_lt_two,
      Real.rpow_mul zero_le_two, Real.rpow_natCast]
    ring
  have hrpow2 : (-Real.log ‖ξ‖) ^ (-(5 / 6 : ℝ)) ≤ (2 * Real.log 2) ^ (-(5 / 6 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos zero_lt_two hlog2_pos)
      (le_trans (by nlinarith) hlog_lo) (by norm_num)
  have hu : u₀ ξ = ‖ξ‖ ^ (-(5 / 2 : ℝ)) * (-Real.log ‖ξ‖) ^ (-(5 / 6 : ℝ)) := by
    rw [u₀, if_pos ⟨hpos, hle14⟩]
  rw [hu]
  calc
    ‖ξ‖ ^ (-(5 / 2 : ℝ)) * (-Real.log ‖ξ‖) ^ (-(5 / 6 : ℝ))
        ≤ (((1 / 2 : ℝ) ^ (k + 1)) ^ (-(5 / 2 : ℝ))) * (2 * Real.log 2) ^ (-(5 / 6 : ℝ)) :=
          mul_le_mul hrpow1 hrpow2 (Real.rpow_nonneg (by nlinarith) _) (by positivity)
    _ = (2 : ℝ) ^ (5 / 2 : ℝ) * (2 * Real.log 2) ^ (-(5 / 6 : ℝ)) *
          ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ k := by
          rw [hrpow1_eq]
          ring

private lemma mul_u₀_sq_le_on_S {k : ℕ} (hk : 2 ≤ k) {ξ : E} (hξ : ξ ∈ S k) :
    (‖ξ‖ * u₀ ξ) ^ 2 ≤ 8 * (Real.log 2) ^ (-(5 / 3 : ℝ)) *
      (2 : ℝ) ^ (3 * (k : ℝ)) * (k : ℝ) ^ (-(5 / 3 : ℝ)) := by
  obtain ⟨hpos, hle14, hlog_lo, _⟩ := shell_log_bounds hk hξ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hk)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu : u₀ ξ = ‖ξ‖ ^ (-(5 / 2 : ℝ)) * (-Real.log ‖ξ‖) ^ (-(5 / 6 : ℝ)) := by
    rw [u₀, if_pos ⟨hpos, hle14⟩]
  have hrpow1 : ‖ξ‖ * ‖ξ‖ ^ (-(5 / 2 : ℝ)) = ‖ξ‖ ^ (-(3 / 2 : ℝ)) := by
    nth_rw 1 [← Real.rpow_one ‖ξ‖]
    rw [← Real.rpow_add hpos]
    norm_num
  have h1 : ‖ξ‖ ^ (-(3 / 2 : ℝ)) ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (pow_pos (by norm_num) (k + 1)) hξ.1.le (by norm_num)
  have h2 : (-Real.log ‖ξ‖) ^ (-(5 / 6 : ℝ)) ≤ ((k : ℝ) * Real.log 2) ^ (-(5 / 6 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hk_pos hlog2_pos) hlog_lo (by norm_num)
  have hlog_nonneg : 0 ≤ -Real.log ‖ξ‖ :=
    (mul_pos hk_pos hlog2_pos).le.trans hlog_lo
  have hprod_nonneg : 0 ≤ ‖ξ‖ * u₀ ξ := by
    rw [hu, ← mul_assoc, hrpow1]
    exact mul_nonneg (Real.rpow_nonneg hpos.le _) (Real.rpow_nonneg hlog_nonneg _)
  have hprod : ‖ξ‖ * u₀ ξ ≤
      ((1 / 2 : ℝ) ^ (k + 1)) ^ (-(3 / 2 : ℝ)) * ((k : ℝ) * Real.log 2) ^ (-(5 / 6 : ℝ)) := by
    rw [hu, ← mul_assoc, hrpow1]
    exact mul_le_mul h1 h2 (Real.rpow_nonneg hlog_nonneg _)
      (Real.rpow_nonneg (pow_nonneg (by norm_num) _) _)
  have hsq : (‖ξ‖ * u₀ ξ) ^ 2 ≤
      (((1 / 2 : ℝ) ^ (k + 1)) ^ (-(3 / 2 : ℝ)) * ((k : ℝ) * Real.log 2) ^ (-(5 / 6 : ℝ))) ^ 2 :=
    pow_le_pow_left₀ hprod_nonneg hprod 2
  refine hsq.trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_natCast (_ ^ _),
    ← Real.rpow_mul (pow_nonneg (by norm_num) _),
    ← Real.rpow_mul (mul_nonneg hk_pos.le hlog2_pos.le)]
  have ha : ((1 / 2 : ℝ) ^ (k + 1)) ^ (-(3 / 2 : ℝ) * (2 : ℕ)) =
      8 * (2 : ℝ) ^ (3 * (k : ℝ)) := by
    rw [inv_two_pow_rpow]
    norm_num
    rw [mul_add, mul_one, Real.rpow_add zero_lt_two]
    norm_num
    ring
  have hb : ((k : ℝ) * Real.log 2) ^ (-(5 / 6 : ℝ) * (2 : ℕ)) =
      (Real.log 2) ^ (-(5 / 3 : ℝ)) * (k : ℝ) ^ (-(5 / 3 : ℝ)) := by
    rw [Real.mul_rpow hk_pos.le hlog2_pos.le]
    norm_num
    ring
  rw [ha, hb]
  ring

private lemma u₀_rpow_ge_on_Q {k : ℕ} (hk : 2 ≤ k) {ξ : E} (hξ : ξ ∈ Q k) :
    (2 : ℝ) ^ (3 * (k : ℝ)) * ((k : ℝ) + 1)⁻¹ * (Real.log 2)⁻¹ ≤ u₀ ξ ^ (6 / 5 : ℝ) := by
  have hS : ξ ∈ S k := Q_subset_S k hξ
  obtain ⟨hpos, hle14, hlog_lo, hlog_hi⟩ := shell_log_bounds hk hS
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hneglog_pos : 0 < -Real.log ‖ξ‖ :=
    lt_of_lt_of_le (mul_pos (by exact_mod_cast (lt_of_lt_of_le zero_lt_two hk)) hlog2_pos) hlog_lo
  have h1 : ((1 / 2 : ℝ) ^ k) ^ (-(5 / 2 : ℝ)) ≤ ‖ξ‖ ^ (-(5 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hpos hS.2 (by norm_num)
  have h2 : (((k : ℝ) + 1) * Real.log 2) ^ (-(5 / 6 : ℝ)) ≤ (-Real.log ‖ξ‖) ^ (-(5 / 6 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hneglog_pos hlog_hi (by norm_num)
  have hprod : ((1 / 2 : ℝ) ^ k) ^ (-(5 / 2 : ℝ)) *
        (((k : ℝ) + 1) * Real.log 2) ^ (-(5 / 6 : ℝ)) ≤ u₀ ξ := by
    have hu : u₀ ξ = ‖ξ‖ ^ (-(5 / 2 : ℝ)) * (-Real.log ‖ξ‖) ^ (-(5 / 6 : ℝ)) := by
      rw [u₀, if_pos ⟨hpos, hle14⟩]
    rw [hu]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hrpow := Real.rpow_le_rpow (by positivity) hprod (by norm_num : (0 : ℝ) ≤ 6 / 5)
  refine le_trans ?_ hrpow
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (pow_nonneg (by norm_num) _),
    ← Real.rpow_mul (mul_nonneg (by positivity) hlog2_pos.le)]
  have ha : ((1 / 2 : ℝ) ^ k) ^ (-(5 / 2 : ℝ) * (6 / 5 : ℝ)) = (2 : ℝ) ^ (3 * (k : ℝ)) := by
    rw [inv_two_pow_rpow]
    norm_num
  have hb : (((k : ℝ) + 1) * Real.log 2) ^ (-(5 / 6 : ℝ) * (6 / 5 : ℝ)) =
      ((k : ℝ) + 1)⁻¹ * (Real.log 2)⁻¹ := by
    norm_num
    rw [Real.rpow_neg_one, mul_inv]
  rw [ha, hb]
  ring_nf
  exact le_rfl

private lemma lintegral_of_shell_bound {g : E → ℝ≥0∞}
    (hg_meas : Measurable g)
    (hg_supp : ∀ ξ, ¬ (0 < ‖ξ‖ ∧ ‖ξ‖ ≤ (1 / 4 : ℝ)) → g ξ = 0) :
    ∫⁻ ξ, g ξ ≤ ∑' k : ℕ, ∫⁻ ξ in S (k + 2), g ξ := by
  have hle : g ≤ fun ξ => ∑' k : ℕ, (S (k + 2)).indicator g ξ := by
    intro ξ
    by_cases hξ : 0 < ‖ξ‖ ∧ ‖ξ‖ ≤ (1 / 4 : ℝ)
    · obtain ⟨k, hk⟩ := mem_S_of_pos_le hξ.1 hξ.2
      calc
        g ξ = (S (k + 2)).indicator g ξ := (Set.indicator_of_mem hk g).symm
        _ ≤ ∑' j : ℕ, (S (j + 2)).indicator g ξ := ENNReal.le_tsum k
    · rw [hg_supp ξ hξ]
      exact bot_le
  calc
    ∫⁻ ξ, g ξ ≤ ∫⁻ ξ, ∑' k : ℕ, (S (k + 2)).indicator g ξ := lintegral_mono hle
    _ = ∑' k : ℕ, ∫⁻ ξ, (S (k + 2)).indicator g ξ :=
        lintegral_tsum fun k => (hg_meas.indicator (measurableSet_S (k + 2))).aemeasurable
    _ = ∑' k : ℕ, ∫⁻ ξ in S (k + 2), g ξ :=
        tsum_congr fun k => lintegral_indicator (measurableSet_S (k + 2)) g

private lemma integrable_u : Integrable u := by
  refine ⟨measurable_u.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  let C : ℝ := (2 : ℝ) ^ (5 / 2 : ℝ) * (2 * Real.log 2) ^ (-(5 / 6 : ℝ))
  have hC : 0 ≤ C := by positivity
  have hshell : ∫⁻ ξ, ‖u ξ‖ₑ ≤ ∑' k : ℕ, ∫⁻ ξ in S (k + 2), ‖u ξ‖ₑ := by
    refine lintegral_of_shell_bound measurable_u.enorm fun ξ hξ => ?_
    rw [u, u₀, if_neg hξ]
    simp
  have hterm : ∀ k : ℕ,
      ∫⁻ ξ in S (k + 2), ‖u ξ‖ₑ ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 2)) * ENNReal.ofReal ballConst := by
    intro k
    have hpt : ∀ ξ ∈ S (k + 2),
        ‖u ξ‖ₑ ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ (k + 2)) := by
      intro ξ hξ
      rw [← ofReal_norm, u_norm_eq]
      exact ENNReal.ofReal_le_ofReal (u₀_le_on_S (by omega) hξ)
    calc
      ∫⁻ ξ in S (k + 2), ‖u ξ‖ₑ
          ≤ ∫⁻ _ξ in S (k + 2), ENNReal.ofReal (C * ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ (k + 2)) :=
            setLIntegral_mono' (measurableSet_S (k + 2)) hpt
      _ = ENNReal.ofReal (C * ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ (k + 2)) * volume (S (k + 2)) :=
            setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ (k + 2)) *
            (ENNReal.ofReal ((1 / 2 : ℝ) ^ (3 * (k + 2))) * ENNReal.ofReal ballConst) := by
            gcongr
            exact volume_S_le (k + 2)
      _ = ENNReal.ofReal (C * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 2)) * ENNReal.ofReal ballConst := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have hpow : ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ (k + 2) * (1 / 2 : ℝ) ^ (3 * (k + 2)) =
              ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 2) := by
            rw [pow_mul (1 / 2 : ℝ) 3 (k + 2), ← mul_pow]
            congr 1
            rw [← Real.rpow_natCast (1 / 2 : ℝ) 3, one_div, Real.inv_rpow (by norm_num),
              ← Real.rpow_neg (by norm_num), ← Real.rpow_add zero_lt_two]
            norm_num
          rw [mul_assoc, hpow]
  have hsum : Summable (fun k : ℕ => C * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 2)) := by
    have hr : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    have hg := summable_geometric_of_lt_one (by positivity) hr
    simpa [pow_add] using ((hg.comp_injective (add_left_injective 2)).mul_left C)
  calc
    ∫⁻ ξ, ‖u ξ‖ₑ ≤ ∑' k : ℕ, ∫⁻ ξ in S (k + 2), ‖u ξ‖ₑ := hshell
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 2)) *
          ENNReal.ofReal ballConst := ENNReal.tsum_le_tsum hterm
    _ = (∑' k : ℕ, ENNReal.ofReal (C * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 2))) *
          ENNReal.ofReal ballConst := ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (∑' k : ℕ, C * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 2)) *
          ENNReal.ofReal ballConst := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma integrable_norm_mul_u : Integrable (fun ξ : E => ‖ξ‖ * ‖u ξ‖) := by
  refine (integrable_u.norm.const_mul (1 / 4 : ℝ)).mono' ?_ ?_
  · exact (continuous_norm.measurable.mul measurable_u.norm).aestronglyMeasurable
  · filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases h : 0 < ‖ξ‖ ∧ ‖ξ‖ ≤ (1 / 4 : ℝ)
    · exact mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)
    · rw [u, u₀, if_neg h]
      simp

private lemma memLp_two_norm_mul_u : MemLp (fun ξ : E => ‖ξ‖ * ‖u ξ‖) 2 volume := by
  have hm : AEStronglyMeasurable (fun ξ : E => ‖ξ‖ * ‖u ξ‖) volume :=
    (continuous_norm.measurable.mul measurable_u.norm).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ⟨hm.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  let C : ℝ := 8 * (Real.log 2) ^ (-(5 / 3 : ℝ))
  have hC : 0 ≤ C := by positivity
  have hm_sq : Measurable (fun ξ : E => ‖(‖ξ‖ * ‖u ξ‖) ^ 2‖ₑ) :=
    ((continuous_norm.measurable.mul measurable_u.norm).pow_const 2).enorm
  have hshell : ∫⁻ ξ, ‖(‖ξ‖ * ‖u ξ‖) ^ 2‖ₑ ≤
      ∑' k : ℕ, ∫⁻ ξ in S (k + 2), ‖(‖ξ‖ * ‖u ξ‖) ^ 2‖ₑ := by
    refine lintegral_of_shell_bound hm_sq fun ξ hξ => ?_
    rw [u, u₀, if_neg hξ]
    simp
  have hterm : ∀ k : ℕ,
      ∫⁻ ξ in S (k + 2), ‖(‖ξ‖ * ‖u ξ‖) ^ 2‖ₑ ≤
        ENNReal.ofReal (C * ((k + 2 : ℕ) : ℝ) ^ (-(5 / 3 : ℝ))) * ENNReal.ofReal ballConst := by
    intro k
    have hpt : ∀ ξ ∈ S (k + 2),
        ‖(‖ξ‖ * ‖u ξ‖) ^ 2‖ₑ ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (3 * ((k + 2 : ℕ) : ℝ)) *
            ((k + 2 : ℕ) : ℝ) ^ (-(5 / 3 : ℝ))) := by
      intro ξ hξ
      rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), u_norm_eq]
      exact ENNReal.ofReal_le_ofReal (mul_u₀_sq_le_on_S (by omega) hξ)
    calc
      ∫⁻ ξ in S (k + 2), ‖(‖ξ‖ * ‖u ξ‖) ^ 2‖ₑ
          ≤ ∫⁻ _ξ in S (k + 2), ENNReal.ofReal (C * (2 : ℝ) ^ (3 * ((k + 2 : ℕ) : ℝ)) *
              ((k + 2 : ℕ) : ℝ) ^ (-(5 / 3 : ℝ))) :=
            setLIntegral_mono' (measurableSet_S (k + 2)) hpt
      _ = ENNReal.ofReal (C * (2 : ℝ) ^ (3 * ((k + 2 : ℕ) : ℝ)) *
              ((k + 2 : ℕ) : ℝ) ^ (-(5 / 3 : ℝ))) * volume (S (k + 2)) :=
            setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (3 * ((k + 2 : ℕ) : ℝ)) *
              ((k + 2 : ℕ) : ℝ) ^ (-(5 / 3 : ℝ))) *
            (ENNReal.ofReal ((1 / 2 : ℝ) ^ (3 * (k + 2))) * ENNReal.ofReal ballConst) := by
            gcongr
            exact volume_S_le (k + 2)
      _ = ENNReal.ofReal (C * ((k + 2 : ℕ) : ℝ) ^ (-(5 / 3 : ℝ))) * ENNReal.ofReal ballConst := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          calc
            C * (2 : ℝ) ^ (3 * ((k + 2 : ℕ) : ℝ)) * ((k + 2 : ℕ) : ℝ) ^ (-(5 / 3 : ℝ)) *
                (1 / 2 : ℝ) ^ (3 * (k + 2))
                = C * ((1 / 2 : ℝ) ^ (3 * (k + 2)) * (2 : ℝ) ^ (3 * ((k + 2 : ℕ) : ℝ))) *
                    ((k + 2 : ℕ) : ℝ) ^ (-(5 / 3 : ℝ)) := by ring
            _ = C * ((k + 2 : ℕ) : ℝ) ^ (-(5 / 3 : ℝ)) := by
                rw [two_pow_three_mul_cancel (k + 2), mul_one]
  have hsum : Summable (fun k : ℕ => C * ((k + 2 : ℕ) : ℝ) ^ (-(5 / 3 : ℝ))) := by
    have hs := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 3)).comp_injective
      (add_left_injective 2)
    refine (hs.mul_left C).congr fun k => ?_
    dsimp [Function.comp_def]
    rw [← Real.rpow_neg (Nat.cast_nonneg (k + 2))]
  calc
    ∫⁻ ξ, ‖‖‖ξ‖ * ‖u ξ‖‖ ^ 2‖ₑ
        = ∫⁻ ξ, ‖(‖ξ‖ * ‖u ξ‖) ^ 2‖ₑ := by
          refine lintegral_congr fun ξ => ?_
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg ξ) (norm_nonneg (u ξ)))]
    _ ≤ ∑' k : ℕ, ∫⁻ ξ in S (k + 2), ‖(‖ξ‖ * ‖u ξ‖) ^ 2‖ₑ := hshell
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C * ((k + 2 : ℕ) : ℝ) ^ (-(5 / 3 : ℝ))) *
          ENNReal.ofReal ballConst := ENNReal.tsum_le_tsum hterm
    _ = (∑' k : ℕ, ENNReal.ofReal (C * ((k + 2 : ℕ) : ℝ) ^ (-(5 / 3 : ℝ)))) *
          ENNReal.ofReal ballConst := ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (∑' k : ℕ, C * ((k + 2 : ℕ) : ℝ) ^ (-(5 / 3 : ℝ))) *
          ENNReal.ofReal ballConst := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma memLp_two_fourier_of_integrable_memLp_two
    {g : E → ℂ} (hg1 : Integrable g) (hg2 : MemLp g 2 volume) :
    MemLp (𝓕 g) 2 volume := by
  let g₂ : Lp (α := E) ℂ 2 := hg2.toLp g
  let h₂ : Lp (α := E) ℂ 2 := 𝓕 g₂
  have hg_loc : LocallyIntegrable (𝓕 g) volume :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg1).locallyIntegrable
  have hh_loc : LocallyIntegrable (h₂ : E → ℂ) volume :=
    (Lp.memLp h₂).locallyIntegrable one_le_two
  have hae : (𝓕 g) =ᵐ[volume] (h₂ : E → ℂ) := by
    refine ae_eq_of_integral_contDiff_smul_eq hg_loc hh_loc fun φ hφ_sm hφ_cpt => ?_
    let ψ : 𝓢(E, ℂ) :=
      (hφ_cpt.comp_left rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ_sm)
    have hL : Continuous fun p : E × E => (innerₗ E) p.1 p.2 :=
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous₂
    have hflip :
        ∫ x, (𝓕 (ψ : E → ℂ)) x * g x = ∫ x, ψ x * (𝓕 g x) := by
      have hid := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
        Real.continuous_fourierChar hL (ψ : 𝓢(E, ℂ)).integrable hg1
      have hfl : (innerₗ E).flip = innerₗ E := by
        ext a b
        simp
      rw [hfl] at hid
      simpa [Real.fourier_eq, VectorFourier.fourierIntegral, smul_eq_mul] using hid
    have hright : ∫ x, φ x • (h₂ x) = ∫ x, ψ x * (𝓕 g x) := by
      calc
        ∫ x, φ x • (h₂ x) = ∫ x, ψ x • (h₂ x) := by
            refine integral_congr_ae (ae_of_all _ fun x => ?_)
            simp [ψ, Complex.real_smul]
        _ = ((h₂ : 𝓢'(E, ℂ)) ψ) := (Lp.toTemperedDistribution_apply h₂ ψ).symm
        _ = (𝓕 (g₂ : 𝓢'(E, ℂ))) ψ := by rw [Lp.fourier_toTemperedDistribution_eq g₂]
        _ = (g₂ : 𝓢'(E, ℂ)) (𝓕 ψ) := TemperedDistribution.fourier_apply _ _
        _ = ∫ x, (𝓕 ψ) x • g₂ x := Lp.toTemperedDistribution_apply g₂ (𝓕 ψ)
        _ = ∫ x, (𝓕 (ψ : E → ℂ)) x * g x := by
            refine integral_congr_ae ?_
            filter_upwards [hg2.coeFn_toLp] with x hx
            rw [hx, SchwartzMap.fourier_coe, smul_eq_mul]
        _ = ∫ x, ψ x * (𝓕 g x) := hflip
    calc
      ∫ x, φ x • (𝓕 g x) = ∫ x, ψ x * (𝓕 g x) := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp [ψ, Complex.real_smul]
      _ = ∫ x, φ x • (h₂ x) := hright.symm
  exact (Lp.memLp h₂).ae_eq hae.symm

private lemma fderiv_f_memLp_two : MemLp (fderiv ℝ f) 2 volume := by
  have hcont_f : ContDiff ℝ 1 f := by
    have h1 : ContDiff ℝ 1 (𝓕 u) := by
      refine Real.contDiff_fourier (N := 1) fun n hn => ?_
      have hn1 : n ≤ 1 := by exact_mod_cast hn
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
      · simpa using integrable_u.norm
      · simpa using integrable_norm_mul_u
    have hf_eq : f = fun x => 𝓕 u (-x) := by
      ext x
      exact Real.fourierInv_eq_fourier_neg u x
    rw [hf_eq]
    exact h1.comp contDiff_neg
  let G : E → (E →L[ℝ] ℂ) := VectorFourier.fourierSMulRight (innerSL ℝ) u
  have hG_int : Integrable G := by
    refine ⟨measurable_u.aestronglyMeasurable.fourierSMulRight, ?_⟩
    refine (integrable_norm_mul_u.const_mul (2 * π * ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖)).hasFiniteIntegral.mono ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) u ξ).trans_eq (by ring)
  let e : Fin 3 → E := fun i => EuclideanSpace.single i (1 : ℝ)
  have he_mem : ∀ i : Fin 3, MemLp (𝓕 (fun ξ => G ξ (e i))) 2 volume := by
    intro i
    let gi : E → ℂ := fun ξ => G ξ (e i)
    let ci : ℝ := 2 * π * ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ * ‖e i‖
    have hci : 0 ≤ ci := by positivity
    have hgi_meas : AEStronglyMeasurable gi volume :=
      (ContinuousLinearMap.apply ℝ ℂ (e i)).continuous.comp_aestronglyMeasurable
        hG_int.aestronglyMeasurable
    have hgi_bound : ∀ ξ : E, ‖gi ξ‖ ≤ ci * (‖ξ‖ * ‖u ξ‖) := fun ξ => by
      calc
        ‖G ξ (e i)‖ ≤ ‖G ξ‖ * ‖e i‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (2 * π * ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ * ‖ξ‖ * ‖u ξ‖) * ‖e i‖ :=
            mul_le_mul_of_nonneg_right (VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) u ξ)
              (norm_nonneg _)
        _ = ci * (‖ξ‖ * ‖u ξ‖) := by dsimp [ci]; ring
    have hgi_int : Integrable gi :=
      (integrable_norm_mul_u.const_mul ci).mono' hgi_meas (ae_of_all _ hgi_bound)
    have hgi_mem2 : MemLp gi 2 volume :=
      (memLp_two_norm_mul_u.const_mul ci).mono hgi_meas (ae_of_all _ fun ξ => by
        rw [Real.norm_of_nonneg (mul_nonneg hci (mul_nonneg (norm_nonneg ξ) (norm_nonneg (u ξ))))]
        exact hgi_bound ξ)
    exact memLp_two_fourier_of_integrable_memLp_two hgi_int hgi_mem2
  have hF_mem : ∀ i : Fin 3, MemLp (fun x => ‖(fderiv ℝ (𝓕 u) (-x)) (e i)‖) 2 volume := by
    intro i
    have heq : (fun x => (fderiv ℝ (𝓕 u) (-x)) (e i)) = fun x => 𝓕 (fun ξ => G ξ (e i)) (-x) := by
      ext x
      rw [Real.fderiv_fourier integrable_u integrable_norm_mul_u,
        Real.fourier_continuousLinearMap_apply hG_int]
    rw [show (fun x => ‖(fderiv ℝ (𝓕 u) (-x)) (e i)‖) = fun x => ‖𝓕 (fun ξ => G ξ (e i)) (-x)‖
      from funext fun x => congrArg norm (congrFun heq x)]
    exact ((he_mem i).comp_measurePreserving (Measure.measurePreserving_neg volume)).norm
  have hsum_mem : MemLp (fun x => ∑ i : Fin 3, ‖(fderiv ℝ (𝓕 u) (-x)) (e i)‖) 2 volume := by
    simp only [Fin.sum_univ_three]
    exact ((hF_mem 0).add (hF_mem 1)).add (hF_mem 2)
  refine hsum_mem.mono (hcont_f.continuous_fderiv one_ne_zero).aestronglyMeasurable ?_
  filter_upwards with x
  have hf_eq : f = (𝓕 u) ∘ Neg.neg := funext fun y => Real.fourierInv_eq_fourier_neg u y
  have hfderiv : fderiv ℝ f x = (fderiv ℝ (𝓕 u) (-x)).comp (-ContinuousLinearMap.id ℝ E) := by
    have hder := (Real.hasFDerivAt_fourier integrable_u integrable_norm_mul_u (-x)).comp x
      (-ContinuousLinearMap.id ℝ E).hasFDerivAt
    rw [← hf_eq] at hder
    rw [Real.fderiv_fourier integrable_u integrable_norm_mul_u]
    exact hder.fderiv
  have hop : ‖fderiv ℝ (𝓕 u) (-x)‖ ≤ ∑ i : Fin 3, ‖(fderiv ℝ (𝓕 u) (-x)) (e i)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      fun y => ?_
    have hy : y = ∑ i : Fin 3, (y i) • e i := by
      ext j
      simp [e, Pi.single_apply]
    have hnorm_y : ∀ i : Fin 3, |y i| ≤ ‖y‖ := fun i => by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    calc
      ‖(fderiv ℝ (𝓕 u) (-x)) y‖
          = ‖∑ i : Fin 3, (y i) • (fderiv ℝ (𝓕 u) (-x)) (e i)‖ := by
              conv_lhs => rw [hy]
              simp only [map_sum, map_smul]
      _ ≤ ∑ i : Fin 3, ‖(y i) • (fderiv ℝ (𝓕 u) (-x)) (e i)‖ := norm_sum_le _ _
      _ = ∑ i : Fin 3, |y i| * ‖(fderiv ℝ (𝓕 u) (-x)) (e i)‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin 3, ‖y‖ * ‖(fderiv ℝ (𝓕 u) (-x)) (e i)‖ :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hnorm_y i) (norm_nonneg _)
      _ = (∑ i : Fin 3, ‖(fderiv ℝ (𝓕 u) (-x)) (e i)‖) * ‖y‖ := by
          rw [← Finset.mul_sum, mul_comm]
  have hneg : ‖(-ContinuousLinearMap.id ℝ E)‖ ≤ 1 := by
    rw [norm_neg]
    exact ContinuousLinearMap.norm_id_le
  calc
    ‖fderiv ℝ f x‖ = ‖(fderiv ℝ (𝓕 u) (-x)).comp (-ContinuousLinearMap.id ℝ E)‖ := by rw [hfderiv]
    _ ≤ ‖fderiv ℝ (𝓕 u) (-x)‖ * ‖(-ContinuousLinearMap.id ℝ E)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (∑ i : Fin 3, ‖(fderiv ℝ (𝓕 u) (-x)) (e i)‖) * 1 :=
        mul_le_mul hop hneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    _ = ‖∑ i : Fin 3, ‖(fderiv ℝ (𝓕 u) (-x)) (e i)‖‖ := by
        rw [mul_one, Real.norm_eq_abs,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]

private lemma f_contDiff : ContDiff ℝ 1 f := by
  have h1 : ContDiff ℝ 1 (𝓕 u) := by
    refine Real.contDiff_fourier (N := 1) fun n hn => ?_
    have hn1 : n ≤ 1 := by exact_mod_cast hn
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
    · simpa using integrable_u.norm
    · simpa using integrable_norm_mul_u
  have hf_eq : f = fun x => 𝓕 u (-x) := by
    ext x
    exact Real.fourierInv_eq_fourier_neg u x
  rw [hf_eq]
  exact h1.comp contDiff_neg

private lemma f_tendsto_cocompact : Tendsto f (cocompact E) (𝓝 0) := by
  have hf_eq : f = fun x => 𝓕 u (-x) := by
    ext x
    exact Real.fourierInv_eq_fourier_neg u x
  rw [hf_eq]
  have hrl : Tendsto (𝓕 u) (cocompact E) (𝓝 0) :=
    tendsto_integral_exp_inner_smul_cocompact u
  exact hrl.comp (Homeomorph.neg E).isClosedEmbedding.tendsto_cocompact

private lemma schwartz_pairing (φ : 𝓢(E, ℂ)) :
    Integrable (fun x => φ x * f x) ∧
    Integrable (fun ξ => φ ξ * u ξ) ∧
    ∫ x, (𝓕 φ) x * f x = ∫ ξ, φ ξ * u ξ := by
  have hf_bound : ∀ x : E, ‖f x‖ ≤ ∫ ξ, ‖u ξ‖ := fun x => by
    dsimp [f]
    rw [Real.fourierInv_eq_fourier_neg]
    exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have hf_cont : Continuous f := by
    have hf_eq : f = fun x => 𝓕 u (-x) := by
      ext x
      exact Real.fourierInv_eq_fourier_neg u x
    rw [hf_eq]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ integrable_u).comp continuous_neg
  have h1 : Integrable (fun x => φ x * f x) := by
    refine (φ.integrable.norm.const_mul (∫ ξ, ‖u ξ‖)).mono' ?_ ?_
    · exact (φ.continuous.mul hf_cont).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hf_bound x) (norm_nonneg _)
  have h2 : Integrable (fun ξ => φ ξ * u ξ) := by
    refine (integrable_u.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).mono' ?_ ?_
    · exact (φ.continuous.aestronglyMeasurable.mul measurable_u.aestronglyMeasurable)
    · filter_upwards with ξ
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ φ ξ) (norm_nonneg _)
  have h3 : ∫ x, (𝓕 φ) x * f x = ∫ ξ, φ ξ * u ξ := by
    have hL : Continuous fun p : E × E => (-innerₗ E) p.1 p.2 :=
      ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous₂).neg
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
      Real.continuous_fourierChar hL integrable_u (𝓕 φ).integrable
    have hinv : VectorFourier.fourierIntegral 𝐞 volume (-innerₗ E).flip ((𝓕 φ : 𝓢(E, ℂ)) : E → ℂ) =
        (φ : E → ℂ) := by
      ext ξ
      have hfl : (-innerₗ E).flip = -innerₗ E := by
        ext a b
        simp [real_inner_comm]
      rw [hfl]
      change 𝓕⁻ ((𝓕 φ : 𝓢(E, ℂ)) : E → ℂ) ξ = φ ξ
      rw [SchwartzMap.fourier_coe φ, φ.continuous.fourierInv_fourier_eq φ.integrable
        (𝓕 φ).integrable]
    have hlhs : ∫ x, VectorFourier.fourierIntegral 𝐞 volume (-innerₗ E) u x • (𝓕 φ) x =
        ∫ x, (𝓕 φ) x * f x := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [f, Real.fourierInv_eq, VectorFourier.fourierIntegral, smul_eq_mul, mul_comm]
    have hrhs : ∫ ξ, u ξ • VectorFourier.fourierIntegral 𝐞 volume (-innerₗ E).flip
          ((𝓕 φ : 𝓢(E, ℂ)) : E → ℂ) ξ = ∫ ξ, φ ξ * u ξ := by
      rw [hinv]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      simp [smul_eq_mul, mul_comm]
    rw [hlhs, hrhs] at hflip
    exact hflip
  exact ⟨h1, h2, h3⟩

private lemma not_memLp_u :
    ¬ MemLp u (ENNReal.ofReal (2 * (3 : ℝ) / ((3 : ℝ) + 2))) volume := by
  intro hu
  have hp_eq : ENNReal.ofReal (2 * (3 : ℝ) / ((3 : ℝ) + 2)) = ENNReal.ofReal (6 / 5 : ℝ) := by
    norm_num
  rw [hp_eq] at hu
  have hint : Integrable (fun ξ : E => ‖u ξ‖ ^ (6 / 5 : ℝ)) := by
    have h := hu.integrable_norm_rpow (by simp) (by simp)
    simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6 / 5)] using h
  let c : ℝ := (1 / 216 : ℝ) * (Real.log 2)⁻¹
  have hc_pos : 0 < c := by positivity
  have hQ_bound : ∀ k : ℕ, c * ((k + 3 : ℝ)⁻¹) ≤ ∫ ξ in Q (k + 2), ‖u ξ‖ ^ (6 / 5 : ℝ) := by
    intro k
    have hvol : (volume.real (Q (k + 2))) = (1 / 216 : ℝ) * (1 / 2 : ℝ) ^ (3 * (k + 2)) := by
      rw [Measure.real_def, volume_Q_eq (k + 2), ENNReal.toReal_ofReal (by positivity)]
    have hpt : ∀ ξ ∈ Q (k + 2),
        (2 : ℝ) ^ (3 * ((k + 2 : ℕ) : ℝ)) * ((k + 3 : ℝ)⁻¹) * (Real.log 2)⁻¹ ≤
          ‖u ξ‖ ^ (6 / 5 : ℝ) := by
      intro ξ hξ
      rw [u_norm_eq]
      have hg := u₀_rpow_ge_on_Q (by omega : 2 ≤ k + 2) hξ
      have hcast : ((k + 2 : ℕ) : ℝ) + 1 = (k + 3 : ℝ) := by push_cast; ring
      rwa [hcast] at hg
    have hconst_int :
        IntegrableOn (fun _ : E => (2 : ℝ) ^ (3 * ((k + 2 : ℕ) : ℝ)) * ((k + 3 : ℝ)⁻¹) *
          (Real.log 2)⁻¹) (Q (k + 2)) volume :=
      integrableOn_const (hs := by rw [volume_Q_eq (k + 2)]; exact ENNReal.ofReal_lt_top.ne)
    have hmono := setIntegral_mono_on hconst_int hint.integrableOn (measurableSet_Q (k + 2)) hpt
    rw [setIntegral_const, smul_eq_mul, hvol] at hmono
    refine le_trans (le_of_eq ?_) hmono
    have hpow := two_pow_three_mul_cancel (k + 2)
    calc
      c * ((k + 3 : ℝ)⁻¹) = ((1 / 216 : ℝ) * 1) * ((k + 3 : ℝ)⁻¹) * (Real.log 2)⁻¹ := by
          dsimp [c]; ring
      _ = ((1 / 216 : ℝ) * ((1 / 2 : ℝ) ^ (3 * (k + 2)) * (2 : ℝ) ^ (3 * ((k + 2 : ℕ) : ℝ)))) *
            ((k + 3 : ℝ)⁻¹) * (Real.log 2)⁻¹ := by rw [hpow]
      _ = (1 / 216 : ℝ) * (1 / 2 : ℝ) ^ (3 * (k + 2)) *
            ((2 : ℝ) ^ (3 * ((k + 2 : ℕ) : ℝ)) * ((k + 3 : ℝ)⁻¹) * (Real.log 2)⁻¹) := by ring
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, c * ((k + 3 : ℝ)⁻¹) ≤ ∫ ξ, ‖u ξ‖ ^ (6 / 5 : ℝ) := by
    intro N
    calc
      ∑ k ∈ Finset.range N, c * ((k + 3 : ℝ)⁻¹)
          ≤ ∑ k ∈ Finset.range N, ∫ ξ in Q (k + 2), ‖u ξ‖ ^ (6 / 5 : ℝ) :=
            Finset.sum_le_sum fun k _ => hQ_bound k
      _ = ∫ ξ in ⋃ k ∈ Finset.range N, Q (k + 2), ‖u ξ‖ ^ (6 / 5 : ℝ) := by
            rw [← integral_biUnion_finset (Finset.range N) (fun k _ => measurableSet_Q (k + 2))
              (fun i _ j _ hij => Q_pairwiseDisjoint hij) fun k _ => hint.integrableOn]
      _ ≤ ∫ ξ, ‖u ξ‖ ^ (6 / 5 : ℝ) :=
            setIntegral_le_integral hint (ae_of_all _ fun ξ => by positivity)
  have hsummable : Summable (fun k : ℕ => c * ((k + 3 : ℝ)⁻¹)) :=
    summable_of_sum_range_le (fun k => by positivity) hsum_le
  have hinv_sum : Summable (fun k : ℕ => ((k + 3 : ℝ)⁻¹)) := by
    simpa [hc_pos.ne'] using hsummable.const_smul c⁻¹
  have hnat_sum : Summable (fun k : ℕ => (k : ℝ)⁻¹) :=
    (summable_nat_add_iff 3).mp (by simpa [Nat.cast_add, Nat.cast_ofNat] using hinv_sum)
  exact Real.not_summable_natCast_inv hnat_sum

theorem main_disproof : ¬ (∀ (d : ℕ), 3 ≤ d →
    ∀ (f fHat : EuclideanSpace ℝ (Fin d) → ℂ),
      ContDiff ℝ 1 f →
      Tendsto f (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) →
      MemLp (fderiv ℝ f) 2 volume →
      Measurable fHat →
      (∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
        Integrable (fun x => φ x * f x) ∧
        Integrable (fun ξ => φ ξ * fHat ξ) ∧
        ∫ x, (𝓕 φ) x * f x = ∫ ξ, φ ξ * fHat ξ) →
      MemLp fHat (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) + 2))) volume) := by
  intro hmain
  exact not_memLp_u
    (hmain 3 le_rfl f u f_contDiff f_tendsto_cocompact fderiv_f_memLp_two measurable_u
      schwartz_pairing)

end OMA.P_mo_480236

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480236.main) :=
  OMA.P_mo_480236.main_disproof
