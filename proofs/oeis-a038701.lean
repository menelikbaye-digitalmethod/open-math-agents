import OMAStatements.S_oeis_a038701

namespace Proof_S_oeis_a038701

open Real Finsupp Finset Filter
open ArithmeticFunction hiding log
open Chebyshev OMA.S_oeis_a038701
open scoped Nat.Prime

/- The Chebyshev weighted factorial estimates are adapted from
   PrimeNumberTheoremAnd/IEANTN/Chebyshev.lean, Apache 2.0.
   https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
-/

noncomputable def T (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, log n

theorem T.le (x : ℝ) (hx : 1 ≤ x) : T x ≤ x * log x - x + 1 + log x := by
  rw [T, ← Ico_insert_right <| Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne',
    sum_insert right_notMem_Ico]
  have : MonotoneOn log (Set.Icc (1 : ℕ) ⌊x⌋₊) :=
    fun a ha _ _ hab ↦ log_le_log (lt_of_lt_of_le one_pos (by grind)) hab
  have : ∑ n ∈ Finset.Ico 1 ⌊x⌋₊, log n ≤ ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 :=
    calc ∑ n ∈ Finset.Ico 1 ⌊x⌋₊, log n
        ≤ ∫ t in (1 : ℕ)..(⌊x⌋₊ : ℕ), log t := this.sum_le_integral_Ico <|
          Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
      _ = ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 := by simp
  have h1 : (1 : ℝ) ≤ ⌊x⌋₊ := by simp_all
  have h3 : ∀ t ∈ interior (Set.Ici 1), DifferentiableWithinAt ℝ (_root_.id * log - _root_.id) (interior (Set.Ici 1)) t := by
    intro t ht
    simp only [Set.nonempty_Iio, interior_Ici', Set.mem_Ioi] at ht
    exact (by fun_prop (disch := positivity) : DifferentiableAt ℝ (fun t ↦ t * log t - t) t).differentiableWithinAt
  have h4 : ∀ t ∈ interior (Set.Ici 1), 0 ≤ deriv (fun t ↦ t * log t - t) t := by
    intro t ht
    simp only [Set.nonempty_Iio, interior_Ici', Set.mem_Ioi] at ht
    have : DifferentiableAt ℝ (fun t ↦ t * log t) t := by fun_prop ( disch := positivity )
    have hderiv : deriv (fun t ↦ t * log t - t) t = log t := by
      simp [show (fun t ↦ t * log t - t) = (fun t ↦ t * log t) - _root_.id by rfl,
        deriv_sub this differentiableAt_id, deriv_mul_log (by linarith)]
    exact hderiv ▸ log_nonneg (le_of_lt ht)
  have h5 : ContinuousOn (fun t ↦ t * log t - t) (Set.Ici 1) := by fun_prop
  have h2 : MonotoneOn (fun t ↦ t * log t - t) (Set.Ici 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1) h5 h3 h4
  have : (⌊x⌋₊ : ℝ) * log ⌊x⌋₊ - ⌊x⌋₊ ≤ x * log x - x := by
    exact h2 (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr hx) <| Nat.floor_le (by grind)
  linarith [log_le_log (by positivity) <| Nat.floor_le (by linarith)]

theorem T.ge (x : ℝ) (hx : 1 ≤ x) : T x ≥ x * log x - x + 1 - log x := by
  have hone_le_floor : 1 ≤ ⌊x⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
  simp only [T, ← Ico_insert_right hone_le_floor, sum_insert right_notMem_Ico]
  have mono_log : MonotoneOn log (Set.Icc (1 : ℕ) ⌊x⌋₊) := fun a ha _ _ hab ↦
    log_le_log (lt_of_lt_of_le one_pos (by simpa using ha.1)) hab
  have h1 : ∀ n ≥ 1, ∑ i ∈ Ico 1 n, log (i + 1 : ℕ) = log n + ∑ i ∈ Ico 1 n, log i := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih => grind [Nat.Ico_succ_right_eq_insert_Ico]
  have sum_shift : ∑ i ∈ Ico 1 ⌊x⌋₊, log (i + 1 : ℕ) = log ⌊x⌋₊ + ∑ i ∈ Ico 1 ⌊x⌋₊, log i := by
    exact h1 ⌊x⌋₊ hone_le_floor
  have int_le_T : ∫ t in (1 : ℕ)..(⌊x⌋₊ : ℕ), log t ≤ log ⌊x⌋₊ + ∑ n ∈ Ico 1 ⌊x⌋₊, log n := by
    linarith [mono_log.integral_le_sum_Ico hone_le_floor]
  have int_eq : ∫ t in (1 : ℕ)..(⌊x⌋₊ : ℕ), log t = ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 := by simp
  have h2 : ∫ t in (⌊x⌋₊ : ℝ)..x, log t ≤ (x - ⌊x⌋₊) * log x := by
    calc ∫ t in (⌊x⌋₊ : ℝ)..x, log t
      ≤ ∫ _ in (⌊x⌋₊ : ℝ)..x, log x := (intervalIntegral.integral_mono_on (Nat.floor_le <| by linarith) intervalIntegral.intervalIntegrable_log'
            intervalIntegrable_const fun t ht ↦ log_le_log (lt_of_lt_of_le (by positivity) ht.1) ht.2)
      _ = (x - ⌊x⌋₊) * log x := by simp
  have target_le_int : x * log x - x + 1 - log x ≤ ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 := by
    calc x * log x - x + 1 - log x
        ≤ (x * log x - x + 1) - (x - ⌊x⌋₊) * log x := by nlinarith [log_nonneg hx, Nat.lt_floor_add_one x]
      _ ≤ (x * log x - x + 1) - ∫ t in (⌊x⌋₊ : ℝ)..x, log t := by grind
      _ = ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 := by grind [integral_log]
  linarith

private lemma ioc_eq_icc (n : ℕ) : Ioc 0 n = Icc 1 n := by
  ext p
  simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

theorem T.eq_sum_Lambda (x : ℝ) : T x = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * ⌊x / n⌋₊ := by
  unfold T
  simp_rw [← log_apply, ← vonMangoldt_mul_zeta]
  rw [← ioc_eq_icc, sum_Ioc_mul_zeta_eq_sum]
  simp [Nat.floor_div_natCast]

noncomputable def E (ν : ℕ →₀ ℝ) (x : ℝ) : ℝ := ν.sum (fun m w ↦ w * ⌊ x / m ⌋₊)

theorem T.weighted_eq_sum (ν : ℕ →₀ ℝ) (x : ℝ) : ν.sum (fun m w ↦ w * T (x/m)) = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * E ν (x/n) := by
  simp_rw [T.eq_sum_Lambda, E, Finsupp.mul_sum]
  rw [← sum_finsetSum_comm]
  apply Finsupp.sum_congr fun y hy ↦ ?_
  rw [Finset.mul_sum]
  by_cases hy : y = 0
  · simp [hy]
  have one_le_y : 1 ≤ (y : ℝ) := by grind [Nat.one_le_cast]
  by_cases hx : x < 1
  · simp [hx, show x / y < 1 from div_lt_one (by linarith)|>.mpr (by linarith)]
  apply sum_subset_zero_on_sdiff
  · apply Icc_subset_Icc_right
    gcongr
    exact div_le_self (by linarith) one_le_y
  · intro t ht
    simp only [Finset.mem_sdiff, Finset.mem_Icc, not_and, not_le] at ht
    simp only [mul_eq_zero, Nat.cast_eq_zero, Nat.floor_eq_zero]
    right
    right
    apply div_lt_one (by linarith)|>.mpr
    have := ht.2 ht.1.1
    apply div_lt_iff₀ (by simp; grind)|>.mpr
    rw [Nat.floor_lt <| div_nonneg (by linarith) (by linarith)] at this
    have := div_lt_iff₀ (by linarith)|>.mp this
    simpa [mul_comm] using this
  · grind

open Finsupp in
noncomputable def ν : ℕ →₀ ℝ := single 1 1 - single 2 1 - single 3 1 - single 5 1 + single 30 1

/-- Unfold `ν.sum (fun m w ↦ w * f m)` into its five-term expansion.
This avoids repeating the `sum_add_index` / `sum_sub_index` chain every time
we need to compute a `ν`-weighted sum. -/
private lemma ν_sum_mul (f : ℕ → ℝ) :
    ν.sum (fun m w ↦ w * f m) = f 1 - f 2 - f 3 - f 5 + f 30 := by
  rw [ν, sum_add_index (by simp) (by intros; ring)]
  grind only [sum_single_index, sum_sub_index]

/-- Unfold `E ν y` into an explicit expression in terms of floors of `y / k`.
This is the key formula repeatedly used to analyse `E ν`. -/
private lemma E_nu_expand (y : ℝ) :
    E ν y = ⌊y⌋₊ - ⌊y / 2⌋₊ - ⌊y / 3⌋₊ - ⌊y / 5⌋₊ + ⌊y / 30⌋₊ := by
  rw [E, ν, sum_add_index' (by grind) (by grind)]
  grind [sum_single_index, sum_sub_index]

/-- The classical sandwich `k * ⌊y/k⌋₊ ≤ ⌊y⌋₊ < k * ⌊y/k⌋₊ + k` for `k ≥ 1` and `y ≥ 0`. -/
private lemma floor_div_bounds {y : ℝ} (hy : 0 ≤ y) {k : ℕ} (hk : 1 ≤ k) :
    k * ⌊y / k⌋₊ ≤ ⌊y⌋₊ ∧ ⌊y⌋₊ < k * ⌊y / k⌋₊ + k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hdivnn : 0 ≤ y / k := div_nonneg hy hk'.le
  refine ⟨Nat.le_floor ?_, ?_⟩
  · push_cast
    have := Nat.floor_le hdivnn
    calc ((k : ℝ) * ⌊y / k⌋₊) = k * (y / k) - k * (y / k - ⌊y / k⌋₊) := by ring
      _ ≤ k * (y / k) := by nlinarith [Nat.floor_le hdivnn]
      _ = y := mul_div_cancel₀ _ hk'.ne'
  · have hlt : y / k < ⌊y / k⌋₊ + 1 := Nat.lt_floor_add_one (y / k)
    have hy_lt : y < (k : ℝ) * (⌊y / k⌋₊ + 1) := by linarith [(div_lt_iff₀ hk').mp hlt]
    have : (⌊y⌋₊ : ℝ) < (k : ℝ) * (⌊y / k⌋₊ + 1) := (Nat.floor_le hy).trans_lt hy_lt
    exact_mod_cast this

theorem E_nu_eq_one (x : ℝ) (hx : x ∈ Set.Ico 1 6) : E ν x = 1 := by
  obtain ⟨h1, h6⟩ := hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  simp only [E_nu_expand, Nat.floor_eq_zero.mpr (by linarith : x / 30 < 1)]
  have hflb : 1 ≤ ⌊x⌋₊ := by rwa [Nat.one_le_floor_iff]
  have hfub : ⌊x⌋₊ ≤ 5 := Nat.lt_succ_iff.mp (Nat.floor_lt' (by grind) |>.mpr h6)
  have h2 := floor_div_bounds hx0 (k := 2) (by norm_num)
  have h3 := floor_div_bounds hx0 (k := 3) (by norm_num)
  have h5 := floor_div_bounds hx0 (k := 5) (by norm_num)
  push_cast at h2 h3 h5
  rw [show ⌊x⌋₊ = ⌊x / 2⌋₊ + ⌊x / 3⌋₊ + ⌊x / 5⌋₊ + 1 by omega]
  grind

theorem E_nu_period (x : ℝ) (hx : x ≥ 0) : E ν (x + 30) = E ν x := by
  have h (k : ℝ) : (x + 30) / k = x / k + (30 / k) := by ring
  simp_rw [E_nu_expand, h 2, h 3, h 5, h 30]
  norm_num
  repeat rw [Nat.floor_add_ofNat (by positivity)]
  rw [Nat.floor_add_one (by positivity)]
  grind

theorem E_nu_bound (x : ℝ) (hx : x ≥ 0) : 0 ≤ E ν x ∧ E ν x ≤ 1 := by
  have : ∀ y, 0 ≤ y → y < 30 → 0 ≤ E ν y ∧ E ν y ≤ 1 := fun y hy0 hy30 ↦ by
    simp only [E_nu_expand, Nat.floor_eq_zero.mpr (by linarith : y / 30 < 1), Nat.cast_zero, add_zero]
    have h2 := floor_div_bounds hy0 (k := 2) (by norm_num)
    have h3 := floor_div_bounds hy0 (k := 3) (by norm_num)
    have h5 := floor_div_bounds hy0 (k := 5) (by norm_num)
    push_cast at h2 h3 h5
    have hfy : ⌊y⌋₊ < 30 := Nat.floor_lt' (by norm_num) |>.mpr (by exact_mod_cast hy30)
    have hlb : ⌊y/2⌋₊ + ⌊y/3⌋₊ + ⌊y/5⌋₊ ≤ ⌊y⌋₊ := by omega
    have hub : ⌊y⌋₊ ≤ ⌊y/2⌋₊ + ⌊y/3⌋₊ + ⌊y/5⌋₊ + 1 := by omega
    have hlb' : ((⌊y/2⌋₊ + ⌊y/3⌋₊ + ⌊y/5⌋₊ : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hlb
    have hub' : ((⌊y⌋₊ : ℕ) : ℝ) ≤ ((⌊y/2⌋₊ + ⌊y/3⌋₊ + ⌊y/5⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hub
    push_cast at hlb' hub'
    refine ⟨by linarith, by linarith⟩
  let y := x - ⌊x / 30⌋₊ * 30
  have hy : 0 ≤ y ∧ y < 30 := ⟨by linarith [Nat.floor_le (by positivity : 0 ≤ x/30)], by
    linarith [Nat.lt_floor_add_one (x/30)]⟩
  have hxy : E ν x = E ν y := by
    have : x = y + ⌊x/30⌋₊ * 30 := by ring
    rw [this]; induction ⌊x/30⌋₊ with
    | zero => simp
    | succ n ih => simp [add_mul, ← add_assoc, E_nu_period _ (by linarith : y + n * 30 ≥ 0), ih]
  exact hxy ▸ this y hy.1 hy.2

noncomputable def U (x : ℝ) : ℝ := ν.sum (fun m w ↦ w * T (x/m))

theorem psi_ge_weighted (x : ℝ) (hx : x > 0) : ψ x ≥ U x := by
  unfold U psi
  rw [T.weighted_eq_sum, ← ioc_eq_icc]
  gcongr with i
  have := E_nu_bound (x / i) (div_nonneg hx.le (by simp))
  grw [this.2, mul_one]

theorem psi_diff_le_weighted (x : ℝ) (hx : x > 0) : ψ x - ψ (x / 6) ≤ U x := by
  unfold U psi
  rw [T.weighted_eq_sum, ← ioc_eq_icc]
  have subset : Ioc 0 ⌊x / 6⌋₊ ⊆ Ioc 0 ⌊x⌋₊ := by
    apply Ioc_subset_Ioc_right
    gcongr
    exact div_le_self hx.le (by norm_num)
  rw [← sum_sdiff_eq_sub subset, ← sum_sdiff subset]
  refine le_add_of_le_of_nonneg (sum_le_sum fun n hn ↦ ?_) (sum_nonneg fun n hn ↦ mul_nonneg vonMangoldt_nonneg ?_)
  · rw [E_nu_eq_one, mul_one]
    simp_all only [gt_iff_lt, Finset.mem_sdiff, Finset.mem_Ioc, not_and, not_le, Set.mem_Ico]
    refine ⟨one_le_div (by simp; grind)|>.mpr <| Nat.le_floor_iff hx.le |>.mp hn.1.2, ?_⟩
    have := hn.2 hn.1.1
    apply div_lt_iff₀ (by simp; grind)|>.mpr
    rw [Nat.floor_lt <| div_nonneg (by linarith) (by linarith)] at this
    have := div_lt_iff₀ (by linarith)|>.mp this
    rwa [mul_comm] at this
  · exact E_nu_bound _ (div_nonneg hx.le (by simp))|>.1

noncomputable def a : ℝ := - ν.sum (fun m w ↦ w * log m / m)

lemma a_simpl : a = (7/15) * Real.log 2 + (3/10) * Real.log 3 + (1/6) * Real.log 5 := by
  simp_rw [a, mul_div_assoc]
  rw [ν_sum_mul]
  have hl : log 30 = log 2 + log 3 + log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
  norm_num [hl]
  ring

private lemma U_close (x : ℝ) (hx : 30 ≤ x) : |U x - a * x| ≤ 5 * log x + 1 := by
  let L := fun y : ℝ => y * log y - y + 1
  have hT (k : ℝ) (hk : 1 ≤ k) (hk' : k ≤ 30) :
      |T (x/k) - L (x/k)| ≤ log x := by
    have h : 1 ≤ x/k := (le_div_iff₀ (by positivity)).2 (by linarith)
    have h' : log (x/k) ≤ log x := log_le_log (by positivity) (div_le_self (by positivity) hk)
    rw [abs_le]
    dsimp [L]
    constructor <;> linarith [T.le _ h, T.ge _ h]
  have hL : L x - L (x/2) - L (x/3) - L (x/5) + L (x/30) = a*x - 1 := by
    rw [a, show (ν.sum fun m w ↦ w * log m / m) =
      log 1 / 1 - log 2 / 2 - log 3 / 3 - log 5 / 5 + log 30 / 30 by
        simp_rw [mul_div_assoc]
        rw [ν_sum_mul]
        push_cast
        rfl]
    dsimp [L]
    rw [log_div (by positivity) (by norm_num : (2 : ℝ) ≠ 0),
      log_div (by positivity) (by norm_num : (3 : ℝ) ≠ 0),
      log_div (by positivity) (by norm_num : (5 : ℝ) ≠ 0),
      log_div (by positivity) (by norm_num : (30 : ℝ) ≠ 0), log_one]
    ring
  have h1 := hT 1 (by norm_num) (by norm_num)
  simp only [div_one] at h1
  have h2 := hT 2 (by norm_num) (by norm_num)
  have h3 := hT 3 (by norm_num) (by norm_num)
  have h5 := hT 5 (by norm_num) (by norm_num)
  have h30 := hT 30 (by norm_num) (by norm_num)
  simp only [abs_le] at h1 h2 h3 h5 h30 ⊢
  simp only [U, ν_sum_mul, Nat.cast_one, Nat.cast_ofNat, div_one]
  constructor <;> linarith

private lemma a_pos : 3/5 < a := by
  rw [a_simpl]
  have h3 : log 2 ≤ log 3 := log_le_log (by norm_num) (by norm_num)
  have h5 : log 2 ≤ log 5 := log_le_log (by norm_num) (by norm_num)
  linarith [log_two_gt_d9]

-- The weighted estimate gives a lower bound directly. For the upper bound,
-- iterate the difference estimate down to x / 6^6 and use Mathlib's bound there.
private lemma theta_bounds : ∀ᶠ x : ℝ in atTop,
    (999/1000)*a*x ≤ theta x ∧ theta x ≤ (1201/1000)*a*x := by
  have hs : ∀ᶠ x : ℝ in atTop, 5 * log x + 1 ≤ (a/10000)*x := by
    have h := (isLittleO_log_id_atTop.def (c := a/100000) (by linarith [a_pos]))
    filter_upwards [h, eventually_ge_atTop (100000 : ℝ)] with x hx hxlarge
    simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (show 0 ≤ x by linarith),
      abs_of_nonneg (log_nonneg (show 1 ≤ x by linarith))] at hx
    nlinarith [a_pos]
  have hup : ∀ᶠ x : ℝ in atTop, psi x - psi (x/6) ≤ (10001/10000)*a*x := by
    filter_upwards [hs, eventually_ge_atTop (30 : ℝ)] with x hx hx'
    have := (abs_le.mp (U_close _ hx')).2
    linarith [psi_diff_le_weighted x (by linarith)]
  have hup' (k : ℝ) (hk : 0 < k) :
      ∀ᶠ x : ℝ in atTop, psi (x/k) - psi ((x/k)/6) ≤ (10001/10000)*a*(x/k) :=
    (tendsto_id.atTop_div_const hk).eventually hup
  have herror : ∀ᶠ x : ℝ in atTop, psi x - theta x ≤ (a/2000)*x := by
    have h := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).def
      (c := a/4000) (by linarith [a_pos])
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx'
    have hx0 : 0 ≤ x := by linarith
    simp only [Real.norm_eq_abs, ← sqrt_eq_rpow, abs_of_nonneg (sqrt_nonneg _),
      abs_of_nonneg (log_nonneg hx')] at hx
    have hprod := mul_le_mul_of_nonneg_left hx (sqrt_nonneg x)
    rw [show √x * (a/4000 * √x) = (a/4000)*(√x)^2 by ring, sq_sqrt hx0] at hprod
    linarith [psi_sub_theta_le hx']
  filter_upwards [hs, herror, eventually_ge_atTop (30 : ℝ), hup, hup' 6 (by norm_num),
    hup' 36 (by norm_num), hup' 216 (by norm_num), hup' 1296 (by norm_num),
    hup' 7776 (by norm_num)] with x hx he hx' h0 h1 h2 h3 h4 h5
  constructor
  · have := (abs_le.mp (U_close _ hx')).1
    nlinarith [psi_ge_weighted x (by linarith),
      mul_pos (show 0 < a by linarith [a_pos]) (show 0 < x by linarith)]
  · have hlog : log 4 + 4 ≤ 8 := by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    have hlast : psi (x/46656) ≤ 8*(x/46656) :=
      (psi_le_const_mul_self (by positivity)).trans (mul_le_mul_of_nonneg_right hlog (by positivity))
    convert (theta_le_psi x).trans _ using 1
    simp only [div_div] at h1 h2 h3 h4 h5
    norm_num at h0 h1 h2 h3 h4 h5 hlast
    have hax : (3/5)*x ≤ a*x := mul_le_mul_of_nonneg_right a_pos.le (by linarith)
    have hcalc : psi x ≤ ((93319331/77760000 : ℝ)+(8/46656)*(5/3))*a*x := by
      linear_combination h0 + h1 + h2 + h3 + h4 + h5 + hlast + ((8/46656)*(5/3) : ℝ)*hax
    have hp : 0 ≤ a*x := mul_nonneg (by linarith [a_pos]) (by linarith)
    exact hcalc.trans (by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) hp)

private noncomputable def band (x y : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊

private lemma mem_band {x y : ℝ} {p : ℕ} (hy : 0 ≤ y) (hx : 0 ≤ x) :
    p ∈ band x y ↔ p.Prime ∧ x < p ∧ (p : ℝ) ≤ y := by
  unfold band
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE, Nat.le_floor_iff hx, Nat.le_floor_iff hy]
  constructor
  · rintro ⟨⟨hp, hpr⟩, h⟩
    exact ⟨hpr, lt_of_not_ge (fun hle ↦ h ⟨hle, hpr⟩), hp⟩
  · rintro ⟨hpr, h, hp⟩
    exact ⟨⟨hp, hpr⟩, fun hle ↦ h.not_ge hle.1⟩

private lemma band_card (c b : ℝ) (hc : 0 < c) (hb : 0 < b) (hcb : c ≤ b)
    (hgap : 1201*c < 999*b) :
    ∀ᶠ x : ℝ in atTop, x ^ (23/24 : ℝ) ≤ ((band (c*x) (b*x)).card : ℝ) := by
  let d := (999*b - 1201*c)/1000*a
  have hd : 0 < d := mul_pos (by linarith) (by linarith [a_pos])
  have hlow := (tendsto_id.const_mul_atTop hb).eventually theta_bounds
  have hupp := (tendsto_id.const_mul_atTop hc).eventually theta_bounds
  have hlog : ∀ᶠ x : ℝ in atTop, log (b*x) ≤ d * x ^ (1/24 : ℝ) := by
    have hl := ((tendsto_id.const_mul_atTop hb).eventually
      ((isLittleO_log_rpow_atTop (r := 1/24) (by norm_num)).def
        (c := d / b ^ (1/24 : ℝ)) (by positivity)))
    filter_upwards [hl, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (mul_nonneg hb.le hx0) _)] at hx
    rw [mul_rpow hb.le hx0, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at hx
    exact (le_abs_self _).trans hx
  filter_upwards [hlow, hupp, hlog, eventually_ge_atTop (1 : ℝ)] with x h1 h2 hl hx
  have hx0 : 0 ≤ x := by linarith
  have hsub : Nat.primesLE ⌊c*x⌋₊ ⊆ Nat.primesLE ⌊b*x⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono (by gcongr))
  have hsum : d*x ≤ ∑ p ∈ band (c*x) (b*x), log p := by
    rw [band, sum_sdiff_eq_sub hsub, ← theta_eq_sum_primesLE, ← theta_eq_sum_primesLE]
    dsimp [d]
    simp only [id_eq] at h1 h2
    linarith [h1.1, h2.2]
  have hcap : (∑ p ∈ band (c*x) (b*x), log p) ≤
      ((band (c*x) (b*x)).card : ℝ) * (d*x^(1/24 : ℝ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p hp ↦
      (log_le_log (by exact_mod_cast ((mem_band (by positivity) (by positivity)).1 hp).1.pos)
        ((mem_band (by positivity) (by positivity)).1 hp).2.2).trans hl
  apply le_of_mul_le_mul_right _ (show 0 < d * x^(1/24 : ℝ) by positivity)
  calc x^(23/24 : ℝ) * (d*x^(1/24 : ℝ)) = d*x := by
        rw [mul_left_comm, ← rpow_add (by positivity)]
        norm_num
    _ ≤ _ := hsum.trans hcap


private lemma greedy {s : Finset ℕ} {w : ℕ → ℕ} {N B : ℕ} (hB : 0 < B)
    (hw : ∀ p ∈ s, w p ≤ B) (hN : N ≤ ∑ p ∈ s, w p) :
    ∃ t ⊆ s, (∑ p ∈ t, w p) ≤ N ∧ N < (∑ p ∈ t, w p) + B := by
  induction s using Finset.induction_on generalizing N with
  | empty =>
    simp only [sum_empty, Nat.le_zero] at hN
    subst N
    exact ⟨∅, by simp, by simpa⟩
  | @insert p s hp ih =>
    have hpB := hw p (mem_insert_self _ _)
    by_cases hpN : w p ≤ N
    · have hNs : N - w p ≤ ∑ p ∈ s, w p := by
        rw [sum_insert hp] at hN
        omega
      obtain ⟨t, ht, h1, h2⟩ := ih (fun x hx ↦ hw x (mem_insert_of_mem hx)) hNs
      have hpt : p ∉ t := fun h ↦ hp (ht h)
      refine ⟨insert p t, insert_subset_insert _ ht, ?_⟩
      rw [sum_insert hpt]
      omega
    · exact ⟨∅, empty_subset _, by simp, by simpa using lt_of_lt_of_le (Nat.lt_of_not_ge hpN) hpB⟩

private lemma greedy_over {s : Finset ℕ} {w : ℕ → ℕ} {N B : ℕ} (hB : 0 < B)
    (hw : ∀ p ∈ s, w p ≤ B) (hN : N ≤ ∑ p ∈ s, w p) :
    ∃ t ⊆ s, N ≤ (∑ p ∈ t, w p) ∧ (∑ p ∈ t, w p) < N + B := by
  have htriv : (∑ p ∈ s, w p) - N ≤ ∑ p ∈ s, w p := Nat.sub_le _ _
  obtain ⟨t, ht, h1, h2⟩ := greedy hB hw htriv
  refine ⟨s \ t, sdiff_subset, ?_⟩
  have hsum := sum_sdiff (f := w) ht
  omega

private def primeSum (n : ℕ) : ℕ := ∑ p ∈ Nat.primesLE n, p

private lemma primeSum_mono : Monotone primeSum :=
  fun _ _ h ↦ sum_le_sum_of_subset (Nat.primesLE_mono h)

private lemma primeSum_succ (n : ℕ) (hn : (n+1).Prime) :
    primeSum (n+1) = primeSum n + (n+1) := by
  simp [primeSum, Nat.primesLE_succ, hn, sum_insert, Nat.notMem_primesLE, add_comm]

private lemma primeSum_growth (n : ℕ) (hn : 13 ≤ n) : n+14 ≤ primeSum n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 27
    · have h := primeSum_mono hn
      have h13 : primeSum 13 = 41 := by decide
      omega
    by_cases hp : n.Prime
    · have h := primeSum_succ (n-1) (by rwa [show n-1+1 = n by omega])
      rw [show n-1+1 = n by omega] at h
      specialize ih (n-1) (by omega) (by omega)
      omega
    · obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
      have hpn : p < n := by
        have : p ≤ n := by omega
        exact lt_of_le_of_ne this (fun h ↦ ‹¬ n.Prime› (h ▸ hp))
      have h := primeSum_succ (p-1) (by rwa [show p-1+1 = p by omega])
      rw [show p-1+1 = p by omega] at h
      have h' := ih (p-1) (by omega) (by omega)
      have h'' := primeSum_mono hpn.le
      omega

-- The subset sums cover an interval. At each new prime the previous
-- interval and its translate overlap by the growth estimate.
private lemma primeSum_interval (n : ℕ) (hn : 13 ≤ n) :
    ∀ N, 7 ≤ N → N + 7 ≤ primeSum n →
      ∃ s ⊆ Nat.primesLE n, (∑ p ∈ s, p) = N := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro N hN hN'
    have h13 : primeSum 13 = 41 := by decide
    rw [h13] at hN'
    have hNle : N ≤ 34 := by omega
    interval_cases N
    · exact ⟨{2, 5}, by decide, by decide⟩
    · exact ⟨{3, 5}, by decide, by decide⟩
    · exact ⟨{2, 7}, by decide, by decide⟩
    · exact ⟨{2, 3, 5}, by decide, by decide⟩
    · exact ⟨{11}, by decide, by decide⟩
    · exact ⟨{2, 3, 7}, by decide, by decide⟩
    · exact ⟨{2, 11}, by decide, by decide⟩
    · exact ⟨{2, 5, 7}, by decide, by decide⟩
    · exact ⟨{3, 5, 7}, by decide, by decide⟩
    · exact ⟨{2, 3, 11}, by decide, by decide⟩
    · exact ⟨{2, 3, 5, 7}, by decide, by decide⟩
    · exact ⟨{2, 5, 11}, by decide, by decide⟩
    · exact ⟨{3, 5, 11}, by decide, by decide⟩
    · exact ⟨{2, 7, 11}, by decide, by decide⟩
    · exact ⟨{2, 3, 5, 11}, by decide, by decide⟩
    · exact ⟨{2, 7, 13}, by decide, by decide⟩
    · exact ⟨{2, 3, 7, 11}, by decide, by decide⟩
    · exact ⟨{11, 13}, by decide, by decide⟩
    · exact ⟨{2, 5, 7, 11}, by decide, by decide⟩
    · exact ⟨{3, 5, 7, 11}, by decide, by decide⟩
    · exact ⟨{2, 5, 7, 13}, by decide, by decide⟩
    · exact ⟨{2, 3, 5, 7, 11}, by decide, by decide⟩
    · exact ⟨{2, 3, 11, 13}, by decide, by decide⟩
    · exact ⟨{2, 3, 5, 7, 13}, by decide, by decide⟩
    · exact ⟨{2, 5, 11, 13}, by decide, by decide⟩
    · exact ⟨{3, 5, 11, 13}, by decide, by decide⟩
    · exact ⟨{2, 7, 11, 13}, by decide, by decide⟩
    · exact ⟨{2, 3, 5, 11, 13}, by decide, by decide⟩
  | succ n hn ih =>
    intro N hN hN'
    by_cases h : N+7 ≤ primeSum n
    · obtain ⟨s, hs, hsum⟩ := ih N hN h
      exact ⟨s, hs.trans (Nat.primesLE_mono (Nat.le_succ _)), hsum⟩
    have hp : (n+1).Prime := by
      by_contra hnp
      have heq : primeSum (n+1) = primeSum n := by simp [primeSum, Nat.primesLE_succ, hnp]
      omega
    have hg := primeSum_growth n hn
    have hnext := primeSum_succ n hp
    obtain ⟨s, hs, hsum⟩ := ih (N-(n+1)) (by omega) (by omega)
    have hns : n+1 ∉ s := fun hmem ↦ by
      have := Nat.le_of_mem_primesLE (hs hmem)
      omega
    refine ⟨insert (n+1) s, ?_, by rw [sum_insert hns, hsum]; omega⟩
    exact insert_subset (Nat.mem_primesLE.mpr ⟨le_rfl, hp⟩)
      (hs.trans (Nat.primesLE_mono (Nat.le_succ _)))

private lemma g_prime_product {s : Finset ℕ} {e : ℕ → ℕ}
    (hp : ∀ p ∈ s, p.Prime) (he : ∀ p ∈ s, 0 < e p) :
    g (∏ p ∈ s, p ^ e p) = ∑ p ∈ s, p ^ e p := by
  classical
  have hf (p : ℕ) : (∏ a ∈ s, a ^ e a).factorization p = if p ∈ s then e p else 0 := by
    rw [Nat.factorization_prod_apply (fun a ha ↦ pow_ne_zero _ (hp a ha).ne_zero)]
    calc
      _ = ∑ a ∈ s, if a = p then e a else 0 :=
        sum_congr rfl fun a ha ↦ by rw [(hp a ha).factorization_pow, Finsupp.single_apply]
      _ = _ := by simp
  have hs : (∏ a ∈ s, a ^ e a).factorization.support = s := by
    ext p
    rw [Finsupp.mem_support_iff, hf]
    by_cases h : p ∈ s
    · simp [h, (he p h).ne']
    · simp [h]
  unfold g Finsupp.sum
  rw [hs]
  exact sum_congr rfl fun p hp' ↦ by rw [hf, if_pos hp']

private lemma bdd_fiber (n : ℕ) : BddAbove {x : ℕ | g x = n} := by
  refine ⟨Nat.lcmUpto n, ?_⟩
  intro x hx
  have hx' : g x = n := hx
  rcases eq_or_ne x 0 with rfl | hne
  · exact Nat.zero_le _
  apply Nat.le_of_dvd (Nat.lcmUpto_pos n)
  rw [← Nat.factorization_prime_le_iff_dvd hne (Nat.lcmUpto_ne_zero _)]
  intro p hp
  rw [Nat.factorization_lcmUpto _ hp]
  by_cases h : x.factorization p = 0
  · simp [h]
  apply Nat.le_log_of_pow_le hp.one_lt
  rw [← hx']
  exact single_le_sum (f := fun p ↦ p ^ x.factorization p) (fun i _ ↦ Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr h)

private def oldPart (q p : ℕ) : ℕ := p ^ p.log q

private lemma oldPart_le {q p : ℕ} (hq : q ≠ 0) : oldPart q p ≤ q :=
  Nat.pow_log_le_self _ hq

private lemma exponent_two {q p : ℕ} (hp : p.Prime) (h2 : p^2 ≤ q) (h3 : q < p^3) :
    p.log q = 2 :=
  le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow' (by decide) h3))
    (Nat.le_log_of_pow_le hp.one_lt h2)

private lemma exponent_one {q p : ℕ} (hp : p.Prime) (h1 : p ≤ q) (h2 : q < p^2) :
    p.log q = 1 :=
  le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow' (by decide) h2))
    (Nat.le_log_of_pow_le hp.one_lt (by simpa using h1))

-- Lower the exponent on D from two to one, remove the parts on R,
-- restore the primes on K, and add the new primes on P.
private lemma assemble {q : ℕ} (hq : 1 < q) (D R K P : Finset ℕ)
    (hD : D ⊆ Nat.primesLE q) (hR : R ⊆ Nat.primesLE q) (hK : K ⊆ R)
    (hP : ∀ p ∈ P, p.Prime ∧ q < p) (hdr : Disjoint D R)
    (he : ∀ p ∈ D, p.log q = 2)
    (hsum : (∑ p ∈ D, (p^2-p)) + (∑ p ∈ R, oldPart q p) =
      (∑ p ∈ K, p) + (∑ p ∈ P, p))
    (hcard : D.card + 2*R.card < 2*P.card) :
    ∃ x, m q < x ∧ g x = g (m q) := by
  classical
  let S := Nat.primesLE q
  let U := (S \ D) \ R
  have hr : R ⊆ S \ D := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨hR hp, fun h ↦ (disjoint_left.mp hdr) h hp⟩
  have hDS : U ⊆ S := sdiff_subset.trans sdiff_subset
  have huD : Disjoint U D := disjoint_left.mpr fun p hp h ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).2 h
  have huK : Disjoint (U ∪ D) K := by
    apply disjoint_left.mpr
    intro p hp hk
    rcases mem_union.mp hp with h | h
    · exact (Finset.mem_sdiff.mp h).2 (hK hk)
    · exact disjoint_left.mp hdr h (hK hk)
  have hUPS : U ∪ D ∪ K ⊆ S := union_subset (union_subset hDS hD) (hK.trans hR)
  have huP : Disjoint (U ∪ D ∪ K) P :=
    disjoint_left.mpr fun p hp hp' ↦ (hP _ hp').2.not_ge (Nat.le_of_mem_primesLE (hUPS hp))
  let e := fun p ↦ if p ∈ U then p.log q else 1
  have hlog (p : ℕ) (hp : p ∈ S) : 0 < p.log q := by
    have ⟨hle, hpp⟩ := Nat.mem_primesLE.mp hp
    have := Nat.le_log_of_pow_le (x := 1) hpp.one_lt (by simpa using hle)
    omega
  have eU (p : ℕ) (hp : p ∈ U) : p ^ e p = oldPart q p := by simp [e, hp, oldPart]
  have eD (p : ℕ) (hp : p ∈ D) : p ^ e p = p := by
    have hn : p ∉ U := fun h ↦ disjoint_left.mp huD h hp
    simp [e, hn]
  have eK (p : ℕ) (hp : p ∈ K) : p ^ e p = p := by
    have hn : p ∉ U := fun h ↦ disjoint_left.mp huK (mem_union_left _ h) hp
    simp [e, hn]
  have eP (p : ℕ) (hp : p ∈ P) : p ^ e p = p := by
    have hn : p ∉ U := fun h ↦ disjoint_left.mp huP (mem_union_left _ (mem_union_left _ h)) hp
    simp [e, hn]
  let x := ∏ p ∈ U ∪ D ∪ K ∪ P, p ^ e p
  let A := ∏ p ∈ U, oldPart q p
  let B := ∏ p ∈ D, p
  let C := ∏ p ∈ R, oldPart q p
  let W := ∏ p ∈ K, p
  let V := ∏ p ∈ P, p
  have hmx : m q = A * B^2 * C := by
    have hm : m q = ∏ p ∈ S, oldPart q p := Nat.lcmUpto_eq_prod_pow_log q
    have hd := prod_sdiff (f := oldPart q) hD
    have hr' := prod_sdiff (f := oldPart q) hr
    have heq : (∏ p ∈ D, oldPart q p) = B^2 := by
      dsimp only [B]
      rw [← Finset.prod_pow]
      exact prod_congr rfl fun p hp ↦ by rw [oldPart, he p hp]
    rw [← hd, ← hr', heq] at hm
    simpa [A, C, U, mul_assoc, mul_left_comm, mul_comm] using hm
  have hx : x = A * B * W * V := by
    dsimp only [x, A, B, W, V]
    rw [prod_union huP, prod_union huK, prod_union huD]
    rw [prod_congr rfl eU, prod_congr rfl eD, prod_congr rfl eK, prod_congr rfl eP]
  have hpos (s : Finset ℕ) (hs : s ⊆ S) : 0 < ∏ p ∈ s, p :=
    prod_pos fun p hp ↦ (Nat.prime_of_mem_primesLE (hs hp)).pos
  have hA : 0 < A := prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primesLE (hDS hp)).pos _
  have hB : 0 < B := hpos _ hD
  have hc : C ≤ q^R.card := by
    rw [← prod_const]
    exact prod_le_prod' fun p _ ↦ oldPart_le hq.ne_zero
  have hb : B^2 ≤ q^D.card := by
    dsimp only [B]
    rw [← Finset.prod_pow, ← prod_const]
    exact prod_le_prod' fun p hp ↦ by simpa [oldPart, he p hp] using (oldPart_le (p := p) hq.ne_zero)
  have hv : q^P.card ≤ V := by
    rw [← prod_const]
    exact prod_le_prod' fun p hp ↦ (hP p hp).2.le
  have hBC : B*C < V := by
    apply (Nat.pow_left_strictMono (n := 2) (by decide)).lt_iff_lt.mp
    calc
      (B*C)^2 = B^2*C^2 := mul_pow ..
      _ ≤ q^D.card * (q^R.card)^2 := Nat.mul_le_mul hb (Nat.pow_le_pow_left hc _)
      _ = q^(D.card+2*R.card) := by rw [← pow_mul, Nat.mul_comm R.card, ← pow_add]
      _ < q^(2*P.card) := pow_lt_pow_right₀ hq hcard
      _ ≤ V^2 := by
        rw [Nat.mul_comm 2, pow_mul]
        exact Nat.pow_le_pow_left hv _
  refine ⟨x, ?_, ?_⟩
  · rw [hmx, hx]
    have hw : 1 ≤ W := hpos _ (hK.trans hR)
    calc A * B^2 * C = (A*B)*(B*C) := by ring
      _ < (A*B)*V := Nat.mul_lt_mul_of_pos_left hBC (Nat.mul_pos hA hB)
      _ ≤ A*B*W*V := Nat.mul_le_mul_right _
        (by simpa using Nat.mul_le_mul_left (A*B) hw)
  · have hpr (p : ℕ) (hp : p ∈ U ∪ D ∪ K ∪ P) : p.Prime :=
      (mem_union.mp hp).elim (fun h ↦ Nat.prime_of_mem_primesLE (hUPS h)) (fun h ↦ (hP p h).1)
    have hpe (p : ℕ) : 0 < e p := by
      by_cases h : p ∈ U
      · simpa [e, h] using hlog p (hDS h)
      · simp [e, h]
    have hgm : g (m q) = ∑ p ∈ S, oldPart q p := by
      rw [show m q = ∏ p ∈ S, oldPart q p from Nat.lcmUpto_eq_prod_pow_log q]
      exact g_prime_product (fun _ hp ↦ Nat.prime_of_mem_primesLE hp) hlog
    have hdSum : (∑ p ∈ S \ D, oldPart q p) + (∑ p ∈ D, oldPart q p) =
        ∑ p ∈ S, oldPart q p := sum_sdiff hD
    have hrSum : (∑ p ∈ U, oldPart q p) + (∑ p ∈ R, oldPart q p) =
        ∑ p ∈ S \ D, oldPart q p := sum_sdiff hr
    have hdown : (∑ p ∈ D, oldPart q p) =
        (∑ p ∈ D, (p^2-p)) + (∑ p ∈ D, p) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [oldPart, he p hp]
      have hl : p ≤ p^2 := Nat.le_self_pow (by decide) _
      omega
    change g (∏ p ∈ U ∪ D ∪ K ∪ P, p ^ e p) = _
    rw [g_prime_product hpr (fun p _ ↦ hpe p), sum_union huP, sum_union huK, sum_union huD]
    rw [sum_congr rfl eU, sum_congr rfl eD, sum_congr rfl eK, sum_congr rfl eP, hgm]
    change (∑ p ∈ U, oldPart q p) + _ + _ + _ = _
    rw [← hdSum, ← hrSum, hdown]
    omega


private def scale (q : ℕ) : ℕ := Nat.nthRoot 24 q

private lemma scale_lo (q : ℕ) : scale q ^ 24 ≤ q :=
  Nat.pow_nthRoot_le (.inl (by decide))

private lemma scale_hi {q : ℕ} (ht : 100 ≤ scale q) : q ≤ 2 * scale q ^ 24 := by
  have hlt := Nat.lt_pow_nthRoot_add_one (n := 24) (by decide) q
  change q < (scale q+1)^24 at hlt
  have htr : (100 : ℝ) ≤ ↑(scale q) := by exact_mod_cast ht
  have hfactor : ((scale q : ℝ)+1) ≤ (101/100)*(scale q : ℝ) := by linarith
  have hh : ((scale q : ℝ)+1)^24 ≤ 2*(scale q : ℝ)^24 := by
    calc
      _ ≤ ((101/100)*(scale q : ℝ))^24 := by gcongr
      _ ≤ _ := by rw [mul_pow]; gcongr; norm_num
  have hnat : (scale q+1)^24 ≤ 2*(scale q)^24 := by exact_mod_cast hh
  exact hlt.le.trans hnat

private lemma tendsto_scale : Tendsto scale atTop atTop :=
  tendsto_atTop.2 fun n ↦ (eventually_ge_atTop (n^24)).mono fun q hq ↦
    (Nat.le_nthRoot_iff (by decide : 24 ≠ 0)).2 hq

private lemma rpow_capacity {t z : ℝ} {k j : ℕ} (ht : 1 ≤ t) (hz : t^k ≤ z)
    (hj : (j : ℝ) ≤ (k : ℝ)*(23/24)) :
    t^j ≤ z^(23/24 : ℝ) := by
  calc
    _ = t^(j : ℝ) := (rpow_natCast ..).symm
    _ ≤ t^((k : ℝ)*(23/24)) := rpow_le_rpow_of_exponent_le ht hj
    _ = (t^k)^(23/24 : ℝ) := by rw [rpow_mul (by positivity), rpow_natCast]
    _ ≤ _ := rpow_le_rpow (by positivity) hz (by norm_num)

private noncomputable def newPrimes (q : ℕ) := band q ((121/100 : ℝ)*q)
private noncomputable def largeSquares (q : ℕ) := band ((100/121 : ℝ)*√q) (√q)
private noncomputable def middleSquares (t : ℕ) := band ((1/2 : ℝ)*(t : ℝ)^10) ((t : ℝ)^10)
private noncomputable def dropPrimes (q : ℕ) := band (√q) (2*√q)
private noncomputable def fillPrimes (t : ℕ) := band ((1/2 : ℝ)*(t : ℝ)^8) ((t : ℝ)^8)

private lemma sqrt_scale {q : ℕ} : (scale q : ℝ)^12 ≤ √q := by
  have hq : (scale q : ℝ)^24 ≤ (q : ℝ) := by exact_mod_cast scale_lo q
  rw [← sq_sqrt (Nat.cast_nonneg q)] at hq
  apply le_of_not_gt
  intro h
  have hs := pow_lt_pow_left₀ h (sqrt_nonneg _) (by decide : 2 ≠ 0)
  rw [← pow_mul] at hs
  exact (not_lt_of_ge hq) hs

private lemma pools : ∀ᶠ q : ℕ in atTop,
    1000 ≤ scale q ∧
    10*scale q^11 ≤ (newPrimes q).card ∧
    19*scale q^11 ≤ (largeSquares q).card ∧
    scale q^5 ≤ (middleSquares (scale q)).card ∧
    scale q^9 ≤ (dropPrimes q).card ∧
    scale q^7 ≤ (fillPrimes (scale q)).card := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hroot := tendsto_sqrt_atTop.comp hcast
  have hpow (k : ℕ) (hk : 0 < k) :
      Tendsto (fun q : ℕ ↦ (scale q : ℝ)^k) atTop atTop := by
    simpa only [Function.comp_def, rpow_natCast] using
      (tendsto_rpow_atTop (show 0 < (k : ℝ) by exact_mod_cast hk)).comp (hcast.comp tendsto_scale)
  have hnew := hcast.eventually (band_card 1 (121/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hsq := hroot.eventually (band_card (100/121) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hmed := (hpow 10 (by decide)).eventually
    (band_card (1/2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hdrop := hroot.eventually (band_card 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hfill := (hpow 8 (by decide)).eventually
    (band_card (1/2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  filter_upwards [tendsto_scale.eventually (eventually_ge_atTop 1000), hnew, hsq, hmed, hdrop, hfill]
    with q ht hn hs hm hd hf
  simp only [one_mul] at hn hs hm hd hf
  have ht1 : (1 : ℝ) ≤ (scale q : ℝ) := by exact_mod_cast (show 1 ≤ scale q by omega)
  have ht19 : (19 : ℝ) ≤ (scale q : ℝ) := by exact_mod_cast (show 19 ≤ scale q by omega)
  have h24 : (scale q : ℝ)^24 ≤ (q : ℝ) := by exact_mod_cast scale_lo q
  refine ⟨ht, ?_, ?_, ?_, ?_, ?_⟩
  · have h : (scale q : ℝ)^12 ≤ (newPrimes q).card :=
      (rpow_capacity ht1 h24 (j := 12) (by norm_num)).trans hn
    have h10 : (10 : ℝ)*(scale q : ℝ)^11 ≤ (scale q : ℝ)^12 := by
      rw [show (scale q : ℝ)^12 = (scale q : ℝ)^11*(scale q : ℝ) by rw [← pow_succ]]
      rw [mul_comm (10 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact_mod_cast h10.trans h
  · have h : (scale q : ℝ)^ (23/2 : ℝ) ≤ (largeSquares q).card := by
      have he : (scale q : ℝ)^(23/2 : ℝ) ≤ (√(q : ℝ))^(23/24 : ℝ) := by
        calc
          _ = (((scale q : ℝ)^12) ^ (23/24 : ℝ)) := by
            rw [← rpow_natCast, ← rpow_mul (by positivity)]
            norm_num
          _ ≤ _ := rpow_le_rpow (by positivity) sqrt_scale (by norm_num)
      exact he.trans hs
    have h2 : (19 : ℝ) ≤ √(scale q : ℝ) := by
      rw [le_sqrt (by norm_num) (by positivity)]
      have hh : (1000 : ℝ) ≤ (scale q : ℝ) := by exact_mod_cast ht
      linarith
    have h19 : (19 : ℝ)*(scale q : ℝ)^11 ≤ (scale q : ℝ)^(23/2 : ℝ) := by
      rw [show (23/2 : ℝ) = 1/2 + 11 by norm_num, rpow_add (by positivity), ← sqrt_eq_rpow,
        show (11 : ℝ) = (11 : ℕ) by norm_num, rpow_natCast]
      gcongr
    exact_mod_cast h19.trans h
  · have h : (scale q : ℝ)^5 ≤ ((middleSquares (scale q)).card : ℝ) :=
      (rpow_capacity (j := 5) (k := 10) ht1 le_rfl (by norm_num)).trans hm
    exact_mod_cast h
  · exact_mod_cast (rpow_capacity (j := 9) ht1 sqrt_scale (by norm_num)).trans hd
  · have h : (scale q : ℝ)^7 ≤ ((fillPrimes (scale q)).card : ℝ) :=
      (rpow_capacity (j := 7) (k := 8) ht1 le_rfl (by norm_num)).trans hf
    exact_mod_cast h

private lemma lower_sum {s : Finset ℕ} {w : ℕ → ℕ} {a b : ℕ}
    (h : ∀ p ∈ s, a ≤ b * w p) :
    s.card * a ≤ b * ∑ p ∈ s, w p := by
  simpa only [Finset.mul_sum, sum_const, Nat.nsmul_eq_mul] using (sum_le_sum h)

private lemma upper_sum {s : Finset ℕ} {w : ℕ → ℕ} {a b : ℕ}
    (h : ∀ p ∈ s, b * w p ≤ a) :
    b * (∑ p ∈ s, w p) ≤ s.card * a := by
  simpa only [Finset.mul_sum, sum_const, Nat.nsmul_eq_mul] using (sum_le_sum h)

private lemma gap_pow {t c i j : ℕ} (ht : 0 < t) (hc : c ≤ t) (hij : i < j) :
    c*t^i ≤ t^j :=
  calc c*t^i ≤ t*t^i := Nat.mul_le_mul_right _ hc
    _ = t^(i+1) := by rw [pow_succ, mul_comm]
    _ ≤ t^j := Nat.pow_le_pow_right ht hij

private lemma weight_ge {p : ℕ} (hp : p.Prime) : p^2 ≤ 2*(p^2-p) := by
  have h := Nat.mul_le_mul_right p hp.two_le
  rw [← pow_two] at h
  omega

-- The large square downgrades finance the new primes. Medium square
-- downgrades and singleton removals make the discrepancy small enough
-- for the subset sums of the reserved primes to absorb it exactly.
private lemma witness {q : ℕ} (ht : 1000 ≤ scale q)
    (hnew : 10*scale q^11 ≤ (newPrimes q).card)
    (hlarge : 19*scale q^11 ≤ (largeSquares q).card)
    (hmiddle : scale q^5 ≤ (middleSquares (scale q)).card)
    (hdrop : scale q^9 ≤ (dropPrimes q).card)
    (hfill : scale q^7 ≤ (fillPrimes (scale q)).card) :
    ∃ x, m q < x ∧ g x = g (m q) := by
  let t := scale q
  let F := Nat.primesLE (t^8)
  let w := fun p : ℕ ↦ p^2-p
  have ht0 : 0 < t := by omega
  have ht' : (1000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hpow {i j : ℕ} (h : i ≤ j) : t^i ≤ t^j := Nat.pow_le_pow_right ht0 h
  have hgap {c i j : ℕ} (hc : c ≤ 1000) (hij : i < j) : c*t^i ≤ t^j :=
    gap_pow ht0 (hc.trans ht) hij
  have hql : t^24 ≤ q := scale_lo q
  have hqu : q ≤ 2*t^24 := scale_hi (by omega)
  have hq : 1 < q := by
    have hh : 1000* t^0 ≤ t^24 := hgap (by decide) (by decide)
    simp at hh
    omega
  have hqr : (1 : ℝ) < q := by exact_mod_cast hq
  have hqur : (q : ℝ) ≤ 2*(t : ℝ)^24 := by exact_mod_cast hqu
  have hsq : (√(q : ℝ))^2 = q := sq_sqrt (by positivity)
  have hsl : (t : ℝ)^12 ≤ √(q : ℝ) := sqrt_scale
  have hsq' : (1000 : ℝ) ≤ √(q : ℝ) := by
    apply le_trans _ hsl
    exact_mod_cast (by simpa using (hgap (c := 1000) (i := 0) (j := 12) (by decide) (by decide)))
  have hsu : 2*√(q : ℝ) ≤ 3*(t : ℝ)^12 := by
    have hsq2 : (2*√(q : ℝ))^2 ≤ (3*(t : ℝ)^12)^2 := by
      rw [mul_pow, hsq, mul_pow, ← pow_mul]
      norm_num
      linarith only [hqur, show 0 ≤ (t : ℝ)^24 by positivity]
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq2
  have hs_lt : (t : ℝ)^10 < (100/121 : ℝ)*√(q : ℝ) := by
    have hh : (2 : ℝ)*(t : ℝ)^10 ≤ (t : ℝ)^12 := by exact_mod_cast hgap (by decide) (by decide)
    linarith only [hh, hsl, show (0 : ℝ) < (t : ℝ)^10 by positivity]
  have hf_lt : (t : ℝ)^8 < (1/2 : ℝ)*(t : ℝ)^10 := by
    have hh : (3 : ℝ)*(t : ℝ)^8 ≤ (t : ℝ)^10 := by exact_mod_cast hgap (by decide) (by decide)
    linarith only [hh, show (0 : ℝ) < (t : ℝ)^8 by positivity]
  obtain ⟨P, hP, hPc⟩ := exists_subset_card_eq hnew
  obtain ⟨L, hL, hLc⟩ := exists_subset_card_eq hlarge
  obtain ⟨M, hM, hMc⟩ := exists_subset_card_eq hmiddle
  obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq hdrop
  change P.card = 10*t^11 at hPc
  change L.card = 19*t^11 at hLc
  change M.card = t^5 at hMc
  change J.card = t^9 at hJc
  have p_spec {p : ℕ} (hp : p ∈ P) :
      p.Prime ∧ (q : ℝ) < p ∧ (p : ℝ) ≤ (121/100 : ℝ)*q :=
    (mem_band (by positivity) (by positivity)).1 (hP hp)
  have l_spec {p : ℕ} (hp : p ∈ L) :
      p.Prime ∧ (100/121 : ℝ)*√(q : ℝ) < p ∧ (p : ℝ) ≤ √(q : ℝ) :=
    (mem_band (by positivity) (by positivity)).1 (hL hp)
  have m_spec {p : ℕ} (hp : p ∈ M) :
      p.Prime ∧ (1/2 : ℝ)*(t : ℝ)^10 < p ∧ (p : ℝ) ≤ (t : ℝ)^10 :=
    (mem_band (by positivity) (by positivity)).1 (hM hp)
  have j_spec {p : ℕ} (hp : p ∈ J) :
      p.Prime ∧ √(q : ℝ) < p ∧ (p : ℝ) ≤ 2*√(q : ℝ) :=
    (mem_band (by positivity) (by positivity)).1 (hJ hp)
  have l_powers {p : ℕ} (hp : p ∈ L) : p^2 ≤ q ∧ q < p^3 := by
    obtain ⟨hprime, hlo, hhi⟩ := l_spec hp
    have hp0 : (0 : ℝ) ≤ p := by positivity
    have hlow : (1/2 : ℝ)*(q : ℝ) < (p : ℝ)^2 := by
      have hpow' := pow_lt_pow_left₀ hlo (by positivity) (by decide : 2 ≠ 0)
      rw [mul_pow, hsq] at hpow'
      linarith only [hpow', hqr]
    have hhi'  := pow_le_pow_left₀ hp0 hhi 2
    rw [hsq] at hhi'
    have htwo : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    have hthree : (q : ℝ) < (p : ℝ)^3 := by
      rw [pow_succ]
      linarith only [hlow, mul_le_mul_of_nonneg_left htwo (sq_nonneg (p : ℝ))]
    exact ⟨by exact_mod_cast hhi', by exact_mod_cast hthree⟩
  have m_powers {p : ℕ} (hp : p ∈ M) : p^2 ≤ q ∧ q < p^3 := by
    obtain ⟨hprime, hlo, hhi⟩ := m_spec hp
    have h20 : t^20 ≤ q := (hpow (by decide)).trans hql
    have hhi' := pow_le_pow_left₀ (Nat.cast_nonneg p) hhi 2
    rw [← pow_mul] at hhi'
    have h20' : (t : ℝ)^20 ≤ q := by exact_mod_cast h20
    have h3 := pow_lt_pow_left₀ hlo (by positivity) (by decide : 3 ≠ 0)
    rw [mul_pow, ← pow_mul] at h3
    have h30 : (16 : ℝ)*(t : ℝ)^24 ≤ (t : ℝ)^30 := by exact_mod_cast hgap (by decide) (by decide)
    exact ⟨by exact_mod_cast hhi'.trans h20', by exact_mod_cast (show (q : ℝ) < (p : ℝ)^3 by linarith only [hqur, h3, h30])⟩
  have j_power {p : ℕ} (hp : p ∈ J) : p ≤ q ∧ q < p^2 := by
    have h₁ : (2 : ℝ)*√(q : ℝ) ≤ q := by
      have hh := mul_le_mul_of_nonneg_left hsq' (sqrt_nonneg (q : ℝ))
      rw [← pow_two, hsq] at hh
      linarith only [hh, sqrt_nonneg (q : ℝ)]
    have h₂ := pow_lt_pow_left₀ (j_spec hp).2.1 (sqrt_nonneg _) (by decide : 2 ≠ 0)
    rw [hsq] at h₂
    exact ⟨by exact_mod_cast (j_spec hp).2.2.trans h₁, by exact_mod_cast h₂⟩
  have hFq : F ⊆ Nat.primesLE q := Nat.primesLE_mono ((hpow (by decide)).trans hql)
  have F_card : F.card ≤ t^8+1 := by
    apply (card_le_card (t := range (t^8+1)) ?_).trans_eq (card_range _)
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primesLE hp))
  let N := ∑ p ∈ P, p
  let H := ∑ p ∈ F, oldPart q p
  have n_lo : (10*t^11)*q ≤ N := by
    have hh := lower_sum (s := P) (w := id) (a := q) (b := 1) fun p hp ↦ by
      have h : q < p := by exact_mod_cast (p_spec hp).2.1
      simpa using h.le
    simpa [hPc, N] using hh
  have n_hi : 100*N ≤ 1210*(t^11*q) := by
    have hh := upper_sum (s := P) (w := id) (a := 121*q) (b := 100) fun p hp ↦ by
      exact_mod_cast (show 100*(p : ℝ) ≤ 121*(q : ℝ) by linarith only [(p_spec hp).2.2])
    rw [hPc, show 10*t^11*(121*q) = 1210*(t^11*q) by ring] at hh
    exact hh
  have hH : H ≤ N := by
    have hh : H ≤ F.card*q := by
      dsimp [H]
      have hs := sum_le_sum (s := F) (g := fun _ ↦ q)
        (fun p _ ↦ oldPart_le (p := p) hq.ne_zero)
      simpa only [sum_const, Nat.nsmul_eq_mul] using hs
    have hc : F.card ≤ 10*t^11 := by
      have h := hpow (i := 8) (j := 11) (by decide)
      have hp : 0 < t^11 := pow_pos ht0 _
      omega
    exact hh.trans ((Nat.mul_le_mul_right _ hc).trans n_lo)
  have l_lo (p : ℕ) (hp : p ∈ L) : 2*q ≤ 3*w p := by
    have hp0 : (0 : ℝ) ≤ p := by positivity
    have hh := pow_lt_pow_left₀ (l_spec hp).2.1 (by positivity) (by decide : 2 ≠ 0)
    rw [mul_pow, hsq] at hh
    have hpp : (p : ℝ) ≤ (q : ℝ)/1000 := by
      have hh' := mul_le_mul_of_nonneg_left hsq' (sqrt_nonneg (q : ℝ))
      rw [← pow_two, hsq] at hh'
      linarith only [hh', (l_spec hp).2.2]
    have hc : (2 : ℝ)*(q : ℝ) ≤ 3*((p : ℝ)^2-p) := by linarith only [hh, hpp, hqr]
    have hcast : (w p : ℝ) = (p : ℝ)^2-p := by
      dsimp [w]
      rw [Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) p), Nat.cast_pow]
    rw [← hcast] at hc
    exact_mod_cast hc
  have l_hi (p : ℕ) (hp : p ∈ L) : w p ≤ q :=
    (Nat.sub_le _ _).trans (l_powers hp).1
  have l_sum : N + 7 ≤ ∑ p ∈ L, w p := by
    have hh := lower_sum l_lo
    rw [hLc, show 19*t^11*(2*q)=38*(t^11*q) by ring] at hh
    have hv : 1000 ≤ t^11*q := by
      have hc : 1000*t^0 ≤ t^11 := hgap (by decide) (by decide)
      simpa using hc.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < q))
    omega
  have m_sum : q ≤ ∑ p ∈ M, w p := by
    have hh := lower_sum (s := M) (w := w) (a := t^20) (b := 8) fun p hp ↦ by
      have h := pow_lt_pow_left₀ (m_spec hp).2.1 (by positivity) (by decide : 2 ≠ 0)
      rw [mul_pow, ← pow_mul] at h
      have hp' : t^20 ≤ 4*p^2 := by
        exact_mod_cast (show (t : ℝ)^20 ≤ 4*(p : ℝ)^2 by linarith only [h])
      have hp'' := weight_ge (m_spec hp).1
      dsimp [w]
      omega
    rw [hMc, ← pow_add] at hh
    have h25 : 16*t^24 ≤ t^(5+20) := hgap (by decide) (by decide)
    omega
  have m_hi (p : ℕ) (hp : p ∈ M) : w p ≤ t^20 := by
    have hh : p ≤ t^10 := by exact_mod_cast (m_spec hp).2.2
    exact (Nat.sub_le ..).trans (by simpa [← pow_mul] using Nat.pow_le_pow_left hh 2)
  have j_sum : t^20 ≤ ∑ p ∈ J, p := by
    have hh := lower_sum (s := J) (w := id) (a := t^12) (b := 1) fun p hp ↦ by
      have hle : t^12 ≤ p := by
        exact_mod_cast (show (t : ℝ)^12 ≤ (p : ℝ) by linarith only [hsl, (j_spec hp).2.1])
      simpa using hle
    rw [hJc, ← pow_add] at hh
    simpa using (hpow (i := 20) (j := 9+12) (by decide)).trans (by simpa using hh)
  have j_hi (p : ℕ) (hp : p ∈ J) : p ≤ 3*t^12 := by
    exact_mod_cast (j_spec hp).2.2.trans hsu
  have f_sum : 3*t^12+14 ≤ primeSum (t^8) := by
    have hfsub : fillPrimes t ⊆ F := by
      intro p hp
      have hs : p.Prime ∧ (1/2 : ℝ)*(t : ℝ)^8 < p ∧ (p : ℝ) ≤ (t : ℝ)^8 :=
        (mem_band (by positivity) (by positivity)).1 hp
      exact Nat.mem_primesLE.mpr ⟨by exact_mod_cast hs.2.2, hs.1⟩
    have hh := lower_sum (s := fillPrimes t) (w := id) (a := t^8) (b := 2) fun p hp ↦ by
      have hs : p.Prime ∧ (1/2 : ℝ)*(t : ℝ)^8 < p ∧ (p : ℝ) ≤ (t : ℝ)^8 :=
        (mem_band (by positivity) (by positivity)).1 hp
      exact_mod_cast (show (t : ℝ)^8 ≤ 2*(p : ℝ) by linarith only [hs.2.1])
    have hh' := (Nat.mul_le_mul_right (t^8) hfill).trans hh
    rw [← pow_add] at hh'
    have hg : 1000*t^12 ≤ t^(7+8) := hgap (by decide) (by decide)
    have hF := sum_le_sum_of_subset (f := id) hfsub
    have hpos : 0 < t^12 := pow_pos ht0 _
    change (∑ p ∈ fillPrimes t, p) ≤ primeSum (t^8) at hF
    change t^(7+8) ≤ 2*∑ p ∈ fillPrimes t, p at hh'
    omega
  let B := N+7-H
  have hB : B ≤ ∑ p ∈ L, w p := (Nat.sub_le ..).trans l_sum
  obtain ⟨A, hAL, hAlo, hAhi⟩ := greedy (show 0 < q by omega) l_hi hB
  let B' := B - ∑ p ∈ A, w p
  have hB' : B' ≤ ∑ p ∈ M, w p := by
    have : B' ≤ q := by dsimp [B']; omega
    exact this.trans m_sum
  obtain ⟨C, hCM, hClo, hChi⟩ := greedy (pow_pos ht0 20) m_hi hB'
  let B'' := B' - ∑ p ∈ C, w p
  have hB'' : B'' ≤ ∑ p ∈ J, p := by
    have : B'' ≤ t^20 := by dsimp [B'']; omega
    exact this.trans j_sum
  obtain ⟨I, hIJ, hIlo, hIhi⟩ := greedy_over (w := id)
    (show 0 < 3*t^12 by positivity) j_hi hB''
  change B'' ≤ (∑ p ∈ I, p) at hIlo
  change (∑ p ∈ I, p) < B'' + 3*t^12 at hIhi
  let E := 7 + ((∑ p ∈ I, p) - B'')
  have ht8 : 13 ≤ t^8 := by
    have hh : 13*t^0 ≤ t^8 := hgap (by decide) (by decide)
    simpa using hh
  obtain ⟨K, hKF, hKsum⟩ := primeSum_interval (t^8) ht8 E (by dsimp [E]; omega)
    (by dsimp [E]; omega)
  have hAC : Disjoint A C := disjoint_left.mpr fun p hp hp' ↦
    (not_lt_of_ge (m_spec (hCM hp')).2.2) (hs_lt.trans (l_spec (hAL hp)).2.1)
  have hFI : Disjoint F I := disjoint_left.mpr fun p hp hp' ↦ by
    have hp8 : (p : ℝ) ≤ (t : ℝ)^8 := by exact_mod_cast Nat.le_of_mem_primesLE hp
    have h812 : (t : ℝ)^8 ≤ (t : ℝ)^12 := by exact_mod_cast hpow (by decide)
    exact (not_lt_of_ge (hp8.trans (h812.trans hsl))) (j_spec (hIJ hp')).2.1
  have hD : A ∪ C ⊆ Nat.primesLE q := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact Nat.mem_primesLE.mpr ⟨(Nat.le_self_pow (by decide) p).trans (l_powers (hAL hp)).1,
        (l_spec (hAL hp)).1⟩
    · exact Nat.mem_primesLE.mpr ⟨(Nat.le_self_pow (by decide) p).trans (m_powers (hCM hp)).1,
        (m_spec (hCM hp)).1⟩
  have hR : F ∪ I ⊆ Nat.primesLE q :=
    union_subset hFq (fun p hp ↦ Nat.mem_primesLE.mpr ⟨(j_power (hIJ hp)).1, (j_spec (hIJ hp)).1⟩)
  have hdr : Disjoint (A ∪ C) (F ∪ I) := by
    apply disjoint_left.mpr
    intro p hp hp'
    rcases mem_union.mp hp' with hf | hi
    · have hp8 : (p : ℝ) ≤ (t : ℝ)^8 := by exact_mod_cast Nat.le_of_mem_primesLE hf
      rcases mem_union.mp hp with ha | hc
      · exact (not_lt_of_ge hp8) (hf_lt.trans ((show (1/2 : ℝ)*(t : ℝ)^10 ≤ (t : ℝ)^10 by
          linarith only [show 0 ≤ (t : ℝ)^10 by positivity]).trans_lt
          (hs_lt.trans (l_spec (hAL ha)).2.1)))
      · exact (not_lt_of_ge hp8) (hf_lt.trans (m_spec (hCM hc)).2.1)
    · have hi' := (j_spec (hIJ hi)).2.1
      rcases mem_union.mp hp with ha | hc
      · exact hi'.not_ge (l_spec (hAL ha)).2.2
      · have h1012 : (t : ℝ)^10 ≤ (t : ℝ)^12 := by exact_mod_cast hpow (by decide)
        exact hi'.not_ge ((m_spec (hCM hc)).2.2.trans (h1012.trans hsl))
  apply assemble hq (A ∪ C) (F ∪ I) K P hD hR
    (hKF.trans (subset_union_left : F ⊆ F ∪ I)) (fun p hp ↦ ⟨(p_spec hp).1, by exact_mod_cast (p_spec hp).2.1⟩) hdr
  · intro p hp
    rcases mem_union.mp hp with ha | hc
    · exact exponent_two (l_spec (hAL ha)).1 (l_powers (hAL ha)).1 (l_powers (hAL ha)).2
    · exact exponent_two (m_spec (hCM hc)).1 (m_powers (hCM hc)).1 (m_powers (hCM hc)).2
  · rw [sum_union hAC, sum_union hFI]
    have hIeq : (∑ p ∈ I, oldPart q p) = ∑ p ∈ I, p := by
      refine sum_congr rfl fun p hp ↦ ?_
      rw [oldPart, exponent_one (j_spec (hIJ hp)).1 (j_power (hIJ hp)).1 (j_power (hIJ hp)).2, pow_one]
    rw [hIeq, hKsum]
    change (∑ p ∈ A, w p) + (∑ p ∈ C, w p) + (H + ∑ p ∈ I, p) = E + N
    dsimp [E, B'', B', B] at *
    omega
  · rw [card_union_of_disjoint hAC, card_union_of_disjoint hFI, hPc]
    have h1 := card_le_card hAL
    have h2 := card_le_card hCM
    have h3 := card_le_card hIJ
    rw [hLc] at h1
    rw [hMc] at h2
    rw [hJc] at h3
    have h59 := hpow (i := 5) (j := 9) (by decide)
    have h89 := hpow (i := 8) (j := 9) (by decide)
    have h911 : 1000*t^9 ≤ t^11 := hgap (by decide) (by decide)
    have hp : 0 < t^9 := pow_pos ht0 _
    change A.card + C.card + 2*(F.card + I.card) < 2*(10*t^11)
    omega

private lemma eventually_witness : ∀ᶠ q : ℕ in atTop, ∃ x, m q < x ∧ g x = g (m q) := by
  filter_upwards [pools] with q hq
  exact witness hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2

end Proof_S_oeis_a038701

open Proof_S_oeis_a038701 OMA.S_oeis_a038701 in
theorem OMA.solution : type_of% @OMA.S_oeis_a038701.main := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 eventually_witness
  refine (Set.finite_lt_nat N).subset ?_
  intro q hq
  change IsTerm q at hq
  change q < N
  apply lt_of_not_ge
  intro hqN
  obtain ⟨x, hx, hg⟩ := hN q hqN
  have hf : x ≤ f (g (m q)) := le_csSup (bdd_fiber _) hg
  exact hx.not_ge (hq.2 ▸ hf)
