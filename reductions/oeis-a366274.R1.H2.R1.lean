import OMAReductions.R_oeis_a366274_R1
import Mathlib

/-!
Reduction of the Rosser–Schoenfeld upper bound `π(x) ≤ x / log x · (1 + 3 / (2 log x))` for
`x ≥ 599` (Rosser–Schoenfeld 1962, Corollary 1).

For `x ≥ 9·10^7` we assume the explicit Chebyshev bound `|θ(x) - x| ≤ x / log³ x`
(Dusart, Estimates of some functions over primes without R.H., 2010, Theorem 5.2); the same
statement is the hypothesis `Firoozbakht.firoozbakht_conjecture_consequence.R1.H1.R1.H1`, so one
proof of it serves both. Mathlib's identity `π(x) = θ(x) / log x + ∫₂ˣ θ(t) / (t log² t) dt`, taken
at `x` and at `a = e^19` (so that `log a = 19`), gives
`π(x) = π(a) - θ(a) / 19 + θ(x) / log x + ∫ₐˣ θ(t) / (t log² t) dt`. On `[a, x]` the integrand is at
most `1/log² t + 1/log⁵ t`, which is at most the derivative of `t / log² t + 2.5 t / log³ t`, so the
integral is bounded by the difference of that function (fundamental theorem of calculus, Mathlib's
`integral_le_sub_of_hasDeriv_right_of_le`). With `π(e^19) ≤ 9950346` the constant terms are
negative (about -1555) and the remaining terms `x / log⁴ x + 2.5 x / log³ x` are below
`x / (2 log² x)`. The range `599 ≤ x ≤ 178482301` is a finite computation and stays a separate
hypothesis (checked numerically: the smallest margin there is 4.3, at x = 661).
-/

namespace OMA.R_oeis_a366274_R1_H2_R1

open Real Finset Nat Chebyshev


/-- `π ⌊x⌋ - π ⌊a⌋` through `θ` and the integral of `θ(t) / (t log² t)` (from Mathlib's
`primeCounting_eq_theta_div_log_add_integral`). -/
lemma pi_split {a x : ℝ} (ha : 2 ≤ a) (hax : a ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) = Nat.primeCounting ⌊a⌋₊ - θ a / Real.log a + θ x / Real.log x +
      ∫ t in a..x, θ t / (t * Real.log t ^ 2) := by
  rw [primeCounting_eq_theta_div_log_add_integral (by linarith),
    primeCounting_eq_theta_div_log_add_integral ha]
  have hi : MeasureTheory.IntegrableOn (fun t ↦ θ t / (t * Real.log t ^ 2)) (Set.Icc 2 x) :=
    integrableOn_theta_div_id_mul_log_sq x
  have h1 : IntervalIntegrable (fun t ↦ θ t / (t * Real.log t ^ 2)) MeasureTheory.volume 2 a :=
    (hi.mono_set (by rw [Set.uIcc_of_le ha]; exact Set.Icc_subset_Icc le_rfl hax)).intervalIntegrable
  have h2 : IntervalIntegrable (fun t ↦ θ t / (t * Real.log t ^ 2)) MeasureTheory.volume a x :=
    (hi.mono_set (by rw [Set.uIcc_of_le hax]; exact Set.Icc_subset_Icc ha le_rfl)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  ring

lemma hasDerivAt_div_log_pow (k : ℕ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s : ℝ ↦ s / Real.log s ^ k)
      (1 / Real.log t ^ k - k / Real.log t ^ (k + 1)) t := by
  have hl : 0 < Real.log t := Real.log_pos ht
  have ht0 : t ≠ 0 := by linarith
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.log s ^ k) (k * Real.log t ^ (k - 1) * t⁻¹) t :=
    (Real.hasDerivAt_log ht0).pow k
  have h2 : HasDerivAt (fun s : ℝ ↦ s / Real.log s ^ k)
      ((1 * Real.log t ^ k - t * (k * Real.log t ^ (k - 1) * t⁻¹)) / (Real.log t ^ k) ^ 2) t :=
    (hasDerivAt_id' t).div h1 (pow_ne_zero k hl.ne')
  convert h2 using 1
  rcases k with _ | k
  · simp
  · simp only [Nat.cast_succ, Nat.add_sub_cancel]
    field_simp
    ring

lemma integrable_on_sub {a x : ℝ} (ha : 2 ≤ a) :
    MeasureTheory.IntegrableOn (fun t ↦ θ t / (t * Real.log t ^ 2)) (Set.Icc a x) :=
  (integrableOn_theta_div_id_mul_log_sq x).mono_set (Set.Icc_subset_Icc ha le_rfl)

lemma exp19_bounds : (178482300.7 : ℝ) < Real.exp 19 ∧ Real.exp 19 < 178482301.2 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_one_gt_d9
  have e : Real.exp 19 = Real.exp 1 ^ 19 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  constructor
  · calc (178482300.7 : ℝ) < 2.7182818283 ^ 19 := by norm_num
      _ < Real.exp 1 ^ 19 := by gcongr
  · calc Real.exp 1 ^ 19 < 2.7182818286 ^ 19 := by gcongr
      _ < 178482301.2 := by norm_num

lemma log_ge_19 {x : ℝ} (hx : Real.exp 19 ≤ x) : 19 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 19) hx)]
  exact hx

/-- Dusart's explicit Chebyshev bound (2010, Theorem 5.2) from `9·10^7` on. -/
def H1 : Prop := ∀ x : ℝ, 90000000 ≤ x →
  |Chebyshev.theta x - x| ≤ x / Real.log x ^ 3

/-- The finite range below `e^19 ≈ 178482301`. -/
def H2 : Prop := ∀ x : ℕ, 599 ≤ x → x < 178482302 →
  (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log x * (1 + 3 / (2 * Real.log x))

/-- The prime count at `e^19` (the exact value is 9950346). -/
def H3 : Prop := Nat.primeCounting 178482301 ≤ 9950346

/-- `θ(t) / (t log² t) ≤ (d/dt) (t / log² t + 2.5 t / log³ t)` for `t ≥ e^19`. -/
lemma integrand_le (h1 : H1) {t : ℝ} (ht : Real.exp 19 ≤ t) :
    θ t / (t * Real.log t ^ 2) ≤
      (1 / Real.log t ^ 2 - 2 / Real.log t ^ (2 + 1)) +
        2.5 * (1 / Real.log t ^ 3 - 3 / Real.log t ^ (3 + 1)) := by
  have hb := exp19_bounds
  have ht9 : (90000000 : ℝ) ≤ t := by linarith
  have hL := log_ge_19 ht
  set L := Real.log t with hLdef
  have hL0 : 0 < L := by linarith
  have ht0 : 0 < t := by linarith
  have hθ := (abs_le.mp (h1 t ht9)).2
  rw [← hLdef] at hθ
  have hθ' : θ t ≤ t + t / L ^ 3 := by linarith
  have e1 : (t + t / L ^ 3) / (t * L ^ 2) = 1 / L ^ 2 + 1 / L ^ 5 := by
    field_simp
  have hle : θ t / (t * L ^ 2) ≤ (t + t / L ^ 3) / (t * L ^ 2) :=
    div_le_div_of_nonneg_right hθ' (by positivity)
  rw [e1] at hle
  have e2 : (1 / L ^ 2 - 2 / L ^ (2 + 1)) + 2.5 * (1 / L ^ 3 - 3 / L ^ (3 + 1)) -
      (1 / L ^ 2 + 1 / L ^ 5) = (0.5 * L ^ 2 - 7.5 * L - 1) / L ^ 5 := by
    field_simp
    ring
  have hpos : 0 ≤ (0.5 * L ^ 2 - 7.5 * L - 1) / L ^ 5 := by
    apply div_nonneg _ (by positivity)
    nlinarith
  linarith

set_option maxHeartbeats 1000000 in
theorem large (h1 : H1) (h3 : H3) (x : ℕ) (hx : 178482302 ≤ x) :
    (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log x * (1 + 3 / (2 * Real.log x)) := by
  have hb := exp19_bounds
  set a := Real.exp 19 with ha
  set X : ℝ := (x : ℝ) with hX
  have hxR : (178482302 : ℝ) ≤ X := by rw [hX]; exact_mod_cast hx
  have haX : a ≤ X := by linarith
  have ha2 : (2 : ℝ) ≤ a := by linarith
  have hsplit := pi_split ha2 haX
  rw [hX, Nat.floor_natCast, ← hX] at hsplit
  have hloga : Real.log a = 19 := Real.log_exp 19
  rw [hloga] at hsplit
  -- the count at a
  have hfa : ⌊a⌋₊ ≤ 178482301 := by
    apply Nat.le_of_lt_succ
    rw [Nat.floor_lt (by linarith)]
    norm_num; linarith
  have hPa : (Nat.primeCounting ⌊a⌋₊ : ℝ) ≤ 9950346 := by
    have := (Nat.monotone_primeCounting hfa).trans h3
    exact_mod_cast this
  -- θ at a and at x
  have hθa := (abs_le.mp (h1 a (by linarith))).1
  rw [hloga] at hθa
  have hL := log_ge_19 haX
  set L := Real.log X with hLdef
  have hL0 : 0 < L := by linarith
  have hθx := (abs_le.mp (h1 X (by linarith))).2
  rw [← hLdef] at hθx
  -- the integral
  set G : ℝ → ℝ := fun s ↦ s / Real.log s ^ 2 + 2.5 * (s / Real.log s ^ 3) with hG
  have hderiv : ∀ t, a ≤ t → HasDerivAt G ((1 / Real.log t ^ 2 - 2 / Real.log t ^ (2 + 1)) +
      2.5 * (1 / Real.log t ^ 3 - 3 / Real.log t ^ (3 + 1))) t := by
    intro t ht
    have ht1 : 1 < t := by linarith
    have d2 := hasDerivAt_div_log_pow 2 ht1
    have d3 := hasDerivAt_div_log_pow 3 ht1
    push_cast at d2 d3
    exact d2.add (d3.const_mul 2.5)
  have hint : (∫ t in a..X, θ t / (t * Real.log t ^ 2)) ≤ G X - G a := by
    apply intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le haX
    · intro t ht
      exact (hderiv t ht.1).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t ht.1.le).hasDerivWithinAt
    · exact integrable_on_sub ha2
    · intro t ht
      exact integrand_le h1 ht.1.le
  have hGa : G a = a / 19 ^ 2 + 2.5 * (a / 19 ^ 3) := by
    simp only [hG, hloga]
  have hGX : G X = X / L ^ 2 + 2.5 * (X / L ^ 3) := by
    simp only [hG, hLdef]
  rw [hGa, hGX] at hint
  -- collect: the constant part is negative
  have hK : (9950346 : ℝ) - (a - a / 19 ^ 3) / 19 - (a / 19 ^ 2 + 2.5 * (a / 19 ^ 3)) ≤ 0 := by
    norm_num; linarith
  have hθx' : θ X / L ≤ (X + X / L ^ 3) / L := div_le_div_of_nonneg_right (by linarith) hL0.le
  have hθa' : (a - a / 19 ^ 3) / 19 ≤ θ a / 19 := div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have e1 : (X + X / L ^ 3) / L = X / L + (X / L ^ 2) / L ^ 2 := by field_simp
  have e2 : X / L ^ 3 = (X / L ^ 2) / L := by field_simp
  have e3 : X / L * (1 + 3 / (2 * L)) = X / L + 1.5 * (X / L ^ 2) := by field_simp; ring
  have hu : 0 ≤ X / L ^ 2 := by positivity
  have b1 : (X / L ^ 2) / L ^ 2 ≤ (X / L ^ 2) / 361 :=
    div_le_div_of_nonneg_left hu (by norm_num) (by nlinarith)
  have b2 : (X / L ^ 2) / L ≤ (X / L ^ 2) / 19 := div_le_div_of_nonneg_left hu (by norm_num) hL
  rw [e3]
  rw [e1] at hθx'
  rw [e2] at hint
  linarith

theorem main : H1 → H2 → H3 → OMA.R_oeis_a366274_R1.H2 := by
  intro h1 h2 h3 x hx
  by_cases h : x < 178482302
  · exact h2 x hx h
  · exact large h1 h3 x (by omega)

end OMA.R_oeis_a366274_R1_H2_R1
