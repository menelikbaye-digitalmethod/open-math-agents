import OMAStatements.S_mo_512381
import Mathlib

namespace OMA.P_mo_512381

open Real

private lemma sin_le_poly5 {y : ℝ} (hy : 0 ≤ y) :
    sin y ≤ y - y ^ 3 / 6 + y ^ 5 / 120 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - sin t := by
    intro t ht
    have hmono : MonotoneOn (fun u => u - sin u) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_id.sub continuous_sin).continuousOn
        ((differentiable_id.sub differentiable_sin).differentiableOn)
        (fun u _ => by
          have hd : HasDerivAt (fun v => v - sin v) (1 - cos u) u :=
            (hasDerivAt_id u).sub (hasDerivAt_sin u)
          rw [hd.deriv]; linarith [cos_le_one u])
    have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simpa using this
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ cos t - (1 - t ^ 2 / 2) := by
    intro t ht
    have hmono : MonotoneOn (fun u => cos u - (1 - u ^ 2 / 2)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop) (by fun_prop)
        (fun u hu => by
          have hd : HasDerivAt (fun v => cos v - (1 - v ^ 2 / 2)) (-sin u - (0 - ↑2 * u ^ (2 - 1) / 2)) u :=
            (hasDerivAt_cos u).sub ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2))
          rw [hd.deriv]; norm_num
          linarith [h1 u (le_of_lt (by simpa using hu))])
    have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simpa using this
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ sin t - (t - t ^ 3 / 6) := by
    intro t ht
    have hmono : MonotoneOn (fun u => sin u - (u - u ^ 3 / 6)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop) (by fun_prop)
        (fun u hu => by
          have hd : HasDerivAt (fun v => sin v - (v - v ^ 3 / 6)) (cos u - (1 - ↑3 * u ^ (3 - 1) / 6)) u :=
            (hasDerivAt_sin u).sub ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))
          rw [hd.deriv]; norm_num
          linarith [h2 u (le_of_lt (by simpa using hu))])
    have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simpa using this
  have h4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - cos t := by
    intro t ht
    have hmono : MonotoneOn (fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - cos u) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop) (by fun_prop)
        (fun u hu => by
          have hd : HasDerivAt (fun v => (1 - v ^ 2 / 2 + v ^ 4 / 24) - cos v)
              ((0 - ↑2 * u ^ (2 - 1) / 2 + ↑4 * u ^ (4 - 1) / 24) - (-sin u)) u :=
            (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
              ((hasDerivAt_pow 4 u).div_const 24)).sub (hasDerivAt_cos u)
          rw [hd.deriv]; norm_num
          linarith [h3 u (le_of_lt (by simpa using hu))])
    have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simpa using this
  have h5 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - sin t := by
    intro t ht
    have hmono : MonotoneOn (fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - sin u) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop) (by fun_prop)
        (fun u hu => by
          have hd : HasDerivAt (fun v => (v - v ^ 3 / 6 + v ^ 5 / 120) - sin v)
              ((1 - ↑3 * u ^ (3 - 1) / 6 + ↑5 * u ^ (5 - 1) / 120) - cos u) u :=
            (((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
              ((hasDerivAt_pow 5 u).div_const 120)).sub (hasDerivAt_sin u)
          rw [hd.deriv]; norm_num
          linarith [h4 u (le_of_lt (by simpa using hu))])
    have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simpa using this
  linarith [h5 y hy]

private lemma sin_pi_mul_le_exp {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    sin (π * x) ≤ π * x * (1 - x) * exp (x * (1 - x)) := by
  have hhalf : ∀ z : ℝ, 0 < z → z ≤ 1 / 2 →
      sin (π * z) ≤ π * z * (1 - z) * exp (z * (1 - z)) := by
    intro z hz0 hz1
    have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4
    have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
    have hsin : sin (π * z) ≤ π * z - (π * z) ^ 3 / 6 + (π * z) ^ 5 / 120 :=
      sin_le_poly5 (by positivity)
    have hu : 0 ≤ z * (1 - z) := by nlinarith
    have hexp : 1 + z * (1 - z) + (z * (1 - z)) ^ 2 / 2 ≤ exp (z * (1 - z)) := by
      have := Real.sum_le_exp_of_nonneg hu 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have hpi2 : (3.1415 : ℝ) ^ 2 ≤ π ^ 2 := by nlinarith
    have hpi4 : π ^ 4 ≤ (3.1416 : ℝ) ^ 4 := by
      have : π ^ 2 ≤ (3.1416 : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hquad : 0 ≤ (π ^ 2 / 6 - 3 / 2) - z / 2 + (3 / 2 - π ^ 4 / 120) * z ^ 2 - z ^ 3 / 2 := by
      have hc1 : (0.1448 : ℝ) ≤ π ^ 2 / 6 - 3 / 2 := by nlinarith
      have hc2 : (0.6881 : ℝ) ≤ 3 / 2 - π ^ 4 / 120 := by nlinarith
      have hc3 : (0.4381 : ℝ) * z ^ 2 ≤ (3 / 2 - π ^ 4 / 120) * z ^ 2 - z ^ 3 / 2 := by
        nlinarith [sq_nonneg z]
      nlinarith [sq_nonneg (z - 57 / 100)]
    have hpoly : 1 - π ^ 2 * z ^ 2 / 6 + π ^ 4 * z ^ 4 / 120 ≤
        (1 - z) * (1 + z * (1 - z) + (z * (1 - z)) ^ 2 / 2) := by
      have hid : (1 - z) * (1 + z * (1 - z) + (z * (1 - z)) ^ 2 / 2) -
          (1 - π ^ 2 * z ^ 2 / 6 + π ^ 4 * z ^ 4 / 120) =
          z ^ 2 * ((π ^ 2 / 6 - 3 / 2) - z / 2 + (3 / 2 - π ^ 4 / 120) * z ^ 2 - z ^ 3 / 2) := by
        ring
      have hnn : 0 ≤ z ^ 2 * ((π ^ 2 / 6 - 3 / 2) - z / 2 + (3 / 2 - π ^ 4 / 120) * z ^ 2 - z ^ 3 / 2) :=
        mul_nonneg (sq_nonneg z) hquad
      linarith
    have hmul : π * z - (π * z) ^ 3 / 6 + (π * z) ^ 5 / 120 ≤
        π * z * (1 - z) * (1 + z * (1 - z) + (z * (1 - z)) ^ 2 / 2) := by
      have h1 : π * z - (π * z) ^ 3 / 6 + (π * z) ^ 5 / 120 =
          π * z * (1 - π ^ 2 * z ^ 2 / 6 + π ^ 4 * z ^ 4 / 120) := by ring
      rw [h1]
      nlinarith [mul_le_mul_of_nonneg_left hpoly (show 0 ≤ π * z by positivity)]
    have hmul2 : π * z * (1 - z) * (1 + z * (1 - z) + (z * (1 - z)) ^ 2 / 2) ≤
        π * z * (1 - z) * exp (z * (1 - z)) :=
      mul_le_mul_of_nonneg_left hexp (by nlinarith [pi_pos])
    linarith
  by_cases hle : x ≤ 1 / 2
  · exact hhalf x hx0 hle
  · have hsym := hhalf (1 - x) (by linarith) (by linarith)
    have hsin_eq : sin (π * (1 - x)) = sin (π * x) := by
      rw [show π * (1 - x) = π - π * x by ring, Real.sin_pi_sub]
    rw [hsin_eq] at hsym
    have heq : π * (1 - x) * (1 - (1 - x)) * exp ((1 - x) * (1 - (1 - x))) =
        π * x * (1 - x) * exp (x * (1 - x)) := by ring_nf
    rwa [heq] at hsym

private lemma log_Gamma_step_le {a t : ℝ} (ha : 0 < a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    log (Gamma (a + t)) ≤ log (Gamma a) + t * log a := by
  have hconv := Real.convexOn_log_Gamma.2 (show a ∈ Set.Ioi (0 : ℝ) from ha)
    (show a + 1 ∈ Set.Ioi (0 : ℝ) by simp; linarith) (show 0 ≤ 1 - t by linarith) ht0 (by ring)
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  have hcomb : (1 - t) * a + t * (a + 1) = a + t := by ring
  rw [hcomb, Gamma_add_one ha.ne', log_mul ha.ne' (Gamma_pos_of_pos ha).ne'] at hconv
  linarith

private noncomputable def g (n : ℕ) (x : ℝ) : ℝ :=
  Gamma (1 + (n : ℝ) * x) * Gamma (1 + (n : ℝ) * (1 - x)) / (n.factorial : ℝ)

private lemma g_pos (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < g n x := by
  unfold g
  have h1 : 0 < 1 + (n : ℝ) * x := by positivity
  have h2 : 0 < 1 + (n : ℝ) * (1 - x) := by
    have : 0 ≤ (n : ℝ) * (1 - x) := mul_nonneg (Nat.cast_nonneg n) (by linarith)
    linarith
  have h3 : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact div_pos (mul_pos (Gamma_pos_of_pos h1) (Gamma_pos_of_pos h2)) h3

private lemma g_one_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    g 1 x = (1 - x) * (π * x / sin (π * x)) := by
  unfold g
  simp only [Nat.cast_one, one_mul, Nat.factorial_one, div_one]
  rw [show (1 : ℝ) + x = x + 1 by ring, Gamma_add_one hx0.ne',
      show (1 : ℝ) + (1 - x) = (1 - x) + 1 by ring, Gamma_add_one (by linarith : 1 - x ≠ 0)]
  have href := Real.Gamma_mul_Gamma_one_sub x
  calc x * Gamma x * ((1 - x) * Gamma (1 - x))
      = x * (1 - x) * (Gamma x * Gamma (1 - x)) := by ring
    _ = x * (1 - x) * (π / sin (π * x)) := by rw [href]
    _ = (1 - x) * (π * x / sin (π * x)) := by ring

private lemma g_succ_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    g (k + 1) x ≤ g k x * exp (-(x * (1 - x))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hkp1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have ha1 : 0 < 1 + (k : ℝ) * x := by positivity
  have ha2 : 0 < 1 + (k : ℝ) * (1 - x) := by nlinarith
  have hstep1 := log_Gamma_step_le ha1 hx0.le hx1.le
  have hstep2 := log_Gamma_step_le ha2 (by linarith : 0 ≤ 1 - x) (by linarith : 1 - x ≤ 1)
  have heq1 : 1 + (k : ℝ) * x + x = 1 + ((k + 1 : ℕ) : ℝ) * x := by push_cast; ring
  have heq2 : 1 + (k : ℝ) * (1 - x) + (1 - x) = 1 + ((k + 1 : ℕ) : ℝ) * (1 - x) := by push_cast; ring
  rw [heq1] at hstep1
  rw [heq2] at hstep2
  have hg_pos_k := g_pos k hx0 hx1
  have hg_pos_kp1 := g_pos (k + 1) hx0 hx1
  have hlog_ratio : log (g (k + 1) x) - log (g k x) ≤ -(x * (1 - x)) := by
    have hlog_k : log (g k x) =
        log (Gamma (1 + (k : ℝ) * x)) + log (Gamma (1 + (k : ℝ) * (1 - x))) - log (k.factorial : ℝ) := by
      unfold g
      rw [log_div (mul_pos (Gamma_pos_of_pos ha1) (Gamma_pos_of_pos ha2)).ne'
            (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne',
          log_mul (Gamma_pos_of_pos ha1).ne' (Gamma_pos_of_pos ha2).ne']
    have ha1' : 0 < 1 + ((k + 1 : ℕ) : ℝ) * x := by positivity
    have ha2' : 0 < 1 + ((k + 1 : ℕ) : ℝ) * (1 - x) := by
      have : 0 ≤ ((k + 1 : ℕ) : ℝ) * (1 - x) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith
    have hlog_kp1 : log (g (k + 1) x) =
        log (Gamma (1 + ((k + 1 : ℕ) : ℝ) * x)) + log (Gamma (1 + ((k + 1 : ℕ) : ℝ) * (1 - x))) -
          log (((k + 1).factorial : ℕ) : ℝ) := by
      unfold g
      rw [log_div (mul_pos (Gamma_pos_of_pos ha1') (Gamma_pos_of_pos ha2')).ne'
            (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))).ne',
          log_mul (Gamma_pos_of_pos ha1').ne' (Gamma_pos_of_pos ha2').ne']
    have hfac : log (((k + 1).factorial : ℕ) : ℝ) = log ((k : ℝ) + 1) + log (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          log_mul hkp1_pos.ne' (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
    have hlog1 : log ((1 + (k : ℝ) * x) / ((k : ℝ) + 1)) ≤ (1 + (k : ℝ) * x) / ((k : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos ha1 hkp1_pos)
    have hlog2 : log ((1 + (k : ℝ) * (1 - x)) / ((k : ℝ) + 1)) ≤ (1 + (k : ℝ) * (1 - x)) / ((k : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos ha2 hkp1_pos)
    rw [log_div ha1.ne' hkp1_pos.ne'] at hlog1
    rw [log_div ha2.ne' hkp1_pos.ne'] at hlog2
    have hcomb1 : x * (log (1 + (k : ℝ) * x) - log ((k : ℝ) + 1)) ≤
        x * ((1 + (k : ℝ) * x) / ((k : ℝ) + 1) - 1) :=
      mul_le_mul_of_nonneg_left hlog1 hx0.le
    have hcomb2 : (1 - x) * (log (1 + (k : ℝ) * (1 - x)) - log ((k : ℝ) + 1)) ≤
        (1 - x) * ((1 + (k : ℝ) * (1 - x)) / ((k : ℝ) + 1) - 1) :=
      mul_le_mul_of_nonneg_left hlog2 (by linarith)
    have hsum_rhs : x * ((1 + (k : ℝ) * x) / ((k : ℝ) + 1) - 1) +
        (1 - x) * ((1 + (k : ℝ) * (1 - x)) / ((k : ℝ) + 1) - 1) =
        -(2 * (k : ℝ) / ((k : ℝ) + 1)) * (x * (1 - x)) := by
      field_simp [hkp1_pos.ne']; ring
    have h2k : (1 : ℝ) ≤ 2 * (k : ℝ) / ((k : ℝ) + 1) := by
      rw [one_le_div hkp1_pos]
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hxprod : 0 ≤ x * (1 - x) := by nlinarith
    have hfinal : -(2 * (k : ℝ) / ((k : ℝ) + 1)) * (x * (1 - x)) ≤ -(x * (1 - x)) := by nlinarith
    rw [hlog_kp1, hlog_k, hfac]
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_ratio
  rw [Real.exp_sub, Real.exp_log hg_pos_kp1, Real.exp_log hg_pos_k, div_le_iff₀ hg_pos_k] at hexp
  linarith

private lemma main_proof :
    ∀ (n : ℕ) (x : ℝ), 1 < n → 0 < x → x < 1 →
      ((n : ℝ) + 1) * (Real.Gamma (1 + n * x) * Real.Gamma (1 + n * (1 - x)) / Real.Gamma (2 + n))
        ≤ (1 - x) ^ n * (Real.pi * x / Real.sin (Real.pi * x)) ^ n := by
  intro n x hn hx0 hx1
  have hLHS : ((n : ℝ) + 1) * (Gamma (1 + (n : ℝ) * x) * Gamma (1 + (n : ℝ) * (1 - x)) / Gamma (2 + (n : ℝ))) =
      g n x := by
    unfold g
    have hG : Gamma (2 + (n : ℝ)) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [show (2 : ℝ) + (n : ℝ) = ((n : ℝ) + 1) + 1 by ring,
          Gamma_add_one (by positivity : (n : ℝ) + 1 ≠ 0),
          Gamma_nat_eq_factorial]
    rw [hG]
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne']
  have hRHS : (1 - x) ^ n * (π * x / sin (π * x)) ^ n = (g 1 x) ^ n := by
    rw [g_one_eq hx0 hx1, mul_pow]
  rw [hLHS, hRHS]
  have hexp_le_g1 : exp (-(x * (1 - x))) ≤ g 1 x := by
    rw [g_one_eq hx0 hx1]
    have hsin_pos : 0 < sin (π * x) := sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
    rw [show (1 - x) * (π * x / sin (π * x)) = (π * x * (1 - x)) / sin (π * x) by ring]
    rw [le_div_iff₀ hsin_pos, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [sin_pi_mul_le_exp hx0 hx1]
  have hind : ∀ k : ℕ, 1 ≤ k → g k x ≤ (g 1 x) ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        calc g (k + 1) x ≤ g k x * exp (-(x * (1 - x))) := g_succ_le hk1 hx0 hx1
          _ ≤ (g 1 x) ^ k * g 1 x :=
              mul_le_mul (ih hk1) hexp_le_g1 (Real.exp_pos _).le (pow_nonneg (g_pos 1 hx0 hx1).le k)
          _ = (g 1 x) ^ (k + 1) := by rw [pow_succ]
  exact hind n (by omega)

end OMA.P_mo_512381

theorem OMA.solution : type_of% @OMA.S_mo_512381.main :=
  OMA.P_mo_512381.main_proof
