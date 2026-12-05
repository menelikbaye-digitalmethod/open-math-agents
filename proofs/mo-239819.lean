import OMAStatements.S_mo_239819
import Mathlib

namespace P239

open OMA.S_mo_239819

/-- Term bound: the terms of the derivative series are dominated by an exponential series. -/
theorem term_bound (k : ℕ) (R : ℝ) (hR : 0 ≤ R) (z : ℝ) (hz : |z| ≤ R) :
    |(k : ℝ) * (z ^ 2 / 4) ^ (k - 1) * (z / 2) / (k.factorial : ℝ) ^ 2|
      ≤ (R + 1) * (R ^ 2 / 4 + 1) ^ k / (k.factorial : ℝ) := by
  have hf : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hkf : (k : ℝ) ≤ k.factorial := by exact_mod_cast Nat.self_le_factorial k
  have hz2 : z ^ 2 / 4 ≤ R ^ 2 / 4 := by
    have : z ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg z) hz 2
    linarith
  have hz2' : 0 ≤ z ^ 2 / 4 := by positivity
  have hpow : (z ^ 2 / 4) ^ (k - 1) ≤ (R ^ 2 / 4 + 1) ^ k := by
    calc (z ^ 2 / 4) ^ (k - 1) ≤ (R ^ 2 / 4 + 1) ^ (k - 1) :=
          pow_le_pow_left₀ hz2' (by linarith) _
      _ ≤ (R ^ 2 / 4 + 1) ^ k := pow_le_pow_right₀ (by nlinarith) (Nat.sub_le k 1)
  have hz' : |z / 2| ≤ R + 1 := by rw [abs_div]; norm_num; linarith [abs_nonneg z]
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ)),
    abs_of_nonneg (pow_nonneg hz2' _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k.factorial : ℝ) ^ 2)]
  have hfpos : (0 : ℝ) < k.factorial := by linarith
  rw [div_le_div_iff₀ (by positivity) hfpos]
  have h1 : (k : ℝ) * (z ^ 2 / 4) ^ (k - 1) * |z / 2| ≤ k.factorial * ((R ^ 2 / 4 + 1) ^ k * (R + 1)) := by
    have := mul_le_mul hpow hz' (abs_nonneg _) (by positivity)
    calc (k : ℝ) * (z ^ 2 / 4) ^ (k - 1) * |z / 2| = (k : ℝ) * ((z ^ 2 / 4) ^ (k - 1) * |z / 2|) := by ring
      _ ≤ k.factorial * ((R ^ 2 / 4 + 1) ^ k * (R + 1)) := by
        apply mul_le_mul hkf this (by positivity) (by positivity)
  calc (k : ℝ) * (z ^ 2 / 4) ^ (k - 1) * |z / 2| * (k.factorial : ℝ)
      ≤ k.factorial * ((R ^ 2 / 4 + 1) ^ k * (R + 1)) * k.factorial := by gcongr
    _ = (R + 1) * (R ^ 2 / 4 + 1) ^ k * (k.factorial : ℝ) ^ 2 := by ring

theorem hasDerivAt_I0 (u : ℝ) : HasDerivAt besselI0 (besselI1 u) u := by
  set R := |u| + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  set g : ℕ → ℝ → ℝ := fun k z => (z ^ 2 / 4) ^ k / (k.factorial : ℝ) ^ 2 with hg
  set g' : ℕ → ℝ → ℝ := fun k z => (k : ℝ) * (z ^ 2 / 4) ^ (k - 1) * (z / 2) / (k.factorial : ℝ) ^ 2
    with hg'
  set b : ℕ → ℝ := fun k => (R + 1) * ((R ^ 2 / 4 + 1) ^ k / (k.factorial : ℝ)) with hb
  have hbs : Summable b := (Real.summable_pow_div_factorial _).mul_left _
  have hder : ∀ k z, z ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g k) (g' k z) z := by
    intro k z _
    have h1 : HasDerivAt (fun z : ℝ => z ^ 2 / 4) (2 * z / 4) z := by
      have := (hasDerivAt_pow 2 z).div_const 4
      simpa using this
    have h2 := (h1.pow k).div_const ((k.factorial : ℝ) ^ 2)
    have e : (k : ℝ) * (z ^ 2 / 4) ^ (k - 1) * (2 * z / 4) / (k.factorial : ℝ) ^ 2 = g' k z := by
      simp only [g']; ring
    rw [e] at h2
    exact h2
  have hbound : ∀ k z, z ∈ Metric.ball (0 : ℝ) R → ‖g' k z‖ ≤ b k := by
    intro k z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Real.norm_eq_abs]
    have := term_bound k R hR0 z hz.le
    show |(k : ℝ) * (z ^ 2 / 4) ^ (k - 1) * (z / 2) / (k.factorial : ℝ) ^ 2|
      ≤ (R + 1) * ((R ^ 2 / 4 + 1) ^ k / (k.factorial : ℝ))
    exact this.trans (le_of_eq (by ring))
  have hg0 : Summable fun k => g k 0 := by
    have e : (fun k => g k 0) = fun k => if k = 0 then (1 : ℝ) else 0 := by
      funext k
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp [g]
      · simp [g, h.ne', zero_pow h.ne']
    rw [e]
    exact summable_of_ne_finset_zero (s := {0}) (fun k hk => by simp at hk; simp [hk])
  have hu : u ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith
  have hD := hasDerivAt_tsum_of_isPreconnected hbs Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hder hbound (Metric.mem_ball_self (by rw [hR]; positivity)) hg0 hu
  have hfun : (fun z => ∑' k, g k z) = besselI0 := by
    funext z; rfl
  rw [hfun] at hD
  have hs : Summable fun k => g' k u :=
    Summable.of_norm_bounded hbs (fun k => hbound k u hu)
  suffices key : ∑' k, g' k u = besselI1 u by rw [key] at hD; exact hD
  rw [hs.tsum_eq_zero_add]
  simp only [g', Nat.cast_zero, zero_mul, zero_div, zero_add]
  rw [besselI1, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  field_simp

theorem hasDerivAt_S (u : ℝ) : HasDerivAt (fun z : ℝ => ∑' k : ℕ, (z ^ 2 / 4) ^ k / ((k.factorial : ℝ) * (k + 1).factorial))
    (∑' k : ℕ, (k : ℝ) * (u ^ 2 / 4) ^ (k - 1) * (u / 2) / ((k.factorial : ℝ) * (k + 1).factorial)) u := by
  set R := |u| + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  set g : ℕ → ℝ → ℝ := fun k z => (z ^ 2 / 4) ^ k / ((k.factorial : ℝ) * (k + 1).factorial) with hg
  set g' : ℕ → ℝ → ℝ := fun k z => (k : ℝ) * (z ^ 2 / 4) ^ (k - 1) * (z / 2) / ((k.factorial : ℝ) * (k + 1).factorial)
    with hg'
  set b : ℕ → ℝ := fun k => (R + 1) * ((R ^ 2 / 4 + 1) ^ k / (k.factorial : ℝ)) with hb
  have hbs : Summable b := (Real.summable_pow_div_factorial _).mul_left _
  have hder : ∀ k z, z ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g k) (g' k z) z := by
    intro k z _
    have h1 : HasDerivAt (fun z : ℝ => z ^ 2 / 4) (2 * z / 4) z := by
      have := (hasDerivAt_pow 2 z).div_const 4
      simpa using this
    have h2 := (h1.pow k).div_const (((k.factorial : ℝ) * (k + 1).factorial))
    have e : (k : ℝ) * (z ^ 2 / 4) ^ (k - 1) * (2 * z / 4) / ((k.factorial : ℝ) * (k + 1).factorial) = g' k z := by
      simp only [g']; ring
    rw [e] at h2
    exact h2
  have hbound : ∀ k z, z ∈ Metric.ball (0 : ℝ) R → ‖g' k z‖ ≤ b k := by
    intro k z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Real.norm_eq_abs]
    have := term_bound k R hR0 z hz.le
    show |(k : ℝ) * (z ^ 2 / 4) ^ (k - 1) * (z / 2) / ((k.factorial : ℝ) * (k + 1).factorial)|
      ≤ (R + 1) * ((R ^ 2 / 4 + 1) ^ k / (k.factorial : ℝ))
    refine le_trans ?_ (this.trans (le_of_eq (by ring)))
    rw [abs_div, abs_div]
    apply div_le_div_of_nonneg_left (abs_nonneg _)
    · have : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      rw [abs_of_pos (by positivity)]; positivity
    · have h1 : (k.factorial : ℝ) ≤ (k + 1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ k)
      have h0 : (0 : ℝ) ≤ k.factorial := by positivity
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), sq]
      exact mul_le_mul_of_nonneg_left h1 h0
  have hg0 : Summable fun k => g k 0 := by
    have e : (fun k => g k 0) = fun k => if k = 0 then (1 : ℝ) else 0 := by
      funext k
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp [g]
      · simp [g, h.ne', zero_pow h.ne']
    rw [e]
    exact summable_of_ne_finset_zero (s := {0}) (fun k hk => by simp at hk; simp [hk])
  have hu : u ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith
  have hD := hasDerivAt_tsum_of_isPreconnected hbs Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hder hbound (Metric.mem_ball_self (by rw [hR]; positivity)) hg0 hu
  exact hD

theorem summable_Sd (u : ℝ) : Summable (fun k : ℕ => (k : ℝ) * (u ^ 2 / 4) ^ (k - 1) * (u / 2) / ((k.factorial : ℝ) * (k + 1).factorial)) := by
  set R := |u| + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  set g : ℕ → ℝ → ℝ := fun k z => (z ^ 2 / 4) ^ k / ((k.factorial : ℝ) * (k + 1).factorial) with hg
  set g' : ℕ → ℝ → ℝ := fun k z => (k : ℝ) * (z ^ 2 / 4) ^ (k - 1) * (z / 2) / ((k.factorial : ℝ) * (k + 1).factorial)
    with hg'
  set b : ℕ → ℝ := fun k => (R + 1) * ((R ^ 2 / 4 + 1) ^ k / (k.factorial : ℝ)) with hb
  have hbs : Summable b := (Real.summable_pow_div_factorial _).mul_left _
  have hbound : ∀ k z, z ∈ Metric.ball (0 : ℝ) R → ‖g' k z‖ ≤ b k := by
    intro k z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Real.norm_eq_abs]
    have := term_bound k R hR0 z hz.le
    show |(k : ℝ) * (z ^ 2 / 4) ^ (k - 1) * (z / 2) / ((k.factorial : ℝ) * (k + 1).factorial)|
      ≤ (R + 1) * ((R ^ 2 / 4 + 1) ^ k / (k.factorial : ℝ))
    refine le_trans ?_ (this.trans (le_of_eq (by ring)))
    rw [abs_div, abs_div]
    apply div_le_div_of_nonneg_left (abs_nonneg _)
    · have : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      rw [abs_of_pos (by positivity)]; positivity
    · have h1 : (k.factorial : ℝ) ≤ (k + 1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ k)
      have h0 : (0 : ℝ) ≤ k.factorial := by positivity
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), sq]
      exact mul_le_mul_of_nonneg_left h1 h0
  have hu : u ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith
  exact Summable.of_norm_bounded hbs (fun k => hbound k u hu)

theorem summable_S (u : ℝ) : Summable (fun k : ℕ => (u ^ 2 / 4) ^ k / ((k.factorial : ℝ) * (k + 1).factorial)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (Real.summable_pow_div_factorial (u ^ 2 / 4))
  have h0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h1 : (1 : ℝ) ≤ (k + 1).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply div_le_div_of_nonneg_left (by positivity) h0
  nlinarith

theorem hasDerivAt_I1 (u : ℝ) (hu : u ≠ 0) :
    HasDerivAt besselI1 (besselI0 u - besselI1 u / u) u := by
  have hS := hasDerivAt_S u
  have hP := ((hasDerivAt_id u).div_const 2).mul hS
  have hfun : ((fun x : ℝ => id x / 2) * fun z => ∑' k : ℕ, (z ^ 2 / 4) ^ k / ((k.factorial : ℝ) * (k + 1).factorial))
      = besselI1 := by funext z; rfl
  rw [hfun] at hP
  refine hP.congr_deriv ?_
  have key : (∑' k : ℕ, (u ^ 2 / 4) ^ k / ((k.factorial : ℝ) * (k + 1).factorial))
      + u / 2 * (∑' k : ℕ, (k : ℝ) * (u ^ 2 / 4) ^ (k - 1) * (u / 2) / ((k.factorial : ℝ) * (k + 1).factorial))
      = besselI0 u := by
    rw [← tsum_mul_left, ← (summable_S u).tsum_add ((summable_Sd u).mul_left _), besselI0]
    apply tsum_congr
    intro k
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.factorial_succ (m + 1), Nat.factorial_succ m, pow_succ]
      push_cast
      have h0 : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
      field_simp
      ring
  rw [← key, besselI1]
  simp only [id]
  field_simp
  ring


theorem summable_I0 (u : ℝ) : Summable (fun k : ℕ => (u ^ 2 / 4) ^ k / (k.factorial : ℝ) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (Real.summable_pow_div_factorial (u ^ 2 / 4))
  have h0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h1 : (1 : ℝ) ≤ k.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply div_le_div_of_nonneg_left (by positivity) h0
  nlinarith

theorem one_le_I0 (u : ℝ) : 1 ≤ besselI0 u := by
  have h := (summable_I0 u).le_tsum 0 (fun j _ => by positivity)
  simpa [besselI0] using h

theorem S_pos (u : ℝ) :
    0 < ∑' k : ℕ, (u ^ 2 / 4) ^ k / ((k.factorial : ℝ) * (k + 1).factorial) := by
  have h := (summable_S u).le_tsum 0 (fun j _ => by positivity)
  have : (1 : ℝ) ≤ ∑' k : ℕ, (u ^ 2 / 4) ^ k / ((k.factorial : ℝ) * (k + 1).factorial) := by
    simpa using h
  linarith

theorem I1_pos (u : ℝ) (hu : 0 < u) : 0 < besselI1 u := by
  have := S_pos u
  unfold besselI1
  positivity

theorem S_lt_I0 (u : ℝ) (hu : u ≠ 0) :
    ∑' k : ℕ, (u ^ 2 / 4) ^ k / ((k.factorial : ℝ) * (k + 1).factorial) < besselI0 u := by
  unfold besselI0
  refine (summable_S u).tsum_lt_tsum (i := 1) (fun k => ?_) ?_ (summable_I0 u)
  · have h0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have h1 : (k.factorial : ℝ) ≤ (k + 1).factorial := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ k)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [sq]; exact mul_le_mul_of_nonneg_left h1 h0.le
  · have hu2 : 0 < u ^ 2 / 4 := by positivity
    norm_num [Nat.factorial]
    linarith

theorem I1_lt (u : ℝ) (hu : 0 < u) : besselI1 u < u / 2 * besselI0 u := by
  unfold besselI1
  exact mul_lt_mul_of_pos_left (S_lt_I0 u hu.ne') (by positivity)


theorem cont_I0 : Continuous besselI0 :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_I0 u).continuousAt

theorem cont_I1 : Continuous besselI1 := by
  have hS : Continuous (fun z : ℝ => ∑' k : ℕ, (z ^ 2 / 4) ^ k / ((k.factorial : ℝ) * (k + 1).factorial)) :=
    continuous_iff_continuousAt.2 fun u => (hasDerivAt_S u).continuousAt
  have : besselI1 = fun z => z / 2 * ∑' k : ℕ, (z ^ 2 / 4) ^ k / ((k.factorial : ℝ) * (k + 1).factorial) := by
    funext z; rfl
  rw [this]
  exact (continuous_id.div_const 2).mul hS

theorem I1_zero : besselI1 0 = 0 := by simp [besselI1]

/-- The Turan type quantity `D = y (I0^2 - I1^2) - I0 I1` is positive for `y > 0`. -/
theorem D_pos (y : ℝ) (hy : 0 < y) :
    0 < y * (besselI0 y ^ 2 - besselI1 y ^ 2) - besselI0 y * besselI1 y := by
  set D : ℝ → ℝ := fun z => z * (besselI0 z ^ 2 - besselI1 z ^ 2) - besselI0 z * besselI1 z with hD
  have hderiv : ∀ z, z ≠ 0 → HasDerivAt D (besselI0 z * besselI1 z / z) z := by
    intro z hz
    have h0 := hasDerivAt_I0 z
    have h1 := hasDerivAt_I1 z hz
    have := ((hasDerivAt_id z).mul ((h0.pow 2).sub (h1.pow 2))).sub (h0.mul h1)
    refine this.congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Pi.sub_apply, Pi.pow_apply]
    field_simp
    ring
  have hcont : ContinuousOn D (Set.Ici 0) := by
    apply Continuous.continuousOn
    exact (continuous_id.mul ((cont_I0.pow 2).sub (cont_I1.pow 2))).sub (cont_I0.mul cont_I1)
  have hmono : StrictMonoOn D (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hcont
    intro z hz
    rw [interior_Ici] at hz
    have hz' : (0 : ℝ) < z := hz
    rw [(hderiv z hz'.ne').deriv]
    have := one_le_I0 z
    have := I1_pos z hz'
    positivity
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy.le) hy
  have h0 : D 0 = 0 := by simp [D, I1_zero]
  rw [h0] at h
  exact h

/-- The second Turan type quantity is positive for positive arguments. -/
theorem E_pos (y : ℝ) (hy : 0 < y) :
    0 < 2 * (besselI0 y * besselI1 y) - y * (besselI0 y ^ 2 - besselI1 y ^ 2) := by
  set D : ℝ → ℝ := fun z => 2 * (besselI0 z * besselI1 z) - z * (besselI0 z ^ 2 - besselI1 z ^ 2) with hD
  have hderiv : ∀ z, z ≠ 0 → HasDerivAt D (besselI0 z ^ 2 + besselI1 z ^ 2 - 2 * (besselI0 z * besselI1 z) / z) z := by
    intro z hz
    have h0 := hasDerivAt_I0 z
    have h1 := hasDerivAt_I1 z hz
    have := ((h0.mul h1).const_mul 2).sub ((hasDerivAt_id z).mul ((h0.pow 2).sub (h1.pow 2)))
    refine this.congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Pi.sub_apply, Pi.pow_apply]
    field_simp
    ring
  have hcont : ContinuousOn D (Set.Ici 0) := by
    apply Continuous.continuousOn
    exact ((cont_I0.mul cont_I1).const_smul (2:ℝ)).sub (continuous_id.mul ((cont_I0.pow 2).sub (cont_I1.pow 2)))
  have hmono : StrictMonoOn D (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hcont
    intro z hz
    rw [interior_Ici] at hz
    have hz' : (0 : ℝ) < z := hz
    rw [(hderiv z hz'.ne').deriv]
    have h1 := one_le_I0 z
    have h2 := I1_pos z hz'
    have h3 := I1_lt z hz'
    have h4 : 2 * (besselI0 z * besselI1 z) / z < besselI0 z ^ 2 := by
      rw [div_lt_iff₀ hz']; nlinarith
    nlinarith
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy.le) hy
  have h0 : D 0 = 0 := by simp [D, I1_zero]
  rw [h0] at h
  exact h


theorem I0_zero : besselI0 0 = 1 := by
  unfold besselI0
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

theorem N_pos (a b y : ℝ) (ha : 1 ≤ a) (hb : 0 < b) (hy : 0 < y)
    (hD : 0 < y * (a ^ 2 - b ^ 2) - a * b) (hE : 0 < 2 * (a * b) - y * (a ^ 2 - b ^ 2)) :
    0 < 2 * a ^ 3 * b - 3 * a * b ^ 3 - y * (a ^ 2 - b ^ 2) * (a ^ 2 - 2 * b ^ 2) := by
  set W := y * (a ^ 2 - b ^ 2) with hW
  have hab : 0 < a * b := by positivity
  have hab2 : b ^ 2 < a ^ 2 := by
    by_contra h
    push Not at h
    have : W ≤ 0 := by rw [hW]; nlinarith
    linarith
  rcases le_total (2 * b ^ 2) (a ^ 2) with h | h
  · have h1 : W * (a ^ 2 - 2 * b ^ 2) ≤ 2 * (a * b) * (a ^ 2 - 2 * b ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith : W ≤ 2 * (a * b)) (by linarith)
    nlinarith
  · have h1 : a * b * (a ^ 2 - 2 * b ^ 2) ≥ W * (a ^ 2 - 2 * b ^ 2) :=
      mul_le_mul_of_nonpos_right (by linarith : a * b ≤ W) (by linarith)
    nlinarith

/-- `L = y I1 / I0 - log I0` is nonnegative, i.e. `log I0 y ≤ y r(y)`. -/
theorem L_nonneg (y : ℝ) (hy : 0 ≤ y) :
    Real.log (besselI0 y) ≤ y * besselI1 y / besselI0 y := by
  set L : ℝ → ℝ := fun z => z * besselI1 z / besselI0 z - Real.log (besselI0 z) with hL
  have hI0pos : ∀ z, 0 < besselI0 z := fun z => lt_of_lt_of_le one_pos (one_le_I0 z)
  have hderiv : ∀ z, z ≠ 0 → HasDerivAt L
      ((z * (besselI0 z ^ 2 - besselI1 z ^ 2) - besselI0 z * besselI1 z) / besselI0 z ^ 2) z := by
    intro z hz
    have h0 := hasDerivAt_I0 z
    have h1 := hasDerivAt_I1 z hz
    have hne := (hI0pos z).ne'
    have := (((hasDerivAt_id z).mul h1).div h0 hne).sub (h0.log hne)
    refine this.congr_deriv ?_
    simp only [id, Pi.mul_apply]
    field_simp
    ring
  have hcont : ContinuousOn L (Set.Ici 0) := by
    apply Continuous.continuousOn
    refine ((continuous_id.mul cont_I1).div cont_I0 (fun z => (hI0pos z).ne')).sub ?_
    exact cont_I0.log (fun z => (hI0pos z).ne')
  have hmono : MonotoneOn L (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
    · intro z hz
      rw [interior_Ici] at hz
      exact (hderiv z (ne_of_gt hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz' : (0 : ℝ) < z := hz
      rw [(hderiv z hz'.ne').deriv]
      have := D_pos z hz'
      positivity
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  have h0 : L 0 = 0 := by simp [L, I1_zero, I0_zero]
  rw [h0] at h
  simp only [L] at h
  linarith


theorem P_pos (y : ℝ) (hy : 0 < y) :
    0 < y * besselI0 y / besselI1 y + 2 * (y * besselI1 y / besselI0 y) - 2
      - 3 * Real.log (besselI0 y) := by
  set S : ℝ → ℝ := fun z => ∑' k : ℕ, (z ^ 2 / 4) ^ k / ((k.factorial : ℝ) * (k + 1).factorial)
    with hS
  have hSpos : ∀ z, 0 < S z := fun z => S_pos z
  have hSc : Continuous S := continuous_iff_continuousAt.2 fun u => (hasDerivAt_S u).continuousAt
  have hI0pos : ∀ z, 0 < besselI0 z := fun z => lt_of_lt_of_le one_pos (one_le_I0 z)
  have hI1S : ∀ z, besselI1 z = z / 2 * S z := fun z => rfl
  set P : ℝ → ℝ := fun z => 2 * besselI0 z / S z + 2 * (z * besselI1 z / besselI0 z) - 2
    - 3 * Real.log (besselI0 z) with hP
  set Q : ℝ → ℝ := fun z => z * besselI0 z / besselI1 z + 2 * (z * besselI1 z / besselI0 z) - 2
    - 3 * Real.log (besselI0 z) with hQ
  have hPQ : ∀ z, 0 < z → P z = Q z := by
    intro z hz
    simp only [P, Q]
    rw [hI1S z]
    have := hSpos z
    field_simp
  have hderivQ : ∀ z, 0 < z → HasDerivAt Q
      ((2 * besselI0 z ^ 3 * besselI1 z - 3 * besselI0 z * besselI1 z ^ 3
        - z * (besselI0 z ^ 2 - besselI1 z ^ 2) * (besselI0 z ^ 2 - 2 * besselI1 z ^ 2))
        / (besselI0 z ^ 2 * besselI1 z ^ 2)) z := by
    intro z hz
    have h0 := hasDerivAt_I0 z
    have h1 := hasDerivAt_I1 z hz.ne'
    have ha := (hI0pos z).ne'
    have hb := (I1_pos z hz).ne'
    have := (((((hasDerivAt_id z).mul h0).div h1 hb).add
      ((((hasDerivAt_id z).mul h1).div h0 ha).const_mul 2)).sub_const 2).sub
      ((h0.log ha).const_mul 3)
    refine this.congr_deriv ?_
    simp only [id, Pi.mul_apply]
    field_simp
    ring
  have hderivP : ∀ z, 0 < z → HasDerivAt P
      ((2 * besselI0 z ^ 3 * besselI1 z - 3 * besselI0 z * besselI1 z ^ 3
        - z * (besselI0 z ^ 2 - besselI1 z ^ 2) * (besselI0 z ^ 2 - 2 * besselI1 z ^ 2))
        / (besselI0 z ^ 2 * besselI1 z ^ 2)) z := by
    intro z hz
    apply (hderivQ z hz).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hz] with w hw
    exact hPQ w hw
  have hcont : ContinuousOn P (Set.Ici 0) := by
    apply Continuous.continuousOn
    refine ((((continuous_const.mul cont_I0).div hSc (fun z => (hSpos z).ne')).add
      (continuous_const.mul ((continuous_id.mul cont_I1).div cont_I0
        (fun z => (hI0pos z).ne')))).sub continuous_const).sub
      (continuous_const.mul (cont_I0.log (fun z => (hI0pos z).ne')))
  have hmono : StrictMonoOn P (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hcont
    intro z hz
    rw [interior_Ici] at hz
    have hz' : (0 : ℝ) < z := hz
    rw [(hderivP z hz').deriv]
    have hN := N_pos (besselI0 z) (besselI1 z) z (one_le_I0 z) (I1_pos z hz') hz'
      (D_pos z hz') (E_pos z hz')
    have := I1_pos z hz'
    have := hI0pos z
    positivity
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy.le) hy
  have hS0 : S 0 = 1 := by
    simp only [S]
    rw [tsum_eq_single 0]
    · simp
    · intro k hk; simp [hk]
  have h0 : P 0 = 0 := by simp [P, hS0, I0_zero, I1_zero]
  rw [h0, hPQ y hy] at h
  exact h


/-- For fixed `x > 0` the integrand factor `n I0(x/n)^(n-1) I1(x/n)` is strictly decreasing on `[3, ∞)`. -/
theorem integrand_anti (x : ℝ) (hx : 0 < x) :
    StrictAntiOn (fun n : ℝ => n * besselI0 (x / n) ^ (n - 1) * besselI1 (x / n)) (Set.Ici 3) := by
  have hI0pos : ∀ z, 0 < besselI0 z := fun z => lt_of_lt_of_le one_pos (one_le_I0 z)
  set h : ℝ → ℝ := fun n => Real.log n + (n - 1) * Real.log (besselI0 (x / n))
    + Real.log (besselI1 (x / n)) with hh
  have hexp : ∀ n, 0 < n → n * besselI0 (x / n) ^ (n - 1) * besselI1 (x / n) = Real.exp (h n) := by
    intro n hn
    have hy : 0 < x / n := div_pos hx hn
    simp only [h]
    rw [Real.exp_add, Real.exp_add, Real.exp_log hn, Real.exp_log (I1_pos _ hy),
      Real.rpow_def_of_pos (hI0pos _)]
    ring_nf
  have hderiv : ∀ n, 0 < n → HasDerivAt h
      ((2 + n * Real.log (besselI0 (x / n)) - (n - 1) * (x / n) * besselI1 (x / n) / besselI0 (x / n)
        - (x / n) * besselI0 (x / n) / besselI1 (x / n)) / n) n := by
    intro n hn
    have hy : 0 < x / n := div_pos hx hn
    have hq : HasDerivAt (fun m : ℝ => x / m) (-(x / n) / n) n := by
      have := (hasDerivAt_inv hn.ne').const_mul x
      refine (this.congr_deriv ?_)
      field_simp
    have h0 := (hasDerivAt_I0 (x / n)).comp n hq
    have h1 := (hasDerivAt_I1 (x / n) hy.ne').comp n hq
    have ha := (hI0pos (x / n)).ne'
    have hb := (I1_pos _ hy).ne'
    have := ((Real.hasDerivAt_log hn.ne').add (((hasDerivAt_id n).sub_const 1).mul (h0.log ha))).add
      (h1.log hb)
    refine (this.congr_deriv ?_)
    simp only [id, Function.comp_apply]
    field_simp
    ring
  have hcont : ContinuousOn h (Set.Ici 3) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by have := Set.mem_Ici.mp hn; linarith
    exact (hderiv n hn').continuousAt.continuousWithinAt
  have hanti : StrictAntiOn h (Set.Ici 3) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 3) hcont
    intro n hn
    rw [interior_Ici] at hn
    have hn3 : (3 : ℝ) < n := hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hy : 0 < x / n := div_pos hx hn0
    rw [(hderiv n hn0).deriv]
    apply div_neg_of_neg_of_pos _ hn0
    have hL := L_nonneg (x / n) hy.le
    have hPp := P_pos (x / n) hy
    set y := x / n
    set a := besselI0 y
    set b := besselI1 y
    have hrr : (n - 1) * y * b / a = (n - 3) * (y * b / a) + 2 * (y * b / a) := by ring
    have hn3' : 0 ≤ n - 3 := by linarith
    have hmul : n * Real.log a = (n - 3) * Real.log a + 3 * Real.log a := by ring
    have key : (n - 3) * Real.log a ≤ (n - 3) * (y * b / a) := mul_le_mul_of_nonneg_left hL hn3'
    have e2 : y * a / b = y * a / b := rfl
    nlinarith
  intro m hm n hn hmn
  have hm0 : (0 : ℝ) < m := by have := Set.mem_Ici.mp hm; linarith
  have hn0 : (0 : ℝ) < n := by have := Set.mem_Ici.mp hn; linarith
  simp only
  rw [hexp m hm0, hexp n hn0]
  exact Real.exp_lt_exp.mpr (hanti hm hn hmn)


theorem log_I0_le (y : ℝ) (hy : 0 ≤ y) :
    Real.log (besselI0 y) + Real.log (1 + y) / 2 - y ≤ 0 := by
  have hI0pos : ∀ z, 0 < besselI0 z := fun z => lt_of_lt_of_le one_pos (one_le_I0 z)
  set M : ℝ → ℝ := fun z => Real.log (besselI0 z) + Real.log (1 + z) / 2 - z with hM
  have hderiv : ∀ z, 0 < z → HasDerivAt M
      (besselI1 z / besselI0 z + 1 / (2 * (1 + z)) - 1) z := by
    intro z hz
    have h0 := hasDerivAt_I0 z
    have hne := (hI0pos z).ne'
    have h1 : HasDerivAt (fun w : ℝ => 1 + w) 1 z := (hasDerivAt_id z).const_add 1
    have := (((h0.log hne).add ((h1.log (by linarith)).div_const 2))).sub (hasDerivAt_id z)
    refine this.congr_deriv ?_
    field_simp
  have hcont : ContinuousOn M (Set.Ici 0) := by
    intro z hz
    have hz' : (0 : ℝ) ≤ z := hz
    apply ContinuousAt.continuousWithinAt
    have c0 : ContinuousAt (fun w => Real.log (besselI0 w)) z :=
      (hasDerivAt_I0 z).continuousAt.log (hI0pos z).ne'
    have c1 : ContinuousAt (fun w : ℝ => Real.log (1 + w)) z :=
      (continuousAt_const.add continuousAt_id).log (by simp; linarith)
    exact (c0.add (c1.div_const 2)).sub continuousAt_id
  have hanti : AntitoneOn M (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
    · intro z hz
      rw [interior_Ici] at hz
      exact (hderiv z hz).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz' : (0 : ℝ) < z := hz
      rw [(hderiv z hz').deriv]
      have hD := D_pos z hz'
      have ha := one_le_I0 z
      have hb := I1_pos z hz'
      -- r = b / a satisfies r < (1 + 2 z) / (2 + 2 z)
      have hr : besselI1 z / besselI0 z ≤ (1 + 2 * z) / (2 + 2 * z) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        by_contra hcon
        push Not at hcon
        set a := besselI0 z
        set b := besselI1 z
        set c := (1 + 2 * z) / (2 + 2 * z) with hc
        have h22 : (0 : ℝ) < 2 + 2 * z := by linarith
        have hac : a * c < b := by
          rw [hc, mul_div_assoc', div_lt_iff₀ h22]; linarith
        have hc0 : 0 < c := by positivity
        have hcz : z * (1 - c ^ 2) - c ≤ 0 := by
          have e : z * (1 - c ^ 2) - c = -(2 + 3 * z) / (2 + 2 * z) ^ 2 := by
            rw [hc]; field_simp; ring
          rw [e]
          apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
          linarith
        have hb2 : (a * c) ^ 2 < b ^ 2 := by
          have : 0 < a * c := by positivity
          nlinarith
        have hab : a * (a * c) < a * b := mul_lt_mul_of_pos_left hac (by linarith)
        have : z * (a ^ 2 - b ^ 2) - a * b < a ^ 2 * (z * (1 - c ^ 2) - c) := by nlinarith
        have : a ^ 2 * (z * (1 - c ^ 2) - c) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hcz
        linarith
      have : (1 + 2 * z) / (2 + 2 * z) + 1 / (2 * (1 + z)) - 1 = 0 := by
        field_simp; ring
      linarith
  have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  have h0 : M 0 = 0 := by simp [M, I0_zero]
  rw [h0] at h
  exact h

end P239

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_239819.main := by
  intro a ha b hb hab
  have ha3 : (3 : ℝ) ≤ a := ha
  have hb3 : (3 : ℝ) ≤ b := hb
  have hI0pos : ∀ z, 0 < OMA.S_mo_239819.besselI0 z :=
    fun z => lt_of_lt_of_le one_pos (P239.one_le_I0 z)
  set H : ℝ → ℝ → ℝ := fun n x => Real.exp (-x) *
    (n * OMA.S_mo_239819.besselI0 (x / n) ^ (n - 1) * OMA.S_mo_239819.besselI1 (x / n)) with hH
  have hpsi : ∀ n, OMA.S_mo_239819.psi n = ∫ x in Set.Ioi 0, H n x := by
    intro n
    simp only [OMA.S_mo_239819.psi, H]
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  have hHnn : ∀ n, 3 ≤ n → ∀ x, 0 < x → 0 ≤ H n x := by
    intro n hn x hx
    have hn0 : 0 < n := by linarith
    have := P239.I1_pos (x / n) (div_pos hx hn0)
    have := hI0pos (x / n)
    simp only [H]
    positivity
  have hHle : ∀ n, 3 ≤ n → ∀ x, 0 < x → H n x ≤ H 3 x := by
    intro n hn x hx
    rcases eq_or_lt_of_le hn with h | h
    · rw [h]
    · have := P239.integrand_anti x hx (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hn) h
      simp only [H]
      exact mul_le_mul_of_nonneg_left this.le (Real.exp_pos _).le
  have hcont : ∀ n, 3 ≤ n → ContinuousOn (H n) (Set.Ioi 0) := by
    intro n hn
    apply Continuous.continuousOn
    exact (Real.continuous_exp.comp continuous_neg).mul ((continuous_const.mul
      ((P239.cont_I0.comp (continuous_id.div_const n)).rpow_const
        (fun x => Or.inl (hI0pos _).ne'))).mul (P239.cont_I1.comp (continuous_id.div_const n)))
  have hint3 : IntegrableOn (H 3) (Set.Ioi 0) := by
    have hG : IntegrableOn (fun x : ℝ => (1 + x / 3) ^ (-(3 / 2 : ℝ))) (Set.Ioi 0) := by
      refine integrableOn_Ioi_deriv_of_nonneg' (g := fun x : ℝ => -6 * (1 + x / 3) ^ (-(1 / 2 : ℝ)))
        (l := 0) ?_ ?_ ?_
      · intro x hx
        have hx0 : (0 : ℝ) ≤ x := hx
        have h1 : HasDerivAt (fun x : ℝ => 1 + x / 3) (1 / 3) x := by
          simpa using ((hasDerivAt_id x).div_const 3).const_add 1
        have h2 := (h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (by linarith))).const_mul (-6)
        refine h2.congr_deriv ?_
        rw [show (-(1 / 2 : ℝ)) - 1 = -(3 / 2) by norm_num]
        ring
      · intro x hx
        have hx0 : (0 : ℝ) < x := hx
        positivity
      · have ht : Filter.Tendsto (fun x : ℝ => 1 + x / 3) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_left _ _ (Filter.tendsto_id.atTop_div_const (by norm_num))
        have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp ht).const_mul (-6)
        simpa using this
    refine Integrable.mono' (hG.const_mul 3) ((hcont 3 le_rfl).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hHnn 3 le_rfl x hx)]
    set y := x / 3 with hy
    have hy0 : 0 < y := by positivity
    have hA := hI0pos y
    have hB := P239.I1_pos y hy0
    have hD := P239.D_pos y hy0
    have hab2 : OMA.S_mo_239819.besselI1 y ^ 2 < OMA.S_mo_239819.besselI0 y ^ 2 := by
      by_contra h
      push Not at h
      have : y * (OMA.S_mo_239819.besselI0 y ^ 2 - OMA.S_mo_239819.besselI1 y ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hy0.le (by linarith)
      nlinarith [mul_pos hA hB]
    have hba : OMA.S_mo_239819.besselI1 y ≤ OMA.S_mo_239819.besselI0 y :=
      (lt_of_pow_lt_pow_left₀ 2 hA.le hab2).le
    have hlog := P239.log_I0_le y hy0.le
    have hexp : OMA.S_mo_239819.besselI0 y ≤ Real.exp (y - Real.log (1 + y) / 2) := by
      rw [← Real.exp_log hA]; exact Real.exp_le_exp.mpr (by linarith)
    simp only [H]
    rw [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two]
    have h3 : OMA.S_mo_239819.besselI0 y ^ 2 * OMA.S_mo_239819.besselI1 y
        ≤ Real.exp (y - Real.log (1 + y) / 2) ^ 3 := by
      calc OMA.S_mo_239819.besselI0 y ^ 2 * OMA.S_mo_239819.besselI1 y
          ≤ OMA.S_mo_239819.besselI0 y ^ 3 := by nlinarith
        _ ≤ Real.exp (y - Real.log (1 + y) / 2) ^ 3 := pow_le_pow_left₀ hA.le hexp 3
    have e : Real.exp (-x) * Real.exp (y - Real.log (1 + y) / 2) ^ 3 = (1 + y) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.rpow_def_of_pos (by linarith)]
      congr 1
      rw [hy]; push_cast; ring
    have : Real.exp (-x) * (3 * (OMA.S_mo_239819.besselI0 y ^ 2 * OMA.S_mo_239819.besselI1 y))
        ≤ 3 * (1 + y) ^ (-(3 / 2 : ℝ)) := by
      rw [← e]
      have := Real.exp_pos (-x)
      nlinarith
    calc Real.exp (-x) * (3 * OMA.S_mo_239819.besselI0 y ^ 2 * OMA.S_mo_239819.besselI1 y)
        = Real.exp (-x) * (3 * (OMA.S_mo_239819.besselI0 y ^ 2 * OMA.S_mo_239819.besselI1 y)) := by ring
      _ ≤ 3 * (1 + y) ^ (-(3 / 2 : ℝ)) := this
  have hint : ∀ n, 3 ≤ n → IntegrableOn (H n) (Set.Ioi 0) := by
    intro n hn
    refine Integrable.mono' hint3 ((hcont n hn).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hHnn n hn x hx)]
    exact hHle n hn x hx
  have hlt : ∀ x, 0 < x → H b x < H a x := by
    intro x hx
    have := P239.integrand_anti x hx (Set.mem_Ici.mpr ha3) (Set.mem_Ici.mpr hb3) hab
    simp only [H]
    exact mul_lt_mul_of_pos_left this (Real.exp_pos _)
  rw [hpsi a, hpsi b]
  have hpos : 0 < ∫ x in Set.Ioi 0, (H a x - H b x) := by
    rw [integral_pos_iff_support_of_nonneg_ae]
    · have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun x => H a x - H b x) := by
        intro x hx
        rw [Function.mem_support]
        have := hlt x hx
        linarith
      rw [Measure.restrict_apply' measurableSet_Ioi]
      have : Set.Ioi (0 : ℝ) ∩ Set.Ioi 0 ⊆ Function.support (fun x => H a x - H b x) ∩ Set.Ioi 0 :=
        fun x hx => ⟨hsub hx.1, hx.1⟩
      refine lt_of_lt_of_le ?_ (measure_mono this)
      rw [Set.inter_self, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have := hlt x hx
      simp only [Pi.zero_apply]
      linarith
    · exact (hint a ha3).sub (hint b hb3)
  rw [integral_sub (hint a ha3) (hint b hb3)] at hpos
  linarith
