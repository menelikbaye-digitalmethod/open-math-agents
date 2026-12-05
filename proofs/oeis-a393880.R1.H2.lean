import OMAReductions.R_oeis_a393880_R1

noncomputable section

namespace FOTransfer

open Complex MeasureTheory Filter Topology Set
open scoped Real

lemma integral_exp_int (m : ℤ) :
    ∫ y in (0 : ℝ)..2 * π, exp ((m : ℂ) * I * y) = if m = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hc : (m : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hm) I_ne_zero
    rw [integral_exp_mul_complex hc]
    have h1 : exp ((m : ℂ) * I * ((2 * π : ℝ) : ℂ)) = 1 := by
      have := exp_int_mul_two_pi_mul_I m
      rw [← this]; congr 1; push_cast; ring
    rw [h1]; simp

lemma coeff_formula (c : ℕ → ℝ) (g : ℂ → ℂ)
    (hsum : ∀ u : ℂ, ‖u‖ < 1 → HasSum (fun n : ℕ => (c n : ℂ) * u ^ n) (g u))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    ∫ y in (0 : ℝ)..2 * π, g (r * exp (y * I)) * exp (-((n : ℂ) * I * y)) =
      2 * π * c n * r ^ n := by
  set ρ : ℝ := (r + 1) / 2 with hρ
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  have hrρ : r < ρ := by linarith
  have hsρ := (hsum (ρ : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]; exact hρ1)).summable
  obtain ⟨B, hB⟩ := (hsρ.tendsto_atTop_zero.norm).bddAbove_range
  have hBk : ∀ k, |c k| * ρ ^ k ≤ B := by
    intro k
    have := hB ⟨k, rfl⟩
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0] using this
  have hgeo : Summable (fun k : ℕ => B * (r / ρ) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hρ0).2 hrρ)).mul_left B
  have hsumr : Summable (fun k : ℕ => |c k| * r ^ k) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeo
    have h1 : |c k| * r ^ k = (|c k| * ρ ^ k) * (r / ρ) ^ k := by
      have hρk : ρ ^ k ≠ 0 := pow_ne_zero _ hρ0.ne'
      rw [div_pow r ρ k, mul_assoc, ← mul_div_assoc, mul_comm (ρ ^ k) (r ^ k), mul_div_assoc,
        div_self hρk, mul_one]
    rw [h1]
    exact mul_le_mul_of_nonneg_right (hBk k) (by positivity)
  let F : ℕ → ℝ → ℂ := fun k y => (c k : ℂ) * (r * exp (y * I)) ^ k * exp (-((n : ℂ) * I * y))
  have hFeq : ∀ k y, F k y = (c k : ℂ) * r ^ k * exp (((k : ℤ) - n : ℤ) * I * y) := by
    intro k y
    have e1 : (exp (↑y * I)) ^ k = exp (k * (y * I)) := (exp_nat_mul _ k).symm
    simp only [F]
    rw [mul_pow, e1]
    rw [show (c k : ℂ) * (↑r ^ k * exp (↑k * (↑y * I))) * exp (-(↑n * I * ↑y)) =
      (c k : ℂ) * r ^ k * (exp (↑k * (↑y * I)) * exp (-(↑n * I * ↑y))) by ring, ← exp_add]
    congr 2
    push_cast
    ring
  have hint : ∀ k, ∫ y in (0 : ℝ)..2 * π, F k y = if k = n then (2 * π * c n * r ^ n : ℂ) else 0 := by
    intro k
    simp_rw [hFeq]
    rw [intervalIntegral.integral_const_mul, integral_exp_int]
    by_cases hk : k = n
    · subst hk; simp; ring
    · have : ((k : ℤ) - n : ℤ) ≠ 0 := by omega
      simp [this, hk]
  have hhas : HasSum (fun k => ∫ y in (0 : ℝ)..2 * π, F k y)
      (∫ y in (0 : ℝ)..2 * π, g (r * exp (y * I)) * exp (-((n : ℂ) * I * y))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => |c k| * r ^ k) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · refine Eventually.of_forall fun y _ => ?_
      rw [hFeq]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, abs_of_pos hr0]
      rw [Complex.norm_exp]
      simp
    · exact Eventually.of_forall fun y _ => hsumr
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun y _ => ?_
      have hu : ‖(r : ℂ) * exp (y * I)‖ < 1 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr0]
        exact hr1
      exact (hsum _ hu).mul_right _
  have := hhas.unique (by
    rw [funext hint]
    exact hasSum_ite_eq n _)
  rw [this]

def SS : Set ℂ := {u : ℂ | ‖u‖ < 1001 / 1000 ∧ 1 - u ∈ slitPlane}

lemma isOpen_SS : IsOpen SS :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_slitPlane.preimage (continuous_const.sub continuous_id))

lemma exp_mem_SS {R : ℝ} (hR1 : 1 < R) (hR2 : R < 1001 / 1000) {w : ℂ} (hre : w.re ≤ Real.log R)
    (h : w.re < 0 ∨ (0 < w.im ∧ w.im < 2 * π)) : exp w ∈ SS := by
  refine ⟨?_, ?_⟩
  · rw [Complex.norm_exp]
    calc Real.exp w.re ≤ Real.exp (Real.log R) := Real.exp_le_exp.2 hre
      _ = R := Real.exp_log (by linarith)
      _ < _ := hR2
  · rw [mem_slitPlane_iff]
    simp only [sub_re, one_re, sub_im, one_im, exp_re, exp_im]
    have hpos := Real.exp_pos w.re
    by_cases hlt : Real.exp w.re * Real.cos w.im < 1
    · left; linarith
    · right
      push Not at hlt
      rcases h with h | ⟨h1, h2⟩
      · exfalso
        have : Real.exp w.re < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 h
        have := Real.cos_le_one w.im
        nlinarith
      · have hcos : 0 < Real.cos w.im := by
          by_contra hc; push Not at hc; nlinarith
        intro hs
        have hs' : Real.sin w.im = 0 := by
          have : Real.exp w.re * Real.sin w.im = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h
          · exact absurd h hpos.ne'
          · exact h
        have h3 : Real.sin (w.im - π) = 0 := by rw [Real.sin_sub_pi, hs', neg_zero]
        have h4 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h3
        have : w.im = π := by linarith
        rw [this, Real.cos_pi] at hcos
        linarith

/-- The integrand in logarithmic coordinates. -/
def Fw (g : ℂ → ℂ) (n : ℕ) (w : ℂ) : ℂ := g (exp w) * exp (-(n : ℂ) * w)

/-- The rescaled integrand. -/
def Psi (g : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ := g (exp (z / n)) * exp (-z)

lemma Fw_periodic (g : ℂ → ℂ) (n : ℕ) (w : ℂ) : Fw g n (w + 2 * π * I) = Fw g n w := by
  simp only [Fw]
  have h1 : exp (w + 2 * π * I) = exp w := by rw [exp_add, exp_two_pi_mul_I, mul_one]
  have h2 : exp (-(n : ℂ) * (w + 2 * π * I)) = exp (-(n : ℂ) * w) := by
    rw [mul_add, exp_add]
    have := exp_int_mul_two_pi_mul_I (-(n : ℤ))
    push_cast at this
    rw [show -(n : ℂ) * (2 * π * I) = -(n : ℂ) * (2 * π * I) from rfl, this, mul_one]
  rw [h1, h2]

lemma Fw_div (g : ℂ → ℂ) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) : Fw g n (z / n) = Psi g n z := by
  simp only [Fw, Psi]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  congr 2
  field_simp

lemma contour_identity (c : ℕ → ℝ) (g : ℂ → ℂ)
    (hsum : ∀ u : ℂ, ‖u‖ < 1 → HasSum (fun n : ℕ => (c n : ℂ) * u ^ n) (g u))
    (hg : DifferentiableOn ℂ g SS) {R : ℝ} (hR1 : 1 < R) (hR2 : R < 1001 / 1000)
    {n : ℕ} (hn : 1 ≤ n) :
    (2 * π * c n : ℂ) = (1 / n : ℂ) * ((∫ y in (-1 : ℝ)..1, Psi g n (-1 + y * I)) -
        I * ((∫ x in (-1 : ℝ)..(n * Real.log R), Psi g n (x + I)) -
          ∫ x in (-1 : ℝ)..(n * Real.log R), Psi g n (x - I))) +
      ∫ y in (1 / n : ℝ)..(2 * π - 1 / n), Fw g n (Real.log R + y * I) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) / n ≤ 1 := by rw [div_le_one hnpos]; exact_mod_cast hn
  have hpi := Real.pi_gt_three
  have hlogR : 0 < Real.log R := Real.log_pos hR1
  have hgc : ContinuousOn g SS := hg.continuousOn
  -- continuity of the integrand along lines lying in the domain
  have hcontF : ∀ (p : ℝ → ℂ), Continuous p → (∀ y, exp (p y) ∈ SS) →
      Continuous (fun y => Fw g n (p y)) := by
    intro p hp hmem
    simp only [Fw]
    exact (hgc.comp_continuous (continuous_exp.comp hp) hmem).mul (by fun_prop)
  -- the inner circle
  set r : ℝ := Real.exp (-1 / n) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (div_neg_of_neg_of_pos (by norm_num) hnpos)
  have hinner : ∫ y in (0 : ℝ)..2 * π, Fw g n ((-1 / n : ℝ) + y * I) = 2 * π * c n := by
    have hcf := coeff_formula c g hsum hr0 hr1 n
    have hpt : ∀ y : ℝ, Fw g n ((-1 / n : ℝ) + y * I) =
        Real.exp 1 * (g (r * exp (y * I)) * exp (-((n : ℂ) * I * y))) := by
      intro y
      simp only [Fw]
      have e1 : exp (((-1 / n : ℝ) : ℂ) + y * I) = r * exp (y * I) := by
        rw [exp_add, hr, Complex.ofReal_exp]
      have e2 : exp (-(n : ℂ) * (((-1 / n : ℝ) : ℂ) + y * I)) =
          Real.exp 1 * exp (-((n : ℂ) * I * y)) := by
        rw [Complex.ofReal_exp, ← exp_add]
        congr 1
        have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
        push_cast
        field_simp
        ring
      rw [e1, e2]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, hcf, hr]
    push_cast
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
    have : cexp 1 * cexp (-1 / (n : ℂ)) ^ n = 1 := by
      rw [← exp_nat_mul, ← exp_add, show (1 : ℂ) + n * (-1 / n) = 0 by field_simp; ring, exp_zero]
    linear_combination (2 * π * (c n : ℂ)) * this
  -- splitting the inner circle
  have hinmem : ∀ y : ℝ, exp (((-1 / n : ℝ) : ℂ) + y * I) ∈ SS := by
    intro y
    apply exp_mem_SS hR1 hR2
    · have : (-1 / n : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hnpos
      simp; linarith
    · left; simp; exact div_neg_of_neg_of_pos (by norm_num) hnpos
  have hcin : Continuous (fun y : ℝ => Fw g n ((-1 / n : ℝ) + y * I)) :=
    hcontF _ (by fun_prop) hinmem
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcin.intervalIntegrable 0 (1 / n)) (hcin.intervalIntegrable (μ := volume) (1 / n) (2 * π))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hcin.intervalIntegrable (μ := volume) (1 / n) (2 * π - 1 / n)) (hcin.intervalIntegrable (μ := volume) (2 * π - 1 / n) (2 * π))
  have hper : ∫ y in (2 * π - 1 / n : ℝ)..2 * π, Fw g n ((-1 / n : ℝ) + y * I) =
      ∫ y in (-1 / n : ℝ)..0, Fw g n ((-1 / n : ℝ) + y * I) := by
    have := intervalIntegral.integral_comp_add_right (fun y : ℝ => Fw g n ((-1 / n : ℝ) + y * I))
      (2 * π) (a := -1 / n) (b := 0)
    rw [show (-1 / n : ℝ) + 2 * π = 2 * π - 1 / n by ring, zero_add] at this
    rw [← this]
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    rw [show (((-1 / n : ℝ) : ℂ) + ((y + 2 * π : ℝ) : ℂ) * I) =
      (((-1 / n : ℝ) : ℂ) + (y : ℂ) * I) + 2 * π * I by push_cast; ring, Fw_periodic]
  have hsplit3 := intervalIntegral.integral_add_adjacent_intervals
    (hcin.intervalIntegrable (μ := volume) (-1 / n) 0) (hcin.intervalIntegrable 0 (1 / n))
  -- the rectangle
  set z0 : ℂ := ((-1 / n : ℝ) : ℂ) + ((1 / n : ℝ) : ℂ) * I with hz0
  set z1 : ℂ := ((Real.log R : ℝ) : ℂ) + ((2 * π - 1 / n : ℝ) : ℂ) * I with hz1
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn (Fw g n) z0 z1 (by
    intro w hw
    rw [mem_reProdIm] at hw
    simp only [hz0, hz1, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero, add_im, mul_im, zero_add] at hw
    rw [Set.uIcc_of_le (le_of_lt (by rw [neg_div]; linarith [div_pos one_pos hnpos])),
      Set.uIcc_of_le (by nlinarith)] at hw
    have hmem : exp w ∈ SS := exp_mem_SS hR1 hR2 hw.1.2
      (Or.inr ⟨by linarith [hw.2.1, div_pos one_pos hnpos], by linarith [hw.2.2, div_pos one_pos hnpos]⟩)
    have hga : DifferentiableAt ℂ g (exp w) := hg.differentiableAt (isOpen_SS.mem_nhds hmem)
    exact ((hga.comp w differentiableAt_exp).mul (by fun_prop)).differentiableWithinAt)
  simp only [hz0, hz1, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_zero, add_zero, add_im, mul_im, zero_add] at hrect
  -- top edge by periodicity
  have htop : ∫ x in (-1 / n : ℝ)..Real.log R, Fw g n (x + ((2 * π - 1 / n : ℝ) : ℂ) * I) =
      ∫ x in (-1 / n : ℝ)..Real.log R, Fw g n (x - ((1 / n : ℝ) : ℂ) * I) := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    rw [show (x : ℂ) + ((2 * π - 1 / n : ℝ) : ℂ) * I =
      ((x : ℂ) - ((1 / n : ℝ) : ℂ) * I) + 2 * π * I by push_cast; ring, Fw_periodic]
  -- rescaling
  have hnc : (n : ℝ) ≠ 0 := hnpos.ne'
  have hscaleA : ∫ y in (-1 : ℝ)..1, Psi g n (-1 + y * I) =
      n * ∫ y in (-1 / n : ℝ)..(1 / n), Fw g n ((-1 / n : ℝ) + y * I) := by
    have := intervalIntegral.integral_comp_div (fun y : ℝ => Fw g n ((-1 / n : ℝ) + y * I)) hnc
      (a := -1) (b := 1)
    calc ∫ y in (-1 : ℝ)..1, Psi g n (-1 + y * I)
        = ∫ y in (-1 : ℝ)..1, Fw g n (((-1 / n : ℝ) : ℂ) + ((y / n : ℝ) : ℂ) * I) := by
          refine intervalIntegral.integral_congr (fun y _ => ?_)
          rw [← Fw_div g hn]
          congr 1
          push_cast
          field_simp
      _ = (n : ℝ) • ∫ y in (-1 / n : ℝ)..(1 / n), Fw g n ((-1 / n : ℝ) + y * I) := this
      _ = _ := by rw [Complex.real_smul]; push_cast; rfl
  have hscaleB : ∫ x in (-1 : ℝ)..(n * Real.log R), Psi g n (x + I) =
      n * ∫ x in (-1 / n : ℝ)..Real.log R, Fw g n (x + ((1 / n : ℝ) : ℂ) * I) := by
    have := intervalIntegral.integral_comp_div (fun x : ℝ => Fw g n (x + ((1 / n : ℝ) : ℂ) * I)) hnc
      (a := -1) (b := n * Real.log R)
    rw [mul_div_cancel_left₀ _ hnc] at this
    calc ∫ x in (-1 : ℝ)..(n * Real.log R), Psi g n (x + I)
        = ∫ x in (-1 : ℝ)..(n * Real.log R), Fw g n (((x / n : ℝ) : ℂ) + ((1 / n : ℝ) : ℂ) * I) := by
          refine intervalIntegral.integral_congr (fun x _ => ?_)
          rw [← Fw_div g hn]
          congr 1
          push_cast
          field_simp
      _ = (n : ℝ) • ∫ x in (-1 / n : ℝ)..Real.log R, Fw g n (x + ((1 / n : ℝ) : ℂ) * I) := this
      _ = _ := by rw [Complex.real_smul]; push_cast; rfl
  have hscaleT : ∫ x in (-1 : ℝ)..(n * Real.log R), Psi g n (x - I) =
      n * ∫ x in (-1 / n : ℝ)..Real.log R, Fw g n (x - ((1 / n : ℝ) : ℂ) * I) := by
    have := intervalIntegral.integral_comp_div (fun x : ℝ => Fw g n (x - ((1 / n : ℝ) : ℂ) * I)) hnc
      (a := -1) (b := n * Real.log R)
    rw [mul_div_cancel_left₀ _ hnc] at this
    calc ∫ x in (-1 : ℝ)..(n * Real.log R), Psi g n (x - I)
        = ∫ x in (-1 : ℝ)..(n * Real.log R), Fw g n (((x / n : ℝ) : ℂ) - ((1 / n : ℝ) : ℂ) * I) := by
          refine intervalIntegral.integral_congr (fun x _ => ?_)
          rw [← Fw_div g hn]
          congr 1
          push_cast
          field_simp
      _ = (n : ℝ) • ∫ x in (-1 / n : ℝ)..Real.log R, Fw g n (x - ((1 / n : ℝ) : ℂ) * I) := this
      _ = _ := by rw [Complex.real_smul]; push_cast; rfl
  rw [hscaleA, hscaleB, hscaleT, ← htop]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hnc
  simp only [smul_eq_mul] at hrect
  set A := ∫ y in (-1 / n : ℝ)..(1 / n), Fw g n ((-1 / n : ℝ) + y * I)
  set B := ∫ x in (-1 / n : ℝ)..Real.log R, Fw g n (x + ((1 / n : ℝ) : ℂ) * I)
  set T := ∫ x in (-1 / n : ℝ)..Real.log R, Fw g n (x + ((2 * π - 1 / n : ℝ) : ℂ) * I)
  set Rr := ∫ y in (1 / n : ℝ)..(2 * π - 1 / n), Fw g n (Real.log R + y * I)
  set L := ∫ y in (1 / n : ℝ)..(2 * π - 1 / n), Fw g n ((-1 / n : ℝ) + y * I)
  have e : (1 / (n : ℂ)) * ((n : ℂ) * A - I * ((n : ℂ) * B - (n : ℂ) * T)) = A - I * (B - T) := by
    field_simp
  rw [e]
  linear_combination (-1 : ℂ) * hinner - hsplit - hsplit2 + hper + hsplit3 + I * hrect + (L - Rr) * I_sq

lemma exp_mem_SS' {R : ℝ} (hR1 : 1 < R) (hR2 : R < 1001 / 1000) {w : ℂ} (hre : w.re ≤ Real.log R)
    (h0 : w.im ≠ 0) (h1 : |w.im| < π) : exp w ∈ SS := by
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hw : exp w = exp (w + 2 * π * I) := by rw [exp_add, exp_two_pi_mul_I, mul_one]
    rw [hw]
    rw [abs_of_neg hneg] at h1
    apply exp_mem_SS hR1 hR2
    · simpa using hre
    · right; simp; constructor <;> linarith
  · rw [abs_of_pos hpos] at h1
    exact exp_mem_SS hR1 hR2 hre (Or.inr ⟨hpos, by linarith [Real.pi_pos]⟩)

lemma ray_limit (G : ℕ → ℂ → ℂ) (f : ℂ → ℂ) (X : ℕ → ℝ) (hX : Tendsto X atTop atTop) (σ : ℝ)
    (hcont : ∀ᶠ n in atTop, ContinuousOn (fun x : ℝ => G n (x + σ * I)) (Icc (-1) (X n)))
    (hpt : ∀ x : ℝ, -1 ≤ x → Tendsto (fun n => G n (x + σ * I)) atTop (𝓝 (f (x + σ * I))))
    (hdom : ∃ C, ∀ᶠ n in atTop, ∀ x : ℝ, -1 ≤ x → x ≤ X n → ‖G n (x + σ * I)‖ ≤ C * Real.exp (-x / 2)) :
    Tendsto (fun n => ∫ x in (-1 : ℝ)..X n, G n (x + σ * I)) atTop
      (𝓝 (∫ x in Ioi (-1 : ℝ), f (x + σ * I))) := by
  obtain ⟨C, hC⟩ := hdom
  have hXe : ∀ᶠ n in atTop, -1 ≤ X n := hX.eventually_ge_atTop (-1)
  have heq : ∀ᶠ n in atTop, ∫ x in (-1 : ℝ)..X n, G n (x + σ * I) =
      ∫ x in Ioi (-1 : ℝ), (Iic (X n)).indicator (fun x : ℝ => G n (x + σ * I)) x := by
    filter_upwards [hXe] with n hn
    rw [intervalIntegral.integral_of_le hn, integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun x => max C 0 * Real.exp (-x / 2))
    ?_ ?_ ?_ ?_
  · filter_upwards [hcont] with n hn
    rw [aestronglyMeasurable_indicator_iff measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
    exact (hn.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hC] with n hn
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => ?_)
    by_cases hxX : x ∈ Iic (X n)
    · rw [Set.indicator_of_mem hxX]
      exact (hn x (le_of_lt hx) hxX).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · rw [Set.indicator_of_notMem hxX, norm_zero]
      exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  · have := (exp_neg_integrableOn_Ioi (-1) (b := 1 / 2) (by norm_num)).const_mul (max C 0)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only
    congr 2; ring
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => ?_)
    refine (hpt x (le_of_lt hx)).congr' ?_
    filter_upwards [hX.eventually_ge_atTop x] with n hn
    rw [Set.indicator_of_mem (show x ∈ Iic (X n) from hn)]

def phi (z : ℂ) : ℂ := exp (-z) / (-z)

def Gam (z : ℂ) : Prop := (z.re = -1 ∧ |z.im| ≤ 1) ∨ (-1 ≤ z.re ∧ |z.im| = 1)

def Jc : ℂ := (∫ y in (-1 : ℝ)..1, phi (-1 + y * I)) -
  I * ((∫ x in Ioi (-1 : ℝ), phi (x + I)) - ∫ x in Ioi (-1 : ℝ), phi (x - I))

lemma generic (c : ℕ → ℝ) (g : ℂ → ℂ)
    (hsum : ∀ u : ℂ, ‖u‖ < 1 → HasSum (fun n : ℕ => (c n : ℂ) * u ^ n) (g u))
    (hg : DifferentiableOn ℂ g SS) {R : ℝ} (hR1 : 1 < R) (hR2 : R < 1001 / 1000)
    (lam : ℕ → ℝ) (K : ℂ)
    (hpt : ∀ z, Gam z → Tendsto (fun n : ℕ => ((lam n / n : ℝ) : ℂ) * Psi g n z) atTop
      (𝓝 (K * phi z)))
    (hdom : ∃ C, ∀ᶠ n : ℕ in atTop, ∀ z, Gam z → z.re ≤ n * Real.log R →
      ‖((lam n / n : ℝ) : ℂ) * Psi g n z‖ ≤ C * Real.exp (-z.re / 2))
    (hM : ∃ M, ∀ y : ℝ, 0 < y → y < 2 * π → ‖g (R * exp (y * I))‖ ≤ M)
    (hlam : Tendsto (fun n => lam n * R⁻¹ ^ n) atTop (𝓝 0)) :
    Tendsto (fun n => (2 * π * lam n * c n : ℂ)) atTop (𝓝 (K * Jc)) := by
  obtain ⟨C, hC⟩ := hdom
  obtain ⟨M, hMb⟩ := hM
  have hlogR : 0 < Real.log R := Real.log_pos hR1
  have hgc : ContinuousOn g SS := hg.continuousOn
  set G : ℕ → ℂ → ℂ := fun n z => ((lam n / n : ℝ) : ℂ) * Psi g n z with hG
  have hX : Tendsto (fun n : ℕ => (n : ℝ) * Real.log R) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hlogR
  have hn1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  -- continuity along the rays
  have hcontray : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ᶠ n in atTop,
      ContinuousOn (fun x : ℝ => G n (x + σ * I)) (Icc (-1) (n * Real.log R)) := by
    intro σ hσ
    filter_upwards [hn1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1' : (1 : ℝ) / n ≤ 1 := by rw [div_le_one hnpos]; exact_mod_cast hn
    simp only [hG, Psi]
    refine continuousOn_const.mul ((hgc.comp (by fun_prop) ?_).mul (by fun_prop))
    intro x hx
    simp only [Function.comp]
    apply exp_mem_SS' hR1 hR2
    · have : ((x : ℂ) + σ * I) / n = ((x / n : ℝ) : ℂ) + ((σ / n : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [this]; simp
      rw [div_le_iff₀ hnpos]; linarith [hx.2]
    · have : ((x : ℂ) + σ * I) / n = ((x / n : ℝ) : ℂ) + ((σ / n : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [this]; simp
      rcases hσ with h | h <;> subst h <;> simp [hnpos.ne', show n ≠ 0 by omega]
    · have : ((x : ℂ) + σ * I) / n = ((x / n : ℝ) : ℂ) + ((σ / n : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [this]; simp
      rcases hσ with h | h <;> subst h <;>
        simp [abs_div, abs_of_pos hnpos] <;>
        linarith [Real.pi_gt_three, show (n : ℝ)⁻¹ ≤ 1 by rw [← one_div]; exact hn1']
  have hray : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → Tendsto
      (fun n : ℕ => ∫ x in (-1 : ℝ)..(n * Real.log R), G n (x + σ * I)) atTop
      (𝓝 (∫ x in Ioi (-1 : ℝ), K * phi (x + σ * I))) := by
    intro σ hσ
    have hGam : ∀ x : ℝ, -1 ≤ x → Gam (x + σ * I) := by
      intro x hx; right
      rcases hσ with h | h <;> subst h <;> simp [hx]
    refine ray_limit G (fun z => K * phi z) _ hX σ (hcontray σ hσ)
      (fun x hx => hpt _ (hGam x hx)) ⟨C, ?_⟩
    filter_upwards [hC] with n hn x hx hxX
    have := hn _ (hGam x hx) (by simpa using hxX)
    simpa [hG] using this
  -- the left side
  have hleft : Tendsto (fun n : ℕ => ∫ y in (-1 : ℝ)..1, G n (-1 + y * I)) atTop
      (𝓝 (∫ y in (-1 : ℝ)..1, K * phi (-1 + y * I))) := by
    have hGam : ∀ y : ℝ, y ∈ Set.uIoc (-1 : ℝ) 1 → Gam (-1 + y * I) := by
      intro y hy
      rw [Set.uIoc_of_le (by norm_num)] at hy
      left; simp; rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => C * Real.exp (1 / 2)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hn1] with n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      refine Continuous.aestronglyMeasurable ?_
      simp only [hG, Psi]
      refine continuous_const.mul ((hgc.comp_continuous (by fun_prop) (fun y => ?_)).mul (by fun_prop))
      apply exp_mem_SS hR1 hR2
      · have : ((-1 + (y : ℂ) * I) / n).re = -1 / n := by simp
        rw [this]; linarith [div_neg_of_neg_of_pos (show (-1 : ℝ) < 0 by norm_num) hnpos]
      · left
        have : ((-1 + (y : ℂ) * I) / n).re = -1 / n := by simp
        rw [this]; exact div_neg_of_neg_of_pos (by norm_num) hnpos
    · filter_upwards [hC] with n hn
      refine Eventually.of_forall (fun y hy => ?_)
      have := hn _ (hGam y hy) (by
        simp; have : (0 : ℝ) ≤ n * Real.log R := by positivity
        linarith)
      simpa [hG] using this
    · exact Eventually.of_forall (fun y hy => hpt _ (hGam y hy))
  -- the far side
  set M' := max M 0 with hM'
  have tR : Tendsto (fun n : ℕ => (lam n : ℂ) *
      ∫ y in (1 / n : ℝ)..(2 * π - 1 / n), Fw g n (Real.log R + y * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun n : ℕ => |lam n * R⁻¹ ^ n| * (M' * (2 * π))) atTop (𝓝 0) := by
      simpa using (hlam.abs.mul_const (M' * (2 * π)))
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hb
    filter_upwards [hn1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1' : (1 : ℝ) / n ≤ 1 := by rw [div_le_one hnpos]; exact_mod_cast hn
    have hpi := Real.pi_gt_three
    have hRinv : (0 : ℝ) < R⁻¹ := inv_pos.2 (by linarith)
    have hbd : ∀ y ∈ Set.uIoc (1 / n : ℝ) (2 * π - 1 / n),
        ‖Fw g n (Real.log R + y * I)‖ ≤ M' * R⁻¹ ^ n := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      simp only [Fw]
      have e1 : exp (((Real.log R : ℝ) : ℂ) + y * I) = R * exp (y * I) := by
        rw [exp_add, ← ofReal_exp, Real.exp_log (by linarith)]
      have e2 : ‖exp (-(n : ℂ) * (((Real.log R : ℝ) : ℂ) + y * I))‖ = R⁻¹ ^ n := by
        rw [Complex.norm_exp]
        have : (-(n : ℂ) * (((Real.log R : ℝ) : ℂ) + y * I)).re = n * Real.log R⁻¹ := by
          simp [Real.log_inv]
        rw [this, Real.exp_nat_mul, Real.exp_log hRinv]
      rw [norm_mul, e1, e2]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (hMb y (by linarith [hy.1, div_pos one_pos hnpos]) (by linarith [hy.2, div_pos one_pos hnpos])).trans
        (le_max_left _ _)
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have habs : |2 * π - 1 / n - 1 / n| ≤ 2 * π := by
      rw [abs_le]; constructor <;> linarith [div_pos one_pos hnpos]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hRinv]
    calc |lam n| * ‖∫ y in (1 / n : ℝ)..(2 * π - 1 / n), Fw g n (Real.log R + y * I)‖
        ≤ |lam n| * (M' * R⁻¹ ^ n * (2 * π)) := by
          refine mul_le_mul_of_nonneg_left (hI.trans ?_) (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left habs (by positivity)
      _ = _ := by ring
  have key : ∀ᶠ n : ℕ in atTop, (2 * π * lam n * c n : ℂ) =
      (∫ y in (-1 : ℝ)..1, G n (-1 + y * I)) -
        I * ((∫ x in (-1 : ℝ)..(n * Real.log R), G n (x + ((1 : ℝ) : ℂ) * I)) -
          ∫ x in (-1 : ℝ)..(n * Real.log R), G n (x + ((-1 : ℝ) : ℂ) * I)) +
      (lam n : ℂ) * ∫ y in (1 / n : ℝ)..(2 * π - 1 / n), Fw g n (Real.log R + y * I) := by
    filter_upwards [hn1] with n hn
    have hci := contour_identity c g hsum hg hR1 hR2 hn
    simp only [hG, intervalIntegral.integral_const_mul]
    have e1 : ∀ x : ℝ, (x : ℂ) + ((1 : ℝ) : ℂ) * I = x + I := by intro x; simp
    have e2 : ∀ x : ℝ, (x : ℂ) + ((-1 : ℝ) : ℂ) * I = x - I := by intro x; push_cast; ring
    simp only [e1, e2]
    rw [show (2 * π * lam n * c n : ℂ) = lam n * (2 * π * c n) by ring, hci]
    push_cast
    ring
  refine Tendsto.congr' (EventuallyEq.symm key) ?_
  have hlim := (hleft.sub (Tendsto.const_mul I ((hray 1 (Or.inl rfl)).sub (hray (-1) (Or.inr rfl))))).add tR
  convert hlim using 2
  simp only [Jc, intervalIntegral.integral_const_mul, integral_const_mul]
  have e1 : ∀ x : ℝ, (x : ℂ) + ((1 : ℝ) : ℂ) * I = x + I := by intro x; simp
  have e2 : ∀ x : ℝ, (x : ℂ) + ((-1 : ℝ) : ℂ) * I = x - I := by intro x; push_cast; ring
  simp only [e1, e2]
  ring

lemma exp_sub_one_bounds {h : ℂ} (hh : ‖h‖ ≤ 1 / 2) :
    ‖h‖ / 2 ≤ ‖exp h - 1‖ ∧ ‖exp h - 1‖ ≤ 2 * ‖h‖ := by
  have h1 := norm_exp_sub_one_sub_id_le (x := h) (by linarith)
  have h2 : ‖h‖ ^ 2 ≤ ‖h‖ / 2 := by nlinarith [norm_nonneg h]
  have t1 := norm_sub_norm_le (exp h - 1) (exp h - 1 - h)
  have t2 := norm_sub_le (exp h - 1) (exp h - 1 - h)
  have e : exp h - 1 - (exp h - 1 - h) = h := by ring
  rw [e] at t2
  have t3 := norm_le_insert' (exp h - 1) h
  have t4 : ‖exp h - 1‖ ≤ ‖exp h - 1 - h‖ + ‖h‖ := by
    have := norm_add_le (exp h - 1 - h) h
    rwa [sub_add_cancel] at this
  constructor <;> nlinarith [norm_nonneg h]

lemma n_exp_lim (z : ℂ) :
    Tendsto (fun n : ℕ => (n : ℂ) * (1 - exp (z / n))) atTop (𝓝 (-z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun n : ℕ => ‖z‖ ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hb
  obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hzn : ‖z / n‖ = ‖z‖ / n := by rw [norm_div, Complex.norm_natCast]
  have hsmall : ‖z / n‖ ≤ 1 := by
    rw [hzn, div_le_one hnpos]
    exact hN.trans (by exact_mod_cast le_of_max_le_left hn)
  have e : (n : ℂ) * (1 - exp (z / n)) - -z = -(n * (exp (z / n) - 1 - z / n)) := by
    field_simp; ring
  rw [e, norm_neg, norm_mul, Complex.norm_natCast]
  calc (n : ℝ) * ‖exp (z / n) - 1 - z / n‖ ≤ n * ‖z / n‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (norm_exp_sub_one_sub_id_le hsmall) hnpos.le
    _ = ‖z‖ ^ 2 / n := by rw [hzn]; field_simp

lemma Gam_props {z : ℂ} (hz : Gam z) :
    1 ≤ ‖z‖ ∧ -1 ≤ z.re ∧ |z.im| ≤ 1 ∧ -z ∈ slitPlane ∧ z ≠ 0 := by
  have hre := abs_re_le_norm z
  have him := abs_im_le_norm z
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨?_, by linarith, h2, ?_, ?_⟩
    · rw [h1] at hre; simpa using hre
    · rw [mem_slitPlane_iff]; left; simp [h1]
    · intro h; rw [h] at h1; simp at h1
  · refine ⟨by linarith, h1, h2.le, ?_, ?_⟩
    · rw [mem_slitPlane_iff]; right; simp
      intro h; rw [h] at h2; simp at h2
    · intro h; rw [h] at h2; simp at h2

lemma Gam_div_small {z : ℂ} (hz : Gam z) {R : ℝ} (hlogR : 0 < Real.log R) {n : ℕ} (hn : 1 ≤ n)
    (hre : z.re ≤ n * Real.log R) : ‖z / n‖ ≤ Real.log R + 2 / n := by
  obtain ⟨-, h1, h2, -, -⟩ := Gam_props hz
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hnpos]
  have := Complex.norm_le_abs_re_add_abs_im z
  have h3 : |z.re| ≤ n * Real.log R + 1 := by
    rw [abs_le]; constructor <;> nlinarith
  calc ‖z‖ ≤ |z.re| + |z.im| := this
    _ ≤ (Real.log R + 2 / n) * n := by
      rw [add_mul, div_mul_cancel₀ _ hnpos.ne']; linarith

lemma mem_SS_of_Gam {R : ℝ} (hR1 : 1 < R) (hR2 : R < 1001 / 1000) {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : Gam z) (hre : z.re ≤ n * Real.log R) : exp (z / n) ∈ SS := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1' : (1 : ℝ) / n ≤ 1 := by rw [div_le_one hnpos]; exact_mod_cast hn
  have hlogR : 0 < Real.log R := Real.log_pos hR1
  have hdre : (z / n).re = z.re / n := by simp
  have hdim : (z / n).im = z.im / n := by simp
  have hle : (z / n).re ≤ Real.log R := by rw [hdre, div_le_iff₀ hnpos]; linarith
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine exp_mem_SS hR1 hR2 hle (Or.inl ?_)
    rw [hdre, h1]; exact div_neg_of_neg_of_pos (by norm_num) hnpos
  · refine exp_mem_SS' hR1 hR2 hle ?_ ?_
    · rw [hdim]; intro h
      rw [div_eq_zero_iff] at h
      rcases h with h | h
      · rw [h] at h2; simp at h2
      · exact hnpos.ne' h
    · rw [hdim, abs_div, h2, abs_of_pos hnpos]; linarith [Real.pi_gt_three]

lemma Jc_eq : Jc = 2 * π := by
  set R : ℝ := Real.exp (1 / 10000) with hR
  have hR1 : 1 < R := by rw [hR, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
  have hR2 : R < 1001 / 1000 := by
    have := Real.add_one_le_exp (-(1 / 10000 : ℝ))
    have h2 : Real.exp (1 / 10000) * Real.exp (-(1 / 10000)) = 1 := by
      rw [← Real.exp_add]; simp
    rw [hR]; nlinarith [Real.exp_pos (1 / 10000 : ℝ)]
  have hlogR : Real.log R = 1 / 10000 := by rw [hR, Real.log_exp]
  set g0 : ℂ → ℂ := fun u => (1 - u)⁻¹ with hg0
  have hsum : ∀ u : ℂ, ‖u‖ < 1 → HasSum (fun n : ℕ => ((1 : ℝ) : ℂ) * u ^ n) (g0 u) := by
    intro u hu
    simpa [hg0] using hasSum_geometric_of_norm_lt_one hu
  have hg : DifferentiableOn ℂ g0 SS := by
    intro u hu
    refine ((differentiableAt_const _).sub differentiableAt_id).inv ?_ |>.differentiableWithinAt
    exact slitPlane_ne_zero hu.2
  have hgen := generic (fun _ => 1) g0 hsum hg hR1 hR2 (fun _ => 1) 1 ?_ ?_ ?_ ?_
  · have hc : Tendsto (fun n : ℕ => (2 * π * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) : ℂ)) atTop
        (𝓝 (2 * π * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ))) := tendsto_const_nhds
    have := tendsto_nhds_unique hgen hc
    simpa using this
  · intro z hz
    obtain ⟨-, -, -, -, hz0⟩ := Gam_props hz
    have hlim := ((n_exp_lim z).inv₀ (neg_ne_zero.2 hz0)).mul_const (exp (-z))
    rw [one_mul, show phi z = (-z)⁻¹ * exp (-z) by simp [phi, div_eq_mul_inv, mul_comm]]
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [Psi, hg0, mul_inv]
    push_cast
    ring
  · refine ⟨2 * Real.exp (1 / 2), ?_⟩
    filter_upwards [eventually_ge_atTop 5] with n hn z hz hre
    obtain ⟨hz1, hzre, -, -, -⟩ := Gam_props hz
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have hsm := Gam_div_small hz (by rw [hlogR]; norm_num) (by omega) hre
    rw [hlogR] at hsm
    have h2n : 2 / (n : ℝ) ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5
    have hb := (exp_sub_one_bounds (h := z / n) (by linarith)).1
    have hzn : ‖z / n‖ = ‖z‖ / n := by rw [norm_div, Complex.norm_natCast]
    have hw : (1 : ℝ) / 2 ≤ n * ‖1 - exp (z / n)‖ := by
      rw [norm_sub_rev]; rw [hzn] at hb
      calc (1 : ℝ) / 2 ≤ ‖z‖ / 2 := by linarith
        _ = n * (‖z‖ / n / 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hb hnpos.le
    simp only [Psi, hg0]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have he : Real.exp (-z.re) = Real.exp (-z.re / 2) * Real.exp (-z.re / 2) := by
      rw [← Real.exp_add]; ring_nf
    have he2 : Real.exp (-z.re / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
    have hpos : 0 < ‖1 - exp (z / n)‖ := by
      by_contra h; push Not at h
      have : ‖1 - exp (z / n)‖ = 0 := le_antisymm h (norm_nonneg _)
      rw [this] at hw; linarith
    rw [neg_re, he, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
    have hinv : 1 / (n : ℝ) * ‖1 - exp (z / n)‖⁻¹ ≤ 2 := by
      rw [one_div, ← mul_inv, inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    rw [← mul_assoc]
    calc 1 / (n : ℝ) * ‖1 - exp (z / n)‖⁻¹ * (Real.exp (-z.re / 2) * Real.exp (-z.re / 2))
        ≤ 2 * (Real.exp (1 / 2) * Real.exp (-z.re / 2)) := by
          refine mul_le_mul hinv ?_ (by positivity) (by norm_num)
          exact mul_le_mul_of_nonneg_right he2 (by positivity)
      _ = 2 * Real.exp (1 / 2) * Real.exp (-z.re / 2) := by ring
  · refine ⟨1 / (R - 1), fun y _ _ => ?_⟩
    simp only [hg0]
    rw [norm_inv, one_div]
    have hn : R - 1 ≤ ‖1 - R * exp (y * I)‖ := by
      have := norm_sub_norm_le (R * exp (y * I) : ℂ) 1
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith), norm_one, norm_sub_rev] at this
      exact this
    exact inv_anti₀ (by linarith) hn
  · simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ R))
      (inv_lt_one_of_one_lt₀ hR1)

lemma L_norm_ge {u : ℂ} (h1 : ‖1 - u‖ ≤ 1) : 1 ≤ ‖1 - log (1 - u)‖ := by
  have := re_le_norm (1 - log (1 - u))
  have h2 : (1 - log (1 - u)).re = 1 - Real.log ‖1 - u‖ := by simp [log_re]
  have h3 : Real.log ‖1 - u‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) h1
  linarith

lemma exp_poly_bound {x : ℝ} (hx : -1 ≤ x) :
    (x + 3) ^ 2 * Real.exp (-x) ≤ 96 * Real.exp (-x / 2) := by
  set s := (x + 3) / 4 with hs'
  have hs : 0 ≤ s := div_nonneg (by linarith) (by norm_num)
  have h1 := Real.quadratic_le_exp_of_nonneg hs
  have hx2 : x + 3 = 4 * s := by rw [hs']; ring
  have h2 : (x + 3) ^ 2 ≤ 32 * Real.exp s := by rw [hx2]; nlinarith
  have h3 : Real.exp s ≤ 3 * Real.exp (x / 2) := by
    have h4 : Real.exp s ≤ Real.exp (1 + x / 2) := Real.exp_le_exp.2 (by rw [hs']; linarith)
    rw [Real.exp_add] at h4
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (x / 2)]
  have h4 : Real.exp (x / 2) * Real.exp (-x) = Real.exp (-x / 2) := by
    rw [← Real.exp_add]; ring_nf
  calc (x + 3) ^ 2 * Real.exp (-x) ≤ 32 * (3 * Real.exp (x / 2)) * Real.exp (-x) := by
        gcongr; linarith
    _ = 96 * Real.exp (-x / 2) := by rw [← h4]; ring

lemma main_pt (g : ℂ → ℂ) (K : ℝ) {R : ℝ} (hR1 : 1 < R) (hR2 : R < 1001 / 1000)
    (hE : Tendsto (fun u : ℂ => g u * (1 - u) * (1 - log (1 - u)) ^ 2) (𝓝[SS] 1) (𝓝 (K : ℂ))) :
    ∀ z, Gam z → Tendsto (fun n : ℕ => ((Real.log (n + 1) ^ 2 / n : ℝ) : ℂ) * Psi g n z)
      atTop (𝓝 (K * phi z)) := by
  set E : ℂ → ℂ := fun u => g u * (1 - u) * (1 - log (1 - u)) ^ 2 with hEdef
  have hlogRp : 0 < Real.log R := Real.log_pos hR1
  have hX : Tendsto (fun n : ℕ => (n : ℝ) * Real.log R) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hlogRp
  intro z hz
  obtain ⟨hz1, hzre, hzim, hzslit, hz0⟩ := Gam_props hz
  set w : ℕ → ℂ := fun n => (n : ℂ) * (1 - exp (z / n)) with hwdef
  have hw : Tendsto w atTop (𝓝 (-z)) := n_exp_lim z
  have hw0 : ∀ᶠ n in atTop, w n ≠ 0 := hw.eventually_ne (neg_ne_zero.2 hz0)
  have hzdiv : Tendsto (fun n : ℕ => z / n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_div] using tendsto_const_div_atTop_nhds_zero_nat ‖z‖
  have hu : Tendsto (fun n : ℕ => exp (z / n)) atTop (𝓝[SS] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by
      have h := (continuous_exp.tendsto 0).comp hzdiv; rw [exp_zero] at h; exact h, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hX.eventually_ge_atTop z.re] with n hn hre
    exact mem_SS_of_Gam hR1 hR2 hn hz hre
  have hEu : Tendsto (fun n : ℕ => E (exp (z / n))) atTop (𝓝 (K : ℂ)) := hE.comp hu
  have hlogw : Tendsto (fun n => log (w n)) atTop (𝓝 (log (-z))) :=
    (continuousAt_clog hzslit).tendsto.comp hw
  have hn1t : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hlinv : Tendsto (fun n : ℕ => ((Real.log (n + 1))⁻¹ : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hn1t)
  have hnumr : Tendsto (fun n : ℕ => (1 - (Real.log (n + 1) - Real.log n) : ℝ)) atTop
      (𝓝 (1 - 0)) := tendsto_const_nhds.sub Real.tendsto_log_nat_add_one_sub_log
  have hnum : Tendsto (fun n : ℕ => (((1 - (Real.log (n + 1) - Real.log n) : ℝ) : ℂ) - log (w n)))
      atTop (𝓝 (((1 - 0 : ℝ) : ℂ) - log (-z))) :=
    ((Complex.continuous_ofReal.tendsto _).comp hnumr).sub hlogw
  have hratio := (hnum.mul ((Complex.continuous_ofReal.tendsto _).comp hlinv)).const_add 1
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at hratio
  set L : ℕ → ℂ := fun n => 1 - log (1 - exp (z / n)) with hLdef
  set ℓ : ℕ → ℂ := fun n => ((Real.log (n + 1) : ℝ) : ℂ) with hℓdef
  have hLl : Tendsto (fun n => L n / ℓ n) atTop (𝓝 1) := by
    refine hratio.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hw0] with n hn hwn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlpos : 0 < Real.log (n + 1) := Real.log_pos (by linarith)
    have hℓ0 : ℓ n ≠ 0 := by simp only [hℓdef]; exact_mod_cast hlpos.ne'
    have h1u : 1 - exp (z / n) = ((1 / n : ℝ) : ℂ) * w n := by
      simp only [hwdef]; push_cast
      field_simp
      rw [mul_div_cancel_left₀ _ (by exact_mod_cast hnpos.ne')]
    have hlog : log (1 - exp (z / n)) = ((-Real.log n : ℝ) : ℂ) + log (w n) := by
      rw [h1u, log_ofReal_mul (by positivity) hwn, one_div, Real.log_inv]
    have hℓ0' : ((Real.log (n + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlpos.ne'
    simp only [hLdef, hℓdef, Function.comp]
    rw [hlog]
    simp only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv]
    field_simp
    ring
  have hL0 : ∀ᶠ n in atTop, L n / ℓ n ≠ 0 := hLl.eventually_ne one_ne_zero
  have hsq : Tendsto (fun n => (ℓ n / L n) ^ 2) atTop (𝓝 1) := by
    have := (hLl.inv₀ one_ne_zero).pow 2
    simpa [inv_div] using this
  have hlim := ((hEu.mul (hw.inv₀ (neg_ne_zero.2 hz0))).mul hsq).mul_const (exp (-z))
  rw [show (K : ℂ) * phi z = K * (-z)⁻¹ * 1 * exp (-z) by simp [phi, div_eq_mul_inv]; ring]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hw0, hL0] with n hn hwn hLn
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h1u : 1 - exp (z / n) ≠ 0 := by
    intro h; apply hwn; simp only [hwdef, h, mul_zero]
  have hLn' : L n ≠ 0 := by intro h; apply hLn; rw [h, zero_div]
  simp only [hEdef, hwdef, Psi]
  simp only [hLdef] at hLn'
  simp only [hℓdef, hLdef]
  push_cast
  field_simp

set_option maxHeartbeats 1000000 in
lemma main_dom (g : ℂ → ℂ) {A ρ1 δ R : ℝ} (hA0 : 0 < A) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10000)
    (hδρ : 8 * δ ≤ ρ1) (hR1 : 1 < R) (hR2 : R < 1001 / 1000) (hlogR : Real.log R = δ)
    (hEb : ∀ u ∈ SS, ‖u - 1‖ < ρ1 → ‖g u * (1 - u) * (1 - log (1 - u)) ^ 2‖ ≤ A) :
    ∃ C, ∀ᶠ n : ℕ in atTop, ∀ z, Gam z → z.re ≤ n * Real.log R →
      ‖((Real.log (n + 1) ^ 2 / n : ℝ) : ℂ) * Psi g n z‖ ≤ C * Real.exp (-z.re / 2) := by
  have hlogRp : 0 < Real.log R := Real.log_pos hR1
  have hEnorm : ∀ u, ‖g u * (1 - u) * (1 - log (1 - u)) ^ 2‖ = ‖g u‖ * ‖1 - u‖ * ‖1 - log (1 - u)‖ ^ 2 := by
    intro u; rw [norm_mul, norm_mul, norm_pow]
  refine ⟨6912 * A, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / δ)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn z hz hre
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2n : 2 / (n : ℝ) ≤ δ := by
    rw [div_le_iff₀ hnpos]
    have : 2 / δ ≤ n := hN.trans (by exact_mod_cast le_of_max_le_left hn)
    rw [div_le_iff₀ hδ0] at this; linarith
  obtain ⟨hz1, hzre, hzim, -, -⟩ := Gam_props hz
  have hsm := Gam_div_small hz hlogRp hn1 hre
  rw [hlogR] at hsm
  have hb := exp_sub_one_bounds (h := z / n) (by linarith)
  have hzn : ‖z / n‖ = ‖z‖ / n := by rw [norm_div, Complex.norm_natCast]
  set u := exp (z / n) with hudef
  have huS : u ∈ SS := mem_SS_of_Gam hR1 hR2 hn1 hz hre
  have hD : ‖1 - u‖ = ‖u - 1‖ := norm_sub_rev _ _
  have hD1 : ‖1 - u‖ ≤ 4 * δ := by rw [hD]; linarith [hb.2]
  have hDle : ‖1 - u‖ ≤ 1 := by linarith
  have hEu := hEb u huS (by rw [← hD]; linarith)
  have hnD : (1 : ℝ) / 2 ≤ n * ‖1 - u‖ := by
    rw [hD]; have hb1 := hb.1; rw [hzn] at hb1
    calc (1 : ℝ) / 2 ≤ ‖z‖ / 2 := by linarith
      _ = n * (‖z‖ / n / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hb1 hnpos.le
  have hDpos : 0 < ‖1 - u‖ := by
    by_contra h; push Not at h
    have : ‖1 - u‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [this] at hnD; linarith
  have hLm := L_norm_ge hDle
  set Lm := ‖1 - log (1 - u)‖ with hLmdef
  have hP : Real.log (n + 1) ≤ (2 + 4 * ‖z‖) * Lm := by
    have hReL : (1 - log (1 - u)).re = 1 - Real.log ‖1 - u‖ := by simp [log_re]
    have hReLe := re_le_norm (1 - log (1 - u))
    have hz2 : 0 < 2 * ‖z‖ := by linarith
    have hlogD : Real.log ‖1 - u‖ ≤ Real.log (2 * ‖z‖) - Real.log n := by
      rw [← Real.log_div hz2.ne' hnpos.ne']
      refine Real.log_le_log hDpos ?_
      rw [hD]; have hb2 := hb.2; rw [hzn] at hb2; rw [mul_div_assoc]; exact hb2
    have hlogn1 : Real.log (n + 1) ≤ Real.log 2 + Real.log n := by
      rw [← Real.log_mul (by norm_num) hnpos.ne']
      exact Real.log_le_log (by linarith) (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith)
    have hl2 := Real.log_two_lt_d9
    have hlog2z : Real.log (2 * ‖z‖) ≤ 2 * ‖z‖ - 1 := Real.log_le_sub_one_of_pos hz2
    have hlog2z0 : 0 ≤ Real.log (2 * ‖z‖) := Real.log_nonneg (by linarith)
    have hzL := mul_nonneg (norm_nonneg z) (show (0 : ℝ) ≤ Lm by linarith)
    by_cases hc : Real.log (2 * ‖z‖) ≤ Real.log n / 2
    · rw [hLmdef] at hzL ⊢
      norm_num at hl2
      nlinarith
    · push Not at hc
      rw [hLmdef] at hzL ⊢
      norm_num at hl2
      nlinarith
  have hgn : ‖g u‖ * ‖1 - u‖ * Lm ^ 2 ≤ A := by rw [hLmdef, ← hEnorm]; exact hEu
  have hPnn : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith)
  have hcore : Real.log (n + 1) ^ 2 / n * ‖g u‖ ≤ (2 + 4 * ‖z‖) ^ 2 * A * 2 := by
    have hLm0 : 0 < Lm := by linarith
    calc Real.log (n + 1) ^ 2 / n * ‖g u‖
        = (Real.log (n + 1) / Lm) ^ 2 * (‖g u‖ * ‖1 - u‖ * Lm ^ 2) / (n * ‖1 - u‖) := by
          field_simp
      _ ≤ (2 + 4 * ‖z‖) ^ 2 * A / (n * ‖1 - u‖) := by
          gcongr
          rw [div_le_iff₀ hLm0]; exact hP
      _ ≤ (2 + 4 * ‖z‖) ^ 2 * A * 2 := by
          rw [div_le_iff₀ (by positivity)]
          have hQ : 0 ≤ (2 + 4 * ‖z‖) ^ 2 * A := by positivity
          have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * (n * ‖1 - u‖) by linarith) hQ
          linarith
  have hzx : ‖z‖ ≤ z.re + 3 := by
    have := Complex.norm_le_abs_re_add_abs_im z
    have : |z.re| ≤ z.re + 2 := by rw [abs_le]; constructor <;> linarith
    linarith
  have hsq : (2 + 4 * ‖z‖) ^ 2 ≤ 36 * (z.re + 3) ^ 2 := by
    have h6 : 2 + 4 * ‖z‖ ≤ 6 * (z.re + 3) := by linarith
    nlinarith [norm_nonneg z]
  have hep := exp_poly_bound hzre
  simp only [Psi]
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp, neg_re, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← mul_assoc]
  calc Real.log (n + 1) ^ 2 / n * ‖g u‖ * Real.exp (-z.re)
      ≤ 36 * (z.re + 3) ^ 2 * A * 2 * Real.exp (-z.re) := by
        refine mul_le_mul_of_nonneg_right (hcore.trans ?_) (Real.exp_pos _).le
        have := mul_le_mul_of_nonneg_right hsq hA0.le
        linarith
    _ = 72 * A * ((z.re + 3) ^ 2 * Real.exp (-z.re)) := by ring
    _ ≤ 72 * A * (96 * Real.exp (-z.re / 2)) := by gcongr
    _ = 6912 * A * Real.exp (-z.re / 2) := by ring

lemma main_M (g : ℂ → ℂ) {A ρ0 R : ℝ} (hg : DifferentiableOn ℂ g SS) (hR1 : 1 < R)
    (hR2 : R < 1001 / 1000) (hρ0p : 0 < ρ0) (hρ0b : ρ0 ≤ 1) (hRρ : R - 1 < ρ0)
    (hEb : ∀ u ∈ SS, ‖u - 1‖ < ρ0 → ‖g u * (1 - u) * (1 - log (1 - u)) ^ 2‖ ≤ A) :
    ∃ M, ∀ y : ℝ, 0 < y → y < 2 * π → ‖g (R * exp (y * I))‖ ≤ M := by
  have hEnorm : ∀ u, ‖g u * (1 - u) * (1 - log (1 - u)) ^ 2‖ = ‖g u‖ * ‖1 - u‖ * ‖1 - log (1 - u)‖ ^ 2 := by
    intro u; rw [norm_mul, norm_mul, norm_pow]
  have hcpt : IsCompact (Metric.sphere (0 : ℂ) R ∩ {u : ℂ | ρ0 ≤ ‖u - 1‖}) :=
    (isCompact_sphere (0 : ℂ) R).inter_right
      (isClosed_le continuous_const (by fun_prop))
  have hsub : Metric.sphere (0 : ℂ) R ∩ {u : ℂ | ρ0 ≤ ‖u - 1‖} ⊆ SS := by
    rintro u ⟨hu1, hu2⟩
    rw [mem_sphere_zero_iff_norm] at hu1
    refine ⟨by rw [hu1]; exact hR2, ?_⟩
    by_contra hns
    rw [mem_slitPlane_iff] at hns
    push Not at hns
    simp only [sub_re, one_re, sub_im, one_im] at hns
    have him : u.im = 0 := by linarith [hns.2]
    have hu' : u = (u.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hre1 : 1 ≤ u.re := by linarith [hns.1]
    rw [hu', Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hu1
    simp only [Set.mem_setOf_eq] at hu2
    rw [hu', show (u.re : ℂ) - 1 = ((u.re - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hu2
    linarith
  obtain ⟨Cf, hCf⟩ := hcpt.exists_bound_of_continuousOn (hg.continuousOn.mono hsub)
  refine ⟨max (A / (R - 1)) Cf, fun y hy1 hy2 => ?_⟩
  set u : ℂ := R * exp (y * I) with hudef
  have hun : ‖u‖ = R := by
    rw [hudef, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  by_cases hfar : ρ0 ≤ ‖u - 1‖
  · exact (hCf u ⟨by rw [mem_sphere_zero_iff_norm]; exact hun, hfar⟩).trans (le_max_right _ _)
  · push Not at hfar
    have huS : u ∈ SS := by
      have : u = exp (((Real.log R : ℝ) : ℂ) + y * I) := by
        rw [exp_add, ← ofReal_exp, Real.exp_log (by linarith)]
      rw [this]
      refine exp_mem_SS hR1 hR2 (by simp) (Or.inr ⟨by simpa using hy1, by simpa using hy2⟩)
    have hEu := hEb u huS (by linarith)
    have hD : ‖1 - u‖ = ‖u - 1‖ := norm_sub_rev _ _
    have hDle : ‖1 - u‖ ≤ 1 := by linarith
    have hLm := L_norm_ge hDle
    have hDR : R - 1 ≤ ‖1 - u‖ := by
      have := norm_sub_norm_le u 1
      rw [hun, norm_one] at this; linarith
    have hgn := hEnorm u
    refine le_trans ?_ (le_max_left _ _)
    rw [le_div_iff₀ (by linarith)]
    have h1 : ‖g u‖ * (R - 1) ≤ ‖g u‖ * ‖1 - u‖ :=
      mul_le_mul_of_nonneg_left hDR (norm_nonneg _)
    have h2 : ‖g u‖ * ‖1 - u‖ ≤ ‖g u‖ * ‖1 - u‖ * ‖1 - log (1 - u)‖ ^ 2 := by
      have : (1 : ℝ) ≤ ‖1 - log (1 - u)‖ ^ 2 := by nlinarith
      nlinarith [mul_nonneg (norm_nonneg (g u)) (norm_nonneg (1 - u))]
    linarith

lemma main_lam {R : ℝ} (hR1 : 1 < R) :
    Tendsto (fun n : ℕ => Real.log (n + 1) ^ 2 * R⁻¹ ^ n) atTop (𝓝 0) := by
  have hr : |R⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.2 (by linarith))]; exact inv_lt_one_of_one_lt₀ hR1
  refine squeeze_zero (fun n => by positivity) (fun n => ?_)
    (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hr)
  have h1 : Real.log (n + 1) ≤ n := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
    linarith
  have h0 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  gcongr

theorem main (c : ℕ → ℝ) (g : ℂ → ℂ) (K : ℝ) (hg : DifferentiableOn ℂ g SS)
    (hsum : ∀ u : ℂ, ‖u‖ < 1 → HasSum (fun n : ℕ => (c n : ℂ) * u ^ n) (g u))
    (hE : Tendsto (fun u : ℂ => g u * (1 - u) * (1 - log (1 - u)) ^ 2) (𝓝[SS] 1) (𝓝 (K : ℂ))) :
    Tendsto (fun n : ℕ => c n * Real.log (n + 1) ^ 2) atTop (𝓝 K) := by
  set E : ℂ → ℂ := fun u => g u * (1 - u) * (1 - log (1 - u)) ^ 2 with hEdef
  obtain ⟨ρ1, hρ1, hρ1b⟩ := Metric.tendsto_nhdsWithin_nhds.1 hE 1 one_pos
  set A : ℝ := ‖(K : ℂ)‖ + 1 with hA
  have hA0 : 0 < A := by positivity
  have hEb : ∀ u ∈ SS, ‖u - 1‖ < ρ1 → ‖E u‖ ≤ A := by
    intro u hu hd
    have h1 := hρ1b hu (by rwa [dist_eq_norm])
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (E u) (K : ℂ)
    simp only [hEdef] at h1 h2 ⊢
    rw [hA]; linarith
  have hEnorm : ∀ u, ‖E u‖ = ‖g u‖ * ‖1 - u‖ * ‖1 - log (1 - u)‖ ^ 2 := by
    intro u; simp only [hEdef]; rw [norm_mul, norm_mul, norm_pow]
  set ρ0 := min ρ1 1 with hρ0
  have hρ0p : 0 < ρ0 := lt_min hρ1 one_pos
  have hρ0a : ρ0 ≤ ρ1 := min_le_left _ _
  have hρ0b : ρ0 ≤ 1 := min_le_right _ _
  set δ := min (ρ0 / 8) (1 / 10000) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 / 10000 := min_le_right _ _
  have hδ2 : δ ≤ ρ0 / 8 := min_le_left _ _
  set R : ℝ := Real.exp δ with hR
  have hR1 : 1 < R := by rw [hR, ← Real.exp_zero]; exact Real.exp_lt_exp.2 hδ0
  have hRinv : Real.exp δ * Real.exp (-δ) = 1 := by rw [← Real.exp_add]; simp
  have hR2 : R < 1001 / 1000 := by
    have := Real.add_one_le_exp (-δ)
    rw [hR]; nlinarith [Real.exp_pos δ]
  have hRm1 : R - 1 ≤ 2 * δ := by
    have := Real.add_one_le_exp (-δ)
    rw [hR]; nlinarith [Real.exp_pos δ]
  have hlogR : Real.log R = δ := by rw [hR, Real.log_exp]
  have hlogRp : 0 < Real.log R := by rw [hlogR]; exact hδ0
  have hX : Tendsto (fun n : ℕ => (n : ℝ) * Real.log R) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hlogRp
  have hpt := main_pt g K hR1 hR2 hE
  have hdom := main_dom g hA0 hδ0 hδ1 (by linarith) hR1 hR2 hlogR
    (fun u hu hd => hEb u hu hd)
  have hM := main_M g hg hR1 hR2 hρ0p hρ0b (by linarith) (fun u hu hd => hEb u hu (by linarith))
  have hlam := main_lam hR1
  have hgen := generic c g hsum hg hR1 hR2 (fun n => Real.log (n + 1) ^ 2) K hpt hdom hM hlam
  rw [Jc_eq] at hgen
  have h' : Tendsto (fun n : ℕ => (((2 * π) * (c n * Real.log (n + 1) ^ 2) : ℝ) : ℂ)) atTop
      (𝓝 (((2 * π * K : ℝ)) : ℂ)) := by
    convert hgen using 1
    · ext n; push_cast; ring
    · push_cast; ring
  have hre := ((Complex.continuous_re.tendsto _).comp h').const_mul (2 * π)⁻¹
  have hpi : (2 * π)⁻¹ * (2 * π) = 1 := inv_mul_cancel₀ (by positivity)
  simp only [Function.comp, Complex.ofReal_re, ← mul_assoc, hpi, one_mul] at hre
  exact hre

end FOTransfer

theorem OMA.solution : OMA.R_oeis_a393880_R1.H2 := by
  intro c g K S h
  exact FOTransfer.main c g K h.1 h.2.1 h.2.2
