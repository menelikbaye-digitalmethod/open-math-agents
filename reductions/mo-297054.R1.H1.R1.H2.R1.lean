import OMAReductions.R_mo_297054_R1_H1_R1
import Mathlib

/-!
# Reduction of Krzyz conjecture at `n = 5` (`mo-297054.R1.H1.R1.H2`) to Schur parameters

This file reduces the fifth-coefficient Krzyz inequality `|f^(5)(0)/5!| ≤ 2/e` for holomorphic
nonvanishing functions `f : 𝔻 → 𝔻 \ {0}` to a purely algebraic inequality in the real parameter
`t = -Re(log f(0)) > 0` and the first four Schur parameters `(y0, y1, y2, y3)` with `0 ≤ y0 ≤ 1`
and `‖y1‖, ‖y2‖, ‖y3‖ ≤ 1`.

All complex analysis is proved here:
- Reduction from `‖f 0‖ ≤ 1` to `‖f 0‖ < 1` by radial scaling `r • f`, `r → 1⁻`.
- Rotation `z ↦ u * z` (`‖u‖ = 1`) making `G 0 = ‖G 0‖ ∈ [0, 1]` real and nonnegative.
- Exact 5th-order Taylor expansion of `f = exp L` with `L - a = z G (L - a + σ)` (`σ = -2t`).
- Four-step Schur algorithm on `r • G` (`0 < r < 1`) keeping all intermediate disks strictly inside
  the unit disk (`r ↦ 2r / (1 + r^2) < 1`), exact elimination of the fifth Schur parameter `y4`,
  and passage to the limit `r → 1⁻`.

What remains:
- `H1`: the exterior `t`-range (`t ≤ 11/10 ∨ 4 ≤ t`), where moduli-dominant bounds suffice.
- `H2`: the compact multiphase core (`11/10 < t ∧ t < 4`), corresponding to Samaris (2003).
-/

namespace OMA.R_mo_297054_R1_H1_R1_H2_R1

open Metric Complex
open OMA.R_mo_297054_R1 (holo_log mobius_le)
open OMA.R_mo_297054_R1_H1_R1 (lim_one)

/-- Exterior `t`-range (`t ≤ 11/10` or `4 ≤ t`) of the 4-parameter Schur bound for `n = 5`. -/
def H1 : Prop :=
  ∀ (t y0 : ℝ) (y1 y2 y3 : ℂ), 0 < t → (t ≤ 11 / 10 ∨ 4 ≤ t) →
    0 ≤ y0 → y0 ≤ 1 → ‖y1‖ ≤ 1 → ‖y2‖ ≤ 1 → ‖y3‖ ≤ 1 →
    let s0 : ℂ := ((1 - y0 ^ 2 : ℝ) : ℂ)
    let s1 : ℂ := ((1 - ‖y1‖ ^ 2 : ℝ) : ℂ)
    let s2 : ℂ := ((1 - ‖y2‖ ^ 2 : ℝ) : ℂ)
    let c0 : ℂ := (y0 : ℂ)
    let c1 : ℂ := starRingEnd ℂ y1
    let c2 : ℂ := starRingEnd ℂ y2
    let h2_1 := s2 * y3
    let h2_2 := -(c2 * y3 * h2_1)
    let h1_1 := s1 * y2
    let h1_2 := s1 * h2_1 - c1 * y2 * h1_1
    let h1_3 := s1 * h2_2 - c1 * (y2 * h1_2 + h2_1 * h1_1)
    let g0 : ℂ := (y0 : ℂ)
    let g1 := s0 * y1
    let g2 := s0 * h1_1 - c0 * y1 * g1
    let g3 := s0 * h1_2 - c0 * (y1 * g2 + h1_1 * g1)
    let g4 := s0 * h1_3 - c0 * (y1 * g3 + h1_1 * g2 + h1_2 * g1)
    let S := g4 +
      ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
      ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
      ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
      ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5
    t * ((1 - y0 ^ 2) * (1 - ‖y1‖ ^ 2) * (1 - ‖y2‖ ^ 2) * (1 - ‖y3‖ ^ 2) + ‖S‖) ≤
      Real.exp (t - 1)

/-- Compact multiphase core (`11/10 < t < 4`) of the 4-parameter Schur bound for `n = 5`. -/
def H2 : Prop :=
  ∀ (t y0 : ℝ) (y1 y2 y3 : ℂ), 11 / 10 < t → t < 4 →
    0 ≤ y0 → y0 ≤ 1 → ‖y1‖ ≤ 1 → ‖y2‖ ≤ 1 → ‖y3‖ ≤ 1 →
    let s0 : ℂ := ((1 - y0 ^ 2 : ℝ) : ℂ)
    let s1 : ℂ := ((1 - ‖y1‖ ^ 2 : ℝ) : ℂ)
    let s2 : ℂ := ((1 - ‖y2‖ ^ 2 : ℝ) : ℂ)
    let c0 : ℂ := (y0 : ℂ)
    let c1 : ℂ := starRingEnd ℂ y1
    let c2 : ℂ := starRingEnd ℂ y2
    let h2_1 := s2 * y3
    let h2_2 := -(c2 * y3 * h2_1)
    let h1_1 := s1 * y2
    let h1_2 := s1 * h2_1 - c1 * y2 * h1_1
    let h1_3 := s1 * h2_2 - c1 * (y2 * h1_2 + h2_1 * h1_1)
    let g0 : ℂ := (y0 : ℂ)
    let g1 := s0 * y1
    let g2 := s0 * h1_1 - c0 * y1 * g1
    let g3 := s0 * h1_2 - c0 * (y1 * g2 + h1_1 * g1)
    let g4 := s0 * h1_3 - c0 * (y1 * g3 + h1_1 * g2 + h1_2 * g1)
    let S := g4 +
      ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
      ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
      ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
      ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5
    t * ((1 - y0 ^ 2) * (1 - ‖y1‖ ^ 2) * (1 - ‖y2‖ ^ 2) * (1 - ‖y3‖ ^ 2) + ‖S‖) ≤
      Real.exp (t - 1)

section Helpers

private lemma contDiffAt_of_diffOn {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 1)) (n : ℕ) :
    ContDiffAt ℂ n u 0 :=
  ((hu.analyticOnNhd isOpen_ball) 0 (mem_ball_self one_pos)).contDiffAt.of_le le_top

private lemma eqOn_iteratedDeriv {u v : ℂ → ℂ} (h : Set.EqOn u v (ball (0 : ℂ) 1)) (n : ℕ) :
    iteratedDeriv n u 0 = iteratedDeriv n v 0 := by
  have hev : u =ᶠ[nhds (0 : ℂ)] v :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1, isOpen_ball.mem_nhds (mem_ball_self one_pos), h⟩
  exact hev.iteratedDeriv_eq n

private lemma iteratedDeriv_const_pos (c : ℂ) : ∀ n : ℕ, 0 < n →
    iteratedDeriv n (fun _ : ℂ => c) 0 = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [iteratedDeriv_succ']
  have hd : deriv (fun _ : ℂ => c) = fun _ => (0 : ℂ) := by ext z; exact deriv_const z c
  rw [hd]
  clear hn
  induction k with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have h0 : deriv (fun _ : ℂ => (0 : ℂ)) = fun _ => (0 : ℂ) := by ext z; exact deriv_const z 0
    rw [h0]
    exact ih

private lemma iteratedDeriv_sub_const_pos (f : ℂ → ℂ) (c : ℂ) (k : ℕ) :
    iteratedDeriv (k + 1) (fun z => f z - c) 0 = iteratedDeriv (k + 1) f 0 := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  have hd : deriv (fun z => f z - c) = deriv f := by ext z; exact deriv_sub_const c
  rw [hd]

private lemma iteratedDeriv_add_const_pos (f : ℂ → ℂ) (c : ℂ) {n : ℕ} (hn : 0 < n) :
    iteratedDeriv n (fun z => f z + c) 0 = iteratedDeriv n f 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  have hd : deriv (fun z => f z + c) = deriv f := by ext z; exact deriv_add_const c
  rw [hd]

private lemma taylor_mul {u v : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 1))
    (hv : DifferentiableOn ℂ v (ball 0 1)) (n : ℕ) :
    iteratedDeriv n (fun z => u z * v z) 0 / (n.factorial : ℂ) =
      ∑ i ∈ Finset.range (n + 1),
        (iteratedDeriv i u 0 / (i.factorial : ℂ)) *
          (iteratedDeriv (n - i) v 0 / ((n - i).factorial : ℂ)) := by
  change iteratedDeriv n (u * v) 0 / (n.factorial : ℂ) = _
  rw [iteratedDeriv_mul (contDiffAt_of_diffOn hu n) (contDiffAt_of_diffOn hv n), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcho : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hfn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hfi : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hfni : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - i)
  field_simp [hfn, hfi, hfni]
  linear_combination iteratedDeriv i u 0 * iteratedDeriv (n - i) v 0 * hcho

private lemma taylor_z_mul {u v : ℂ → ℂ} (hv : DifferentiableOn ℂ v (ball 0 1))
    (h : Set.EqOn u (fun z => z * v z) (ball (0 : ℂ) 1)) (n : ℕ) :
    iteratedDeriv (n + 1) u 0 / ((n + 1).factorial : ℂ) =
      iteratedDeriv n v 0 / (n.factorial : ℂ) := by
  rw [eqOn_iteratedDeriv h (n + 1)]
  have hid : DifferentiableOn ℂ (fun z : ℂ => z) (ball 0 1) := differentiableOn_id
  rw [taylor_mul hid hv (n + 1)]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : iteratedDeriv 0 (fun z : ℂ => z) 0 = 0 := by simp
  have h1 : iteratedDeriv 1 (fun z : ℂ => z) 0 = 1 := by simp [iteratedDeriv_one]
  have hge2 : ∀ k : ℕ, iteratedDeriv (k + 2) (fun z : ℂ => z) 0 = 0 := by
    intro k
    rw [show k + 2 = (k + 1) + 1 by omega, iteratedDeriv_succ']
    have hd : deriv (fun z : ℂ => z) = fun _ => (1 : ℂ) := by ext z; simp
    rw [hd]
    exact iteratedDeriv_const_pos 1 (k + 1) (Nat.succ_pos k)
  have hrest : ∑ x ∈ Finset.range n,
      (iteratedDeriv (x + 1 + 1) (fun z : ℂ => z) 0 / ((x + 1 + 1).factorial : ℂ)) *
        (iteratedDeriv (n + 1 - (x + 1 + 1)) v 0 / ((n + 1 - (x + 1 + 1)).factorial : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [show x + 1 + 1 = x + 2 by omega, hge2 x]
    simp
  rw [hrest, h0, h1]
  simp

private lemma mob_strict_bound {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {c w : ℂ}
    (hc : ‖c‖ ≤ r) (hw : ‖w‖ ≤ r) :
    1 - starRingEnd ℂ c * w ≠ 0 ∧
      ‖(w - c) / (1 - starRingEnd ℂ c * w)‖ ≤ 2 * r / (1 + r ^ 2) := by
  have hcw : ‖starRingEnd ℂ c * w‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg c, norm_nonneg w]
  have hne : 1 - starRingEnd ℂ c * w ≠ 0 := by
    intro h
    have : (1 : ℂ) = starRingEnd ℂ c * w := sub_eq_zero.mp h
    have := congrArg norm this
    simp only [norm_one] at this
    linarith
  refine ⟨hne, ?_⟩
  rw [norm_div]
  have hden_pos : 0 < ‖1 - starRingEnd ℂ c * w‖ := norm_pos_iff.mpr hne
  have hR_pos : 0 < 1 + r ^ 2 := by positivity
  rw [div_le_div_iff₀ hden_pos hR_pos]
  have hsq : ‖1 - starRingEnd ℂ c * w‖ ^ 2 - ‖w - c‖ ^ 2 =
      (1 - ‖c‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hden_le : ‖1 - starRingEnd ℂ c * w‖ ≤ 1 + r ^ 2 := by
    calc ‖1 - starRingEnd ℂ c * w‖ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ c * w‖ := norm_sub_le _ _
      _ = 1 + ‖c‖ * ‖w‖ := by rw [norm_one, norm_mul, Complex.norm_conj]
      _ ≤ 1 + r ^ 2 := by nlinarith [norm_nonneg c, norm_nonneg w]
  have hprod : (1 - r ^ 2) ^ 2 ≤ (1 - ‖c‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    have h1 : 1 - r ^ 2 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
    have h2 : 1 - r ^ 2 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h0 : 0 ≤ 1 - r ^ 2 := by nlinarith
    nlinarith
  have hmain : (1 + r ^ 2) ^ 2 * ‖w - c‖ ^ 2 ≤ (2 * r) ^ 2 * ‖1 - starRingEnd ℂ c * w‖ ^ 2 := by
    have hden_sq : ‖1 - starRingEnd ℂ c * w‖ ^ 2 ≤ (1 + r ^ 2) ^ 2 :=
      pow_le_pow_left₀ hden_pos.le hden_le 2
    nlinarith
  have hlhs : 0 ≤ ‖w - c‖ * (1 + r ^ 2) := by positivity
  have hrhs : 0 ≤ 2 * r * ‖1 - starRingEnd ℂ c * w‖ := by positivity
  nlinarith [sq_nonneg (‖w - c‖ * (1 + r ^ 2) - 2 * r * ‖1 - starRingEnd ℂ c * w‖)]

/-- One step of the Schur algorithm on a strictly bounded holomorphic function on the unit disk. -/
private lemma schur_step (H : ℂ → ℂ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hH : DifferentiableOn ℂ H (ball 0 1)) (hHb : ∀ z ∈ ball (0 : ℂ) 1, ‖H z‖ ≤ r) :
    ∃ H' : ℂ → ℂ, DifferentiableOn ℂ H' (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖H' z‖ ≤ 2 * r / (1 + r ^ 2)) ∧
      Set.EqOn (fun z => H z - H 0)
        (fun z => z * (H' z * (1 - starRingEnd ℂ (H 0) * H z))) (ball (0 : ℂ) 1) := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hD : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := isOpen_ball.mem_nhds m0
  set y := H 0
  have hy : ‖y‖ ≤ r := hHb 0 m0
  set R : ℝ := 2 * r / (1 + r ^ 2)
  set M : ℂ → ℂ := fun z => (H z - y) / (1 - starRingEnd ℂ y * H z)
  have hne : ∀ z ∈ ball (0 : ℂ) 1, 1 - starRingEnd ℂ y * H z ≠ 0 :=
    fun z hz => (mob_strict_bound hr0 hr1 hy (hHb z hz)).1
  have hMd : DifferentiableOn ℂ M (ball 0 1) :=
    (hH.sub_const y).div ((differentiableOn_const 1).sub ((differentiableOn_const _).mul hH)) hne
  have hM0 : M 0 = 0 := by simp [M, y]
  have hmaps : Set.MapsTo M (ball 0 1) (closedBall (M 0) R) := by
    intro z hz
    rw [hM0, mem_closedBall, dist_zero_right]
    exact (mob_strict_bound hr0 hr1 hy (hHb z hz)).2
  refine ⟨dslope M 0, (Complex.differentiableOn_dslope hD).2 hMd, ?_, ?_⟩
  · intro z hz
    have h := Complex.norm_dslope_le_div_of_mapsTo_ball hMd hmaps hz
    simpa using h
  · intro z hz
    have hsub := sub_smul_dslope M 0 z
    rw [hM0, sub_zero, sub_zero, smul_eq_mul] at hsub
    have hmz : M z = z * dslope M 0 z := hsub.symm
    have hmul := congrArg (fun w => w * (1 - starRingEnd ℂ y * H z)) hmz
    dsimp only [M] at hmul
    rw [div_mul_cancel₀ _ (hne z hz)] at hmul
    dsimp only
    rw [hmul]
    ring

private lemma schur_taylor_step {H H' : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (hH' : DifferentiableOn ℂ H' (ball 0 1))
    (hid : Set.EqOn (fun z => H z - H 0)
      (fun z => z * (H' z * (1 - starRingEnd ℂ (H 0) * H z))) (ball (0 : ℂ) 1))
    (k : ℕ) :
    iteratedDeriv (k + 1) H 0 / ((k + 1).factorial : ℂ) =
      (((1 - ‖H 0‖ ^ 2 : ℝ) : ℂ)) * (iteratedDeriv k H' 0 / (k.factorial : ℂ)) -
        starRingEnd ℂ (H 0) * ∑ i ∈ Finset.range k,
          (iteratedDeriv i H' 0 / (i.factorial : ℂ)) *
            (iteratedDeriv (k - i) H 0 / ((k - i).factorial : ℂ)) := by
  have hsub : iteratedDeriv (k + 1) (fun z => H z - H 0) 0 = iteratedDeriv (k + 1) H 0 :=
    iteratedDeriv_sub_const_pos H (H 0) k
  have hQ : DifferentiableOn ℂ (fun z => 1 - starRingEnd ℂ (H 0) * H z) (ball 0 1) :=
    (differentiableOn_const 1).sub ((differentiableOn_const _).mul hH)
  have hPQ : DifferentiableOn ℂ (fun z => H' z * (1 - starRingEnd ℂ (H 0) * H z)) (ball 0 1) :=
    hH'.mul hQ
  have h1 := taylor_z_mul hPQ hid k
  rw [hsub] at h1
  rw [h1, taylor_mul hH' hQ k, Finset.sum_range_succ]
  have hQ0 : iteratedDeriv 0 (fun z => 1 - starRingEnd ℂ (H 0) * H z) 0 =
      ((1 - ‖H 0‖ ^ 2 : ℝ) : ℂ) := by
    simp only [iteratedDeriv_zero]
    rw [Complex.conj_mul']
    push_cast; ring
  have hQpos : ∀ m : ℕ, 0 < m →
      iteratedDeriv m (fun z => 1 - starRingEnd ℂ (H 0) * H z) 0 =
        -starRingEnd ℂ (H 0) * iteratedDeriv m H 0 := by
    intro m hm
    have hconst : iteratedDeriv m (fun _ : ℂ => (1 : ℂ)) 0 = 0 :=
      iteratedDeriv_const_pos 1 m hm
    change iteratedDeriv m ((fun _ : ℂ => (1 : ℂ)) - (fun z => starRingEnd ℂ (H 0) * H z)) 0 = _
    rw [iteratedDeriv_sub (contDiffAt_const (c := (1 : ℂ)))
      ((contDiffAt_const (c := starRingEnd ℂ (H 0))).mul (contDiffAt_of_diffOn hH m))]
    rw [hconst, zero_sub, iteratedDeriv_const_mul_field (starRingEnd ℂ (H 0)) H]
    ring
  have hsum : ∑ i ∈ Finset.range k,
      (iteratedDeriv i H' 0 / (i.factorial : ℂ)) *
        (iteratedDeriv (k - i) (fun z => 1 - starRingEnd ℂ (H 0) * H z) 0 /
          ((k - i).factorial : ℂ)) =
      -(starRingEnd ℂ (H 0) * ∑ i ∈ Finset.range k,
        (iteratedDeriv i H' 0 / (i.factorial : ℂ)) *
          (iteratedDeriv (k - i) H 0 / ((k - i).factorial : ℂ))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    rw [hQpos (k - i) (by omega)]
    ring
  rw [hsum, Nat.sub_self, hQ0]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one]
  ring

private lemma radius_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < 2 * r / (1 + r ^ 2) ∧ 2 * r / (1 + r ^ 2) < 1 := by
  have hden : 0 < 1 + r ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hden]
  nlinarith [sq_nonneg (1 - r)]

/-- Four-step Schur bound for a strictly bounded holomorphic function `H0` with real nonnegative `H0 0`. -/
private lemma schur_four_bound (h1 : H1) (h2 : H2) (t r : ℝ) (ht0 : 0 < t) (hr0 : 0 < r) (hr1 : r < 1)
    (H0 : ℂ → ℂ) (hH0d : DifferentiableOn ℂ H0 (ball 0 1))
    (hH0b : ∀ z ∈ ball (0 : ℂ) 1, ‖H0 z‖ ≤ r)
    (y0 : ℝ) (hy0_nonneg : 0 ≤ y0) (hy0_eq : H0 0 = (y0 : ℂ)) :
    let g0 := iteratedDeriv 0 H0 0 / (Nat.factorial 0 : ℂ)
    let g1 := iteratedDeriv 1 H0 0 / (Nat.factorial 1 : ℂ)
    let g2 := iteratedDeriv 2 H0 0 / (Nat.factorial 2 : ℂ)
    let g3 := iteratedDeriv 3 H0 0 / (Nat.factorial 3 : ℂ)
    let g4 := iteratedDeriv 4 H0 0 / (Nat.factorial 4 : ℂ)
    t * ‖g4 +
      ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
      ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
      ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
      ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5‖ ≤
      Real.exp (t - 1) := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨H1', hH1d, hH1b, hid0⟩ := schur_step H0 r hr0 hr1 hH0d hH0b
  obtain ⟨hr10, hr11⟩ := radius_lt_one hr0 hr1
  obtain ⟨H2', hH2d, hH2b, hid1⟩ := schur_step H1' _ hr10 hr11 hH1d hH1b
  obtain ⟨hr20, hr21⟩ := radius_lt_one hr10 hr11
  obtain ⟨H3', hH3d, hH3b, hid2⟩ := schur_step H2' _ hr20 hr21 hH2d hH2b
  obtain ⟨hr30, hr31⟩ := radius_lt_one hr20 hr21
  obtain ⟨H4', hH4d, hH4b, hid3⟩ := schur_step H3' _ hr30 hr31 hH3d hH3b
  obtain ⟨_, hr41⟩ := radius_lt_one hr30 hr31
  have hy0_le : y0 ≤ 1 := by
    have : ‖H0 0‖ ≤ r := hH0b 0 m0
    rw [hy0_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy0_nonneg] at this
    linarith
  set y1 := H1' 0
  set y2 := H2' 0
  set y3 := H3' 0
  set y4 := H4' 0
  have hy1_le : ‖y1‖ ≤ 1 := (hH1b 0 m0).trans hr11.le
  have hy2_le : ‖y2‖ ≤ 1 := (hH2b 0 m0).trans hr21.le
  have hy3_le : ‖y3‖ ≤ 1 := (hH3b 0 m0).trans hr31.le
  have hy4_le : ‖y4‖ ≤ 1 := (hH4b 0 m0).trans hr41.le
  have hH0_norm : ‖H0 0‖ = y0 := by
    rw [hy0_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy0_nonneg]
  have hH0_conj : starRingEnd ℂ (H0 0) = (y0 : ℂ) := by
    rw [hy0_eq, Complex.conj_ofReal]
  set g0 := iteratedDeriv 0 H0 0 / (Nat.factorial 0 : ℂ)
  set g1 := iteratedDeriv 1 H0 0 / (Nat.factorial 1 : ℂ)
  set g2 := iteratedDeriv 2 H0 0 / (Nat.factorial 2 : ℂ)
  set g3 := iteratedDeriv 3 H0 0 / (Nat.factorial 3 : ℂ)
  set g4 := iteratedDeriv 4 H0 0 / (Nat.factorial 4 : ℂ)
  set s0 : ℂ := ((1 - y0 ^ 2 : ℝ) : ℂ)
  set s1 : ℂ := ((1 - ‖y1‖ ^ 2 : ℝ) : ℂ)
  set s2 : ℂ := ((1 - ‖y2‖ ^ 2 : ℝ) : ℂ)
  set s3 : ℂ := ((1 - ‖y3‖ ^ 2 : ℝ) : ℂ)
  set c0 : ℂ := (y0 : ℂ)
  set c1 : ℂ := starRingEnd ℂ y1
  set c2 : ℂ := starRingEnd ℂ y2
  have kh3_1 : iteratedDeriv 1 H3' 0 / (Nat.factorial 1 : ℂ) = s3 * y4 := by
    have h := schur_taylor_step hH3d hH4d hid3 0
    simpa [s3, y3, y4] using h
  have kh2_1 : iteratedDeriv 1 H2' 0 / (Nat.factorial 1 : ℂ) = s2 * y3 := by
    have h := schur_taylor_step hH2d hH3d hid2 0
    simpa [s2, y2, y3] using h
  have kh2_2 : iteratedDeriv 2 H2' 0 / (Nat.factorial 2 : ℂ) =
      s2 * (s3 * y4) - c2 * y3 * (s2 * y3) := by
    have h := schur_taylor_step hH2d hH3d hid2 1
    rw [Finset.sum_range_one] at h
    simp only [Nat.sub_zero, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
    rw [kh3_1, kh2_1] at h
    dsimp only [s2, c2, y2, y3] at h ⊢
    rw [h]; ring
  have kh1_1 : iteratedDeriv 1 H1' 0 / (Nat.factorial 1 : ℂ) = s1 * y2 := by
    have h := schur_taylor_step hH1d hH2d hid1 0
    simpa [s1, y1, y2] using h
  have kh1_2 : iteratedDeriv 2 H1' 0 / (Nat.factorial 2 : ℂ) =
      s1 * (s2 * y3) - c1 * y2 * (s1 * y2) := by
    have h := schur_taylor_step hH1d hH2d hid1 1
    rw [Finset.sum_range_one] at h
    simp only [Nat.sub_zero, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
    rw [kh2_1, kh1_1] at h
    dsimp only [s1, c1, y1, y2] at h ⊢
    rw [h]; ring
  have kh1_3 : iteratedDeriv 3 H1' 0 / (Nat.factorial 3 : ℂ) =
      s1 * (s2 * (s3 * y4) - c2 * y3 * (s2 * y3)) -
        c1 * (y2 * (s1 * (s2 * y3) - c1 * y2 * (s1 * y2)) + (s2 * y3) * (s1 * y2)) := by
    have h := schur_taylor_step hH1d hH2d hid1 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [show 2 - 1 = 1 by rfl, Nat.sub_zero, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, div_one] at h
    rw [kh2_2, kh2_1, kh1_2, kh1_1] at h
    dsimp only [s1, c1, y1, y2] at h ⊢
    rw [h]
  have kg0 : g0 = (y0 : ℂ) := by simp [g0, hy0_eq, c0]
  have kg1 : g1 = s0 * y1 := by
    have h := schur_taylor_step hH0d hH1d hid0 0
    simpa [g1, s0, hH0_norm, y1] using h
  have kg2 : g2 = s0 * (s1 * y2) - c0 * y1 * g1 := by
    have h := schur_taylor_step hH0d hH1d hid0 1
    rw [Finset.sum_range_one] at h
    simp only [Nat.sub_zero, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
    rw [hH0_norm, hH0_conj, kh1_1] at h
    change g2 = _ at h
    dsimp only [s0, c0, y1, g1] at h ⊢
    rw [h]; ring
  have kg3 : g3 = s0 * (s1 * (s2 * y3) - c1 * y2 * (s1 * y2)) - c0 * (y1 * g2 + (s1 * y2) * g1) := by
    have h := schur_taylor_step hH0d hH1d hid0 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [show 2 - 1 = 1 by rfl, Nat.sub_zero, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, div_one] at h
    rw [hH0_norm, hH0_conj, kh1_2, kh1_1] at h
    change g3 = _ at h
    dsimp only [s0, c0, y1, g2, g1] at h ⊢
    rw [h]
  have kg4 : g4 = s0 * (s1 * (s2 * (s3 * y4) - c2 * y3 * (s2 * y3)) -
        c1 * (y2 * (s1 * (s2 * y3) - c1 * y2 * (s1 * y2)) + (s2 * y3) * (s1 * y2))) -
      c0 * (y1 * g3 + (s1 * y2) * g2 + (s1 * (s2 * y3) - c1 * y2 * (s1 * y2)) * g1) := by
    have h := schur_taylor_step hH0d hH1d hid0 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [show 3 - 2 = 1 by rfl, show 3 - 1 = 2 by rfl, Nat.sub_zero, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one] at h
    rw [hH0_norm, hH0_conj, kh1_3, kh1_2, kh1_1] at h
    change g4 = _ at h
    dsimp only [s0, c0, y1, g3, g2, g1] at h ⊢
    rw [h]
  set h2_1 := s2 * y3
  set h2_2 := -(c2 * y3 * h2_1)
  set h1_1 := s1 * y2
  set h1_2 := s1 * h2_1 - c1 * y2 * h1_1
  set h1_3 := s1 * h2_2 - c1 * (y2 * h1_2 + h2_1 * h1_1)
  set g0' : ℂ := (y0 : ℂ)
  set g1' := s0 * y1
  set g2' := s0 * h1_1 - c0 * y1 * g1'
  set g3' := s0 * h1_2 - c0 * (y1 * g2' + h1_1 * g1')
  set g4' := s0 * h1_3 - c0 * (y1 * g3' + h1_1 * g2' + h1_2 * g1')
  set S' := g4' +
    ((2 * (1 - t) : ℝ) : ℂ) * (g0' * g3' + g1' * g2') +
    ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0' ^ 2 * g2' + g0' * g1' ^ 2) +
    ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0' ^ 3 * g1') +
    ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0' ^ 5
  have hbound :
      t * ((1 - y0 ^ 2) * (1 - ‖y1‖ ^ 2) * (1 - ‖y2‖ ^ 2) * (1 - ‖y3‖ ^ 2) + ‖S'‖) ≤
        Real.exp (t - 1) := by
    by_cases ht_ext : t ≤ 11 / 10 ∨ 4 ≤ t
    · exact h1 t y0 y1 y2 y3 ht0 ht_ext hy0_nonneg hy0_le hy1_le hy2_le hy3_le
    · push Not at ht_ext
      exact h2 t y0 y1 y2 y3 ht_ext.1 ht_ext.2 hy0_nonneg hy0_le hy1_le hy2_le hy3_le
  have hg0' : g0 = g0' := kg0
  have hg1' : g1 = g1' := kg1
  have hg2' : g2 = g2' := by rw [kg2, hg1']
  have hg3' : g3 = g3' := by rw [kg3, hg2', hg1']
  have hg4' : g4 = s0 * s1 * s2 * s3 * y4 + g4' := by
    rw [kg4, hg3', hg2', hg1']
    dsimp only [g4', h1_3, h1_2, h1_1, h2_2, h2_1]
    ring
  have hsplit : g4 +
      ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
      ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
      ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
      ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5 =
      s0 * s1 * s2 * s3 * y4 + S' := by
    rw [hg4', hg3', hg2', hg1', hg0']
    dsimp only [S']
    ring
  dsimp only
  rw [hsplit]
  have hnn0 : 0 ≤ 1 - y0 ^ 2 := by nlinarith
  have hnn1 : 0 ≤ 1 - ‖y1‖ ^ 2 := by nlinarith [norm_nonneg y1]
  have hnn2 : 0 ≤ 1 - ‖y2‖ ^ 2 := by nlinarith [norm_nonneg y2]
  have hnn3 : 0 ≤ 1 - ‖y3‖ ^ 2 := by nlinarith [norm_nonneg y3]
  have htri : ‖s0 * s1 * s2 * s3 * y4 + S'‖ ≤
      (1 - y0 ^ 2) * (1 - ‖y1‖ ^ 2) * (1 - ‖y2‖ ^ 2) * (1 - ‖y3‖ ^ 2) + ‖S'‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    simp only [s0, s1, s2, s3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn0,
      abs_of_nonneg hnn1, abs_of_nonneg hnn2, abs_of_nonneg hnn3]
    have hprod_nn : 0 ≤ (1 - y0 ^ 2) * (1 - ‖y1‖ ^ 2) * (1 - ‖y2‖ ^ 2) * (1 - ‖y3‖ ^ 2) := by
      positivity
    exact mul_le_of_le_one_right hprod_nn hy4_le
  exact (mul_le_mul_of_nonneg_left htri ht0.le).trans hbound

/-- Reduction of the strict `n = 5` Krzyz inequality (with real nonnegative `G 0`) to `H1` and `H2`. -/
private lemma krzyz_five_strict_rot (h1 : H1) (h2 : H2) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ ‖g z‖ ≤ 1) (h0 : ‖g 0‖ < 1)
    (hGreal : ∀ L : ℂ → ℂ, L 0 = Complex.log (g 0) →
      (∀ z ∈ ball (0 : ℂ) 1, HasDerivAt L (deriv g z / g z) z) →
      (dslope (fun z => (L z - L 0) / (L z + starRingEnd ℂ (L 0))) 0 0).im = 0 ∧
      0 ≤ (dslope (fun z => (L z - L 0) / (L z + starRingEnd ℂ (L 0))) 0 0).re) :
    ‖iteratedDeriv 5 g 0 / (Nat.factorial 5 : ℂ)‖ ≤ 2 / Real.exp 1 := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hD : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := isOpen_ball.mem_nhds m0
  obtain ⟨L, hL0, hL, hexp⟩ := holo_log g hg (fun z hz => (hb z hz).1)
  have hg0 : g 0 ≠ 0 := (hb 0 m0).1
  have hre : ∀ z ∈ ball (0 : ℂ) 1, (L z).re ≤ 0 := by
    intro z hz
    have h := (hb z hz).2
    rw [hexp z hz, Complex.norm_exp] at h
    exact Real.exp_le_one_iff.mp h
  set a := L 0
  have hare : a.re = Real.log ‖g 0‖ := by rw [hL0, Complex.log_re]
  have hpos : 0 < ‖g 0‖ := norm_pos_iff.mpr hg0
  have ha : a.re < 0 := by rw [hare]; exact Real.log_neg hpos h0
  set σ := a + starRingEnd ℂ a
  have hden : ∀ z ∈ ball (0 : ℂ) 1, L z + starRingEnd ℂ a ≠ 0 := by
    intro z hz h
    have := congrArg Complex.re h
    simp at this
    linarith [hre z hz]
  set F : ℂ → ℂ := fun z => (L z - a) / (L z + starRingEnd ℂ a)
  have hFd : DifferentiableOn ℂ F (ball 0 1) := by
    intro z hz
    exact (((hL z hz).sub_const a).div ((hL z hz).add_const _)
      (hden z hz)).differentiableAt.differentiableWithinAt
  have hF0 : F 0 = 0 := by simp [F, a]
  have hmaps : Set.MapsTo F (ball 0 1) (closedBall (F 0) 1) := by
    intro z hz
    rw [hF0, mem_closedBall, dist_zero_right]
    exact mobius_le a (L z) ha (hre z hz)
  set G : ℂ → ℂ := dslope F 0
  have hGd : DifferentiableOn ℂ G (ball 0 1) := (Complex.differentiableOn_dslope hD).2 hFd
  have hGb : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ 1 := by
    intro z hz
    have := Complex.norm_dslope_le_div_of_mapsTo_ball hFd hmaps hz
    simpa using this
  have hG0_im_re : (G 0).im = 0 ∧ 0 ≤ (G 0).re := hGreal L hL0 hL
  have hG0_eq : G 0 = ((G 0).re : ℂ) := Complex.ext rfl (by simpa using hG0_im_re.1)
  have hG0_nonneg : 0 ≤ (G 0).re := hG0_im_re.2
  have hLd : DifferentiableOn ℂ L (ball 0 1) :=
    fun z hz => (hL z hz).differentiableAt.differentiableWithinAt
  set M : ℂ → ℂ := fun z => L z - a
  have hMd : DifferentiableOn ℂ M (ball 0 1) := hLd.sub_const a
  set N : ℂ → ℂ := fun z => M z + σ
  have hNd : DifferentiableOn ℂ N (ball 0 1) := hMd.add_const σ
  have hGNd : DifferentiableOn ℂ (fun z => G z * N z) (ball 0 1) := hGd.mul hNd
  have hidM : Set.EqOn M (fun z => z * (G z * N z)) (ball (0 : ℂ) 1) := by
    intro z hz
    have hsub := sub_smul_dslope F 0 z
    rw [hF0, sub_zero, sub_zero, smul_eq_mul] at hsub
    have hFG : F z = z * G z := hsub.symm
    have e : M z + σ = L z + starRingEnd ℂ a := by simp only [M, σ]; ring
    dsimp only [N]
    rw [e, ← mul_assoc, ← hFG]
    dsimp only [F, M]
    rw [div_mul_cancel₀ _ (hden z hz)]
  have hM0 : M 0 = 0 := by simp [M, a]
  have hN0 : N 0 = σ := by simp [N, hM0]
  have hNpos : ∀ k : ℕ, 0 < k → iteratedDeriv k N 0 = iteratedDeriv k M 0 := fun k hk =>
    iteratedDeriv_add_const_pos M σ hk
  set g0 := iteratedDeriv 0 G 0 / (Nat.factorial 0 : ℂ)
  set g1 := iteratedDeriv 1 G 0 / (Nat.factorial 1 : ℂ)
  set g2 := iteratedDeriv 2 G 0 / (Nat.factorial 2 : ℂ)
  set g3 := iteratedDeriv 3 G 0 / (Nat.factorial 3 : ℂ)
  set g4 := iteratedDeriv 4 G 0 / (Nat.factorial 4 : ℂ)
  set m1 := iteratedDeriv 1 M 0 / (Nat.factorial 1 : ℂ)
  set m2 := iteratedDeriv 2 M 0 / (Nat.factorial 2 : ℂ)
  set m3 := iteratedDeriv 3 M 0 / (Nat.factorial 3 : ℂ)
  set m4 := iteratedDeriv 4 M 0 / (Nat.factorial 4 : ℂ)
  set m5 := iteratedDeriv 5 M 0 / (Nat.factorial 5 : ℂ)
  have hm1 : m1 = g0 * σ := by
    have h := taylor_z_mul hGNd hidM 0
    rw [taylor_mul hGd hNd 0] at h
    simpa [m1, g0, hN0] using h
  have hm2 : m2 = g1 * σ + g0 * m1 := by
    have h := taylor_z_mul hGNd hidM 1
    rw [taylor_mul hGd hNd 1, Finset.sum_range_succ, Finset.sum_range_one] at h
    simpa [m2, m1, g0, g1, hN0, hNpos 1 one_pos, add_comm] using h
  have hm3 : m3 = g2 * σ + g1 * m1 + g0 * m2 := by
    have h := taylor_z_mul hGNd hidM 2
    rw [taylor_mul hGd hNd 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_self, show 2 - 1 = 1 by rfl, Nat.sub_zero, iteratedDeriv_zero, hN0,
      hNpos 1 one_pos, hNpos 2 two_pos, Nat.factorial_zero, Nat.cast_one, div_one] at h
    change m3 = _ at h
    dsimp only [g0, g1, g2, m1, m2] at h ⊢
    rw [h]; simp only [iteratedDeriv_zero]; ring
  have hm4 : m4 = g3 * σ + g2 * m1 + g1 * m2 + g0 * m3 := by
    have h := taylor_z_mul hGNd hidM 3
    rw [taylor_mul hGd hNd 3, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_self, show 3 - 2 = 1 by rfl, show 3 - 1 = 2 by rfl, Nat.sub_zero,
      iteratedDeriv_zero, hN0, hNpos 1 one_pos, hNpos 2 two_pos, hNpos 3 (by omega),
      Nat.factorial_zero, Nat.cast_one, div_one] at h
    change m4 = _ at h
    dsimp only [g0, g1, g2, g3, m1, m2, m3] at h ⊢
    rw [h]; simp only [iteratedDeriv_zero]; ring
  have hm5 : m5 = g4 * σ + g3 * m1 + g2 * m2 + g1 * m3 + g0 * m4 := by
    have h := taylor_z_mul hGNd hidM 4
    rw [taylor_mul hGd hNd 4, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_self, show 4 - 3 = 1 by rfl, show 4 - 2 = 2 by rfl, show 4 - 1 = 3 by rfl,
      Nat.sub_zero, iteratedDeriv_zero, hN0, hNpos 1 one_pos, hNpos 2 two_pos,
      hNpos 3 (by omega), hNpos 4 (by omega), Nat.factorial_zero, Nat.cast_one, div_one] at h
    change m5 = _ at h
    dsimp only [g0, g1, g2, g3, g4, m1, m2, m3, m4] at h ⊢
    rw [h]; simp only [iteratedDeriv_zero]; ring
  have hgexp : Set.EqOn g (fun z => Complex.exp (L z)) (ball (0 : ℂ) 1) := fun z hz => hexp z hz
  have hM1d : DifferentiableOn ℂ (deriv M) (ball 0 1) := hMd.deriv isOpen_ball
  have hg' : Set.EqOn (deriv g) (fun z => g z * deriv M z) (ball (0 : ℂ) 1) := by
    intro z hz
    have hL' : deriv L z = deriv M z := (deriv_sub_const a).symm
    have hdg := ((hL z hz).cexp).deriv
    have hdg2 : deriv g z = deriv (fun w => Complex.exp (L w)) z :=
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball 0 1, isOpen_ball.mem_nhds hz, hgexp⟩).deriv_eq
    rw [hdg2, hdg, ← hexp z hz, ← (hL z hz).deriv, hL']
  have hshift : ∀ k : ℕ, iteratedDeriv (k + 1) g 0 = iteratedDeriv k (deriv g) 0 := fun _ => by
    rw [iteratedDeriv_succ']
  have hMshift : ∀ k : ℕ, iteratedDeriv (k + 1) M 0 = iteratedDeriv k (deriv M) 0 := fun _ => by
    rw [iteratedDeriv_succ']
  set a0 := iteratedDeriv 0 g 0 / (Nat.factorial 0 : ℂ)
  set a1 := iteratedDeriv 1 g 0 / (Nat.factorial 1 : ℂ)
  set a2 := iteratedDeriv 2 g 0 / (Nat.factorial 2 : ℂ)
  set a3 := iteratedDeriv 3 g 0 / (Nat.factorial 3 : ℂ)
  set a4 := iteratedDeriv 4 g 0 / (Nat.factorial 4 : ℂ)
  set a5 := iteratedDeriv 5 g 0 / (Nat.factorial 5 : ℂ)
  have ha_rec : ∀ k : ℕ,
      ((k + 1 : ℕ) : ℂ) * (iteratedDeriv (k + 1) g 0 / ((k + 1).factorial : ℂ)) =
        ∑ i ∈ Finset.range (k + 1),
          (iteratedDeriv i g 0 / (i.factorial : ℂ)) *
            (((k - i + 1 : ℕ) : ℂ) *
              (iteratedDeriv (k - i + 1) M 0 / ((k - i + 1).factorial : ℂ))) := by
    intro k
    have hfac : ((k + 1 : ℕ) : ℂ) * (iteratedDeriv (k + 1) g 0 / ((k + 1).factorial : ℂ)) =
        iteratedDeriv k (deriv g) 0 / (k.factorial : ℂ) := by
      rw [hshift k, Nat.factorial_succ, Nat.cast_mul]
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hfk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      field_simp [hk1, hfk]
    rw [hfac, eqOn_iteratedDeriv hg' k, taylor_mul hg hM1d k]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← hMshift (k - i), Nat.factorial_succ, Nat.cast_mul]
    have h1' : ((k - i + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k - i)
    have h2' : ((k - i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - i)
    field_simp [h1', h2']
  have ha1 : a1 = a0 * m1 := by
    have h := ha_rec 0
    rw [Finset.sum_range_one] at h
    simpa [a1, a0, m1] using h
  have ha2 : 2 * a2 = a0 * (2 * m2) + a1 * m1 := by
    have h := ha_rec 1
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    simpa [a2, a1, a0, m2, m1] using h
  have ha3 : 3 * a3 = a0 * (3 * m3) + a1 * (2 * m2) + a2 * m1 := by
    have h := ha_rec 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simpa [a3, a2, a1, a0, m3, m2, m1] using h
  have ha4 : 4 * a4 = a0 * (4 * m4) + a1 * (3 * m3) + a2 * (2 * m2) + a3 * m1 := by
    have h := ha_rec 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at h
    simpa [a4, a3, a2, a1, a0, m4, m3, m2, m1] using h
  have ha5 : 5 * a5 = a0 * (5 * m5) + a1 * (4 * m4) + a2 * (3 * m3) + a3 * (2 * m2) + a4 * m1 := by
    have h := ha_rec 4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h
    simpa [a5, a4, a3, a2, a1, a0, m5, m4, m3, m2, m1] using h
  set t : ℝ := -a.re
  have ht0 : 0 < t := by dsimp [t]; linarith
  have hσt : σ = ((-2 * t : ℝ) : ℂ) := by
    have h1' : σ = ((2 * a.re : ℝ) : ℂ) := Complex.add_conj a
    rw [h1']; dsimp [t]; push_cast; ring
  have ha0_eq : a0 = g 0 := by simp [a0]
  have ha5_eq : a5 = g 0 * ((-2 * t : ℝ) : ℂ) *
      (g4 +
        ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
        ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
        ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
        ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5) := by
    have hpoly : 5 * a5 = 5 * (a0 * σ *
        (g4 +
          (2 + σ) * (g0 * g3 + g1 * g2) +
          (3 + 3 * σ + σ ^ 2 / 2) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
          (4 + 6 * σ + 2 * σ ^ 2 + σ ^ 3 / 6) * (g0 ^ 3 * g1) +
          (1 + 2 * σ + σ ^ 2 + σ ^ 3 / 6 + σ ^ 4 / 120) * g0 ^ 5)) := by
      have ha2' : a2 = a0 * m2 + a1 * m1 / 2 := by linear_combination ha2 / 2
      have ha3' : a3 = a0 * m3 + a1 * (2 * m2) / 3 + a2 * m1 / 3 := by linear_combination ha3 / 3
      have ha4' : a4 = a0 * m4 + a1 * (3 * m3) / 4 + a2 * (2 * m2) / 4 + a3 * m1 / 4 := by
        linear_combination ha4 / 4
      rw [ha5, ha4', ha3', ha2', ha1, hm5, hm4, hm3, hm2, hm1]
      ring
    have h5 : a5 = a0 * σ *
        (g4 +
          (2 + σ) * (g0 * g3 + g1 * g2) +
          (3 + 3 * σ + σ ^ 2 / 2) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
          (4 + 6 * σ + 2 * σ ^ 2 + σ ^ 3 / 6) * (g0 ^ 3 * g1) +
          (1 + 2 * σ + σ ^ 2 + σ ^ 3 / 6 + σ ^ 4 / 120) * g0 ^ 5) := by
      linear_combination hpoly / 5
    rw [h5, ha0_eq, hσt]
    push_cast
    ring
  have hS_rad : ∀ r : ℝ, 0 < r → r < 1 →
      t * ‖(r : ℂ) * g4 +
        ((2 * (1 - t) : ℝ) : ℂ) * (((r : ℂ) * g0) * ((r : ℂ) * g3) + ((r : ℂ) * g1) * ((r : ℂ) * g2)) +
        ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (((r : ℂ) * g0) ^ 2 * ((r : ℂ) * g2) + ((r : ℂ) * g0) * ((r : ℂ) * g1) ^ 2) +
        ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (((r : ℂ) * g0) ^ 3 * ((r : ℂ) * g1)) +
        ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * ((r : ℂ) * g0) ^ 5‖ ≤
      Real.exp (t - 1) := by
    intro r hr0 hr1
    set H0 : ℂ → ℂ := fun z => (r : ℂ) * G z
    have hH0d : DifferentiableOn ℂ H0 (ball 0 1) := hGd.const_mul (r : ℂ)
    have hH0b : ∀ z ∈ ball (0 : ℂ) 1, ‖H0 z‖ ≤ r := by
      intro z hz
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [hGb z hz, norm_nonneg (G z)]
    have hscale : ∀ k : ℕ, iteratedDeriv k H0 0 / (k.factorial : ℂ) =
        (r : ℂ) * (iteratedDeriv k G 0 / (k.factorial : ℂ)) := by
      intro k
      dsimp [H0]
      rw [iteratedDeriv_const_mul_field (r : ℂ) G]
      ring
    have h4 := schur_four_bound h1 h2 t r ht0 hr0 hr1 H0 hH0d hH0b (r * (G 0).re)
      (mul_nonneg hr0.le hG0_nonneg) (by dsimp [H0]; rw [hG0_eq]; simp)
    dsimp only at h4
    rw [hscale 0, hscale 1, hscale 2, hscale 3, hscale 4] at h4
    exact h4
  have hS_lim := lim_one
    (fun r : ℝ => t * ‖(r : ℂ) * g4 +
        ((2 * (1 - t) : ℝ) : ℂ) * (((r : ℂ) * g0) * ((r : ℂ) * g3) + ((r : ℂ) * g1) * ((r : ℂ) * g2)) +
        ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (((r : ℂ) * g0) ^ 2 * ((r : ℂ) * g2) + ((r : ℂ) * g0) * ((r : ℂ) * g1) ^ 2) +
        ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (((r : ℂ) * g0) ^ 3 * ((r : ℂ) * g1)) +
        ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * ((r : ℂ) * g0) ^ 5‖)
    (fun _ : ℝ => Real.exp (t - 1))
    (by fun_prop) (by fun_prop) hS_rad
  simp only [Complex.ofReal_one, one_mul] at hS_lim
  have hg0e : ‖g 0‖ = Real.exp (-t) := by dsimp [t]; rw [neg_neg, hare, Real.exp_log hpos]
  change ‖a5‖ ≤ 2 / Real.exp 1
  rw [ha5_eq, norm_mul, norm_mul, hg0e, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (by linarith : -2 * t < 0)]
  have hexp_id : Real.exp (-t) * Real.exp (t - 1) = 1 / Real.exp 1 := by
    rw [← Real.exp_add, show -t + (t - 1) = -1 by ring, Real.exp_neg, one_div]
  calc Real.exp (-t) * -(-2 * t) * ‖g4 +
          ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
          ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
          ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
          ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5‖
      = 2 * Real.exp (-t) * (t * ‖g4 +
          ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
          ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
          ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
          ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5‖) := by ring
    _ ≤ 2 * Real.exp (-t) * Real.exp (t - 1) := by gcongr
    _ = 2 / Real.exp 1 := by rw [mul_assoc, hexp_id]; ring

private lemma iteratedDeriv_comp_mul (n : ℕ) (u : ℂ) (hu : ‖u‖ = 1) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    ∀ z ∈ ball (0 : ℂ) 1, iteratedDeriv n (fun w => f (u * w)) z = u ^ n * iteratedDeriv n f (u * z) := by
  induction n generalizing f with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    have hmap : Set.MapsTo (fun w : ℂ => u * w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      intro w hw
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, hu, one_mul]; exact hw
    have hderiv_eq : Set.EqOn (deriv (fun w => f (u * w))) (fun w => u * deriv f (u * w)) (ball (0 : ℂ) 1) := by
      intro w hw
      have hfat : DifferentiableAt ℂ f (u * w) :=
        (hf (u * w) (hmap hw)).differentiableAt (isOpen_ball.mem_nhds (hmap hw))
      have hmul : HasDerivAt (fun t : ℂ => u * t) u w := by
        simpa using (hasDerivAt_id w).const_mul u
      have h1' : HasDerivAt (fun t => f (u * t)) (deriv f (u * w) * u) w :=
        hfat.hasDerivAt.comp w hmul
      rw [h1'.deriv]; ring
    have hev : deriv (fun w => f (u * w)) =ᶠ[nhds z] (fun w => u * deriv f (u * w)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1, isOpen_ball.mem_nhds hz, hderiv_eq⟩
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq k,
      iteratedDeriv_const_mul_field u (fun w => deriv f (u * w)),
      ih (deriv f) (hf.deriv isOpen_ball) z hz, iteratedDeriv_succ', pow_succ]
    ring

/-- Remove the real-nonnegative `G 0` assumption by rotating the argument `z ↦ u * z`. -/
private lemma krzyz_five_strict (h1 : H1) (h2 : H2) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ ‖g z‖ ≤ 1) (h0 : ‖g 0‖ < 1) :
    ‖iteratedDeriv 5 g 0 / (Nat.factorial 5 : ℂ)‖ ≤ 2 / Real.exp 1 := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hD : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := isOpen_ball.mem_nhds m0
  obtain ⟨L0, hL00, hL0d, _⟩ := holo_log g hg (fun z hz => (hb z hz).1)
  set F0 : ℂ → ℂ := fun z => (L0 z - L0 0) / (L0 z + starRingEnd ℂ (L0 0))
  set w0 : ℂ := dslope F0 0 0
  set u : ℂ := if w0 = 0 then 1 else starRingEnd ℂ w0 / (‖w0‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    split_ifs with hw
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr hw), div_self (norm_pos_iff.mpr hw).ne']
  set g_rot : ℂ → ℂ := fun z => g (u * z)
  have hmap_u : Set.MapsTo (fun z : ℂ => u * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, hu_norm, one_mul]; exact hz
  have hgd : DifferentiableOn ℂ g_rot (ball 0 1) :=
    hg.comp ((differentiableOn_const u).mul differentiableOn_id) hmap_u
  have hgb : ∀ z ∈ ball (0 : ℂ) 1, g_rot z ≠ 0 ∧ ‖g_rot z‖ ≤ 1 :=
    fun z hz => hb (u * z) (hmap_u hz)
  have hg0 : ‖g_rot 0‖ < 1 := by simpa [g_rot] using h0
  have hrot_real : ∀ L : ℂ → ℂ, L 0 = Complex.log (g_rot 0) →
      (∀ z ∈ ball (0 : ℂ) 1, HasDerivAt L (deriv g_rot z / g_rot z) z) →
      (dslope (fun z => (L z - L 0) / (L z + starRingEnd ℂ (L 0))) 0 0).im = 0 ∧
      0 ≤ (dslope (fun z => (L z - L 0) / (L z + starRingEnd ℂ (L 0))) 0 0).re := by
    intro L hL0 hLd
    have hL_eq : ∀ z ∈ ball (0 : ℂ) 1, L z = L0 (u * z) := by
      have hdiff : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun w => L w - L0 (u * w)) 0 z := by
        intro z hz
        have hcomp : HasDerivAt (fun w => L0 (u * w)) ((deriv g (u * z) / g (u * z)) * u) z := by
          have h1' := hL0d (u * z) (hmap_u hz)
          have h2' : HasDerivAt (fun w : ℂ => u * w) u z := by
            simpa using (hasDerivAt_id z).const_mul u
          exact h1'.comp z h2'
        have hdg_rot : deriv g_rot z = u * deriv g (u * z) := by
          have hg_at : DifferentiableAt ℂ g (u * z) :=
            (hg (u * z) (hmap_u hz)).differentiableAt (isOpen_ball.mem_nhds (hmap_u hz))
          have hmul : HasDerivAt (fun w : ℂ => u * w) u z := by
            simpa using (hasDerivAt_id z).const_mul u
          have h1' : HasDerivAt g_rot (deriv g (u * z) * u) z :=
            hg_at.hasDerivAt.comp z hmul
          rw [h1'.deriv]; ring
        have hsub := (hLd z hz).sub hcomp
        exact hsub.congr_deriv (by rw [hdg_rot]; dsimp only [g_rot]; ring)
      intro z hz
      have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        (fun w hw => (hdiff w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => (hdiff w hw).deriv) hz m0
      simp only [mul_zero] at this
      have h0eq : L 0 = L0 0 := by rw [hL0, hL00]; simp [g_rot]
      linear_combination this + h0eq
    set F_rot : ℂ → ℂ := fun z => (L z - L 0) / (L z + starRingEnd ℂ (L 0))
    have hF_eq : Set.EqOn F_rot (fun z => F0 (u * z)) (ball (0 : ℂ) 1) := by
      intro z hz
      dsimp only [F_rot, F0]
      rw [hL_eq z hz, hL_eq 0 m0, mul_zero]
    have hd_rot : dslope F_rot 0 0 = u * w0 := by
      rw [dslope_same, (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball 0 1, hD, hF_eq⟩).deriv_eq]
      have hF0d : DifferentiableAt ℂ F0 0 := by
        have hden0 : L0 0 + starRingEnd ℂ (L0 0) ≠ 0 := by
          have ha0 : (L0 0).re < 0 := by
            rw [hL00, Complex.log_re]
            exact Real.log_neg (norm_pos_iff.mpr (hb 0 m0).1) h0
          intro h
          have := congrArg Complex.re h
          simp at this
          linarith
        exact (((hL0d 0 m0).sub_const (L0 0)).div ((hL0d 0 m0).add_const _) hden0).differentiableAt
      have hu0 : HasDerivAt (fun z : ℂ => u * z) u (0 : ℂ) := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul u
      have hF0d' : HasDerivAt F0 (deriv F0 0) (u * 0) := by simpa using hF0d.hasDerivAt
      have hcomp : HasDerivAt (fun z => F0 (u * z)) (deriv F0 0 * u) (0 : ℂ) :=
        hF0d'.comp (0 : ℂ) hu0
      rw [hcomp.deriv, ← dslope_same]
      dsimp [w0]; ring
    rw [hd_rot]
    dsimp [u]
    split_ifs with hw
    · simp [hw]
    · have hmul : starRingEnd ℂ w0 / (‖w0‖ : ℂ) * w0 = (‖w0‖ : ℂ) := by
        rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff (by exact_mod_cast (norm_pos_iff.mpr hw).ne')]
        ring
      rw [hmul]
      exact ⟨by simp, norm_nonneg w0⟩
  have hmain := krzyz_five_strict_rot h1 h2 g_rot hgd hgb hg0 hrot_real
  have hder : iteratedDeriv 5 g_rot 0 = u ^ 5 * iteratedDeriv 5 g 0 := by
    have := iteratedDeriv_comp_mul 5 u hu_norm g hg 0 m0
    simpa [g_rot] using this
  rw [hder, mul_div_assoc, norm_mul, norm_pow, hu_norm, one_pow, one_mul] at hmain
  exact hmain

end Helpers

theorem main : H1 → H2 → OMA.R_mo_297054_R1_H1_R1.H2 := by
  intro h1 h2 f hf hb
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have key : ∀ r : ℝ, 0 < r → r < 1 →
      r * ‖iteratedDeriv 5 f 0 / (Nat.factorial 5 : ℂ)‖ ≤ 2 / Real.exp 1 := by
    intro r hr0 hr1
    set g : ℂ → ℂ := fun z => (r : ℂ) * f z
    have hgd : DifferentiableOn ℂ g (ball 0 1) := hf.const_mul _
    have hgb : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ ‖g z‖ ≤ 1 := by
      intro z hz
      refine ⟨mul_ne_zero (by exact_mod_cast hr0.ne') (hb z hz).1, ?_⟩
      dsimp [g]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [(hb z hz).2, norm_nonneg (f z)]
    have hg0 : ‖g 0‖ < 1 := by
      dsimp [g]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [(hb 0 m0).2, norm_nonneg (f 0)]
    have hder : iteratedDeriv 5 g 0 = (r : ℂ) * iteratedDeriv 5 f 0 :=
      iteratedDeriv_const_mul_field (r : ℂ) f
    have h := krzyz_five_strict h1 h2 g hgd hgb hg0
    rw [hder, mul_div_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at h
    exact h
  have hlim := lim_one (fun r => r * ‖iteratedDeriv 5 f 0 / (Nat.factorial 5 : ℂ)‖)
    (fun _ => 2 / Real.exp 1) (by fun_prop) (by fun_prop) key
  simpa using hlim

end OMA.R_mo_297054_R1_H1_R1_H2_R1
