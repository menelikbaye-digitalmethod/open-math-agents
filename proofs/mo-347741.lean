import OMAStatements.S_mo_347741

section
/-
The certified critical-line zero in (14.13, 14.14) is adapted from
https://github.com/teal-sea/zeta-lab/tree/91848c0c0c387179a54784e3c3b7d4252414bb43/hunts/hardy_first_zero.
Its supporting modules are combined here for the challenge's single-file checker.
The final minimum-height argument follows the reduction in open-math-agents PR 2872.

MIT License

Copyright (c) 2026 Thomas Lince

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
section

open Complex
open scoped ComplexConjugate

/--
Hardy's Z function.

Defined using the completed Riemann zeta function `Λ(s)` to avoid
needing a continuous branch of `log Γ` along the critical line.
Since `Λ(1/2 + it)` is real, we divide by the positive real factor
`π^(-1/4) * ‖Γ(1/4 + I*t/2)‖` to obtain `Z(t)`.

Note: The goal is to eventually type this as `ℝ → ℝ` if preferred by Mathlib,
but here we start with the definition over `ℂ` or returning `ℂ` for easier
algebra before extracting the real part or proving it's real.
-/
noncomputable def hardyZ (t : ℝ) : ℂ :=
  completedRiemannZeta (1/2 + t * I) /
    ( (Real.pi : ℂ) ^ (-(1/4 : ℝ) : ℂ) * ‖Gamma (1/4 + t / 2 * I)‖ )

lemma Gammaℝ_conj (s : ℂ) : conj (Gammaℝ s) = Gammaℝ (conj s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Gamma_conj]
  have hpi : (↑Real.pi : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_pos.ne
  have h1 := (cpow_conj (↑Real.pi) (-s/2) hpi).symm
  rw [conj_ofReal] at h1
  rw [h1]
  congr 1
  · congr 1
    rw [map_div₀, map_neg]
    congr 2
    exact map_ofNat (starRingEnd ℂ) 2
  · congr 1
    rw [map_div₀]
    congr 1
    exact map_ofNat (starRingEnd ℂ) 2

lemma completedRiemannZeta_conj_half (t : ℝ) :
    conj (completedRiemannZeta (1/2 + t * I)) = completedRiemannZeta (1/2 - t * I) := by
  let s : ℂ := 1/2 + t * I
  have hs_re : 0 < s.re := by
    dsimp [s]; simp
  have hcs_re : 0 < (conj s).re := by
    rw [conj_re]; exact hs_re
  have H1 : completedRiemannZeta s = riemannZeta s * Gammaℝ s := by
    have h_s_ne_zero : s ≠ 0 := by
      intro h
      have : s.re = 0 := by rw [h, zero_re]
      linarith
    rw [riemannZeta_def_of_ne_zero h_s_ne_zero]
    exact (div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hs_re)).symm
  have H2 : completedRiemannZeta (conj s) = riemannZeta (conj s) * Gammaℝ (conj s) := by
    have h_s_ne_zero : conj s ≠ 0 := by
      intro h
      have : (conj s).re = 0 := by rw [h, zero_re]
      linarith
    rw [riemannZeta_def_of_ne_zero h_s_ne_zero]
    exact (div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hcs_re)).symm
  have h_conj_s : conj (1/2 + (t:ℂ) * I) = 1/2 - t * I := by
    apply Complex.ext <;> simp
  rw [← h_conj_s]
  change conj (completedRiemannZeta s) = completedRiemannZeta (conj s)
  rw [H1, H2, map_mul, ← riemannZeta_conj, Gammaℝ_conj]

/-- `Z t` is strictly real. -/
lemma hardyZ_is_real (t : ℝ) : ∃ (r : ℝ), hardyZ t = r := by
  use (hardyZ t).re
  symm
  apply conj_eq_iff_re.mp
  dsimp [hardyZ]
  rw [map_div₀, completedRiemannZeta_conj_half]
  congr 1
  · have h_symm : 1/2 - (t:ℂ) * I = 1 - (1/2 + (t:ℂ) * I) := by ring
    rw [h_symm, completedRiemannZeta_one_sub]
  · rw [map_mul]
    congr 1
    · have hpi : (↑Real.pi : ℂ).arg ≠ Real.pi := by
        rw [arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne
      have h1 := (cpow_conj (↑Real.pi) (-(1/4:ℝ)) hpi).symm
      rw [conj_ofReal, map_neg, conj_ofReal] at h1
      exact h1
    · exact conj_ofReal _

/-- The absolute value of `Z t` is exactly the absolute value of `ζ(1/2 + it)`. -/
lemma abs_hardyZ_eq_abs_zeta (t : ℝ) : ‖hardyZ t‖ = ‖riemannZeta (1/2 + t * I)‖ := by
  dsimp [hardyZ]
  rw [norm_div]
  let s : ℂ := 1/2 + t * I
  have hs_re : 0 < s.re := by
    dsimp [s]
    norm_num
  have h_s_ne_zero : s ≠ 0 := by
    intro h
    have h_re : s.re = 0 := by rw [h, zero_re]
    dsimp [s] at h_re
    norm_num at h_re
  have H1 : completedRiemannZeta s = riemannZeta s * Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero h_s_ne_zero]
    exact (div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hs_re)).symm
  rw [H1, norm_mul]
  have H3 : ‖(↑Real.pi : ℂ) ^ (-(1/4 : ℝ) : ℂ) * (‖Gamma (1/4 + ↑t / 2 * I)‖ : ℂ)‖ = ‖Gammaℝ s‖ := by
    rw [Gammaℝ_def, norm_mul, norm_mul]
    congr 1
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      congr 1
      have H_re : (-(1/4 : ℝ) : ℂ).re = (-s/2).re := by
        dsimp [s]; simp; norm_num
      exact H_re
    · rw [Complex.norm_of_nonneg (norm_nonneg _)]
      congr 1
      have H_eq : 1/4 + (t:ℂ) / 2 * I = s / 2 := by
        dsimp [s]; apply Complex.ext <;> simp <;> ring
      rw [H_eq]
  rw [H3, mul_div_cancel_right₀]
  rw [norm_ne_zero_iff]
  exact Gammaℝ_ne_zero_of_re_pos hs_re

/-- `Z t` is zero if and only if `ζ(1/2 + it)` is zero. -/
lemma hardyZ_zero_iff (t : ℝ) : hardyZ t = 0 ↔ riemannZeta (1/2 + t * I) = 0 := by
  have h1 : hardyZ t = 0 ↔ ‖hardyZ t‖ = 0 := norm_eq_zero.symm
  have h2 : riemannZeta (1/2 + (t:ℂ) * I) = 0 ↔ ‖riemannZeta (1/2 + (t:ℂ) * I)‖ = 0 := norm_eq_zero.symm
  rw [h1, h2, abs_hardyZ_eq_abs_zeta]

/-- `Z t` is continuous. -/
lemma continuous_hardyZ : Continuous hardyZ := by
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold hardyZ
  apply ContinuousAt.div
  · let f (t : ℝ) : ℂ := 1/2 + (t : ℂ) * I
    have h1 : ContinuousAt f x := by
      have h_cont : Continuous f := by
        refine continuous_const.add ?_
        refine Continuous.mul continuous_ofReal continuous_const
      exact h_cont.continuousAt
    have hs0 : f x ≠ 0 := by
      intro h; have h_re : (f x).re = 0 := by rw [h, zero_re]
      dsimp [f] at h_re; norm_num at h_re
    have hs1 : f x ≠ 1 := by
      intro h; have h_re : (f x).re = 1 := by rw [h, one_re]
      dsimp [f] at h_re; norm_num at h_re
    exact (differentiableAt_completedZeta hs0 hs1).continuousAt.comp h1
  · have H_const : ContinuousAt (fun (t : ℝ) => (↑Real.pi : ℂ) ^ (-(1 / 4 : ℝ) : ℂ)) x := continuousAt_const
    let f (t : ℝ) : ℂ := 1 / 4 + (t : ℂ) / 2 * I
    have H_arg : ContinuousAt f x := by
      have h_cont : Continuous f := by
        refine continuous_const.add ?_
        refine Continuous.mul ?_ continuous_const
        refine Continuous.div continuous_ofReal continuous_const ?_
        intro _; exact two_ne_zero
      exact h_cont.continuousAt
    have H_gamma : ContinuousAt (fun (t : ℝ) => (‖Gamma (f t)‖ : ℂ)) x := by
      have hc1 : ContinuousAt Gamma (f x) := by
        apply continuousAt_Gamma
        intro m h_eq
        have h_re : (f x).re = (-m : ℂ).re := by rw [h_eq]
        dsimp [f] at h_re; simp at h_re
        have hm : (m : ℝ) ≥ 0 := Nat.cast_nonneg m
        linarith
      exact continuous_ofReal.continuousAt.comp (continuous_norm.continuousAt.comp (hc1.comp H_arg))
    exact H_const.mul H_gamma
  · intro h
    let f (t : ℝ) : ℂ := 1 / 4 + (t : ℂ) / 2 * I
    have h_mul : (↑Real.pi : ℂ) ^ (-(1 / 4 : ℝ) : ℂ) * (‖Gamma (f x)‖ : ℂ) = 0 := h
    rw [mul_eq_zero] at h_mul
    cases h_mul with
    | inl h_pi =>
      have H_pi_ne : (↑Real.pi : ℂ) ^ (-(1 / 4 : ℝ) : ℂ) ≠ 0 := by
        intro h_eq
        have h_norm : ‖(↑Real.pi : ℂ) ^ (-(1 / 4 : ℝ) : ℂ)‖ = 0 := by rw [h_eq, norm_zero]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos] at h_norm
        have h_re : (-(1 / 4 : ℝ) : ℂ).re = -1 / 4 := by norm_num
        rw [h_re] at h_norm
        have h_pos : (Real.pi : ℝ) ^ (-1/4 : ℝ) > 0 := Real.rpow_pos_of_pos Real.pi_pos _
        linarith
      exact H_pi_ne h_pi
    | inr h_gamma =>
      have H_g_norm_zero : ‖Gamma (f x)‖ = 0 := by
        exact (Complex.ofReal_eq_zero).mp h_gamma
      rw [norm_eq_zero] at H_g_norm_zero
      have H_g_ne_zero : Gamma (f x) ≠ 0 := by
        apply Gamma_ne_zero
        intro m h_eq
        have h_re : (f x).re = (-m : ℂ).re := by rw [h_eq]
        dsimp [f] at h_re; simp at h_re
        have hm : (m : ℝ) ≥ 0 := Nat.cast_nonneg m
        linarith
      exact H_g_ne_zero H_g_norm_zero

/-!
### The real-valued Z

`hardyZ_is_real` proves every value of `hardyZ` equals some real number, but
`hardyZ` itself is still typed `ℝ → ℂ`: the docstring at the top of this file
flagged that as provisional (“the goal is to eventually type this as
`ℝ → ℝ`”). This section meets that goal, purely additively: `hardyZReal` and
everything below are *derived* from the five lemmas above via the coercion
`ℝ → ℂ`, without editing a single one of them, so nothing already
kernel-checked is put at risk by this section existing.
-/

/-- Hardy's Z, retyped `ℝ → ℝ` now that `hardyZ_is_real` is proved. -/
noncomputable def hardyZReal (t : ℝ) : ℝ := (hardyZ t).re

/-- `hardyZReal` and `hardyZ` agree under the standard `ℝ → ℂ` coercion. -/
lemma hardyZReal_eq_hardyZ (t : ℝ) : (hardyZReal t : ℂ) = hardyZ t := by
  obtain ⟨r, hr⟩ := hardyZ_is_real t
  unfold hardyZReal
  rw [hr, Complex.ofReal_re]

/-- `hardyZReal t = 0` iff `ζ(1/2 + it) = 0`. -/
lemma hardyZReal_zero_iff (t : ℝ) :
    hardyZReal t = 0 ↔ riemannZeta (1/2 + t * I) = 0 := by
  rw [← hardyZ_zero_iff t, ← hardyZReal_eq_hardyZ t, Complex.ofReal_eq_zero]

/-- `hardyZReal` is continuous. -/
lemma continuous_hardyZReal : Continuous hardyZReal :=
  Complex.continuous_re.comp continuous_hardyZ

end

section

/-!
# The sign test behind the first zero (hunt `hardy_first_zero`)

The reduction this hunt's Lean plan rests on, kernel-checked: a zero of `ζ` on
the critical line between `a` and `b` follows from two inequalities, and neither
of them asks for the value of the Riemann-Siegel phase.

* `hX`: `Re (ζ(1/2 + ia) · conj ζ(1/2 + ib)) < 0`, a statement about two values
  of `ζ` that an Euler-Maclaurin enclosure can decide;
* `hG`: `0 < Re (Γℝ(1/2 + ia) · conj Γℝ(1/2 + ib))`, which says only that the
  phase of `Γℝ` turns by less than a quarter turn between `a` and `b`.

Why that suffices: `hardyZ t = Λ(1/2 + it) / d(t)` with `d(t) > 0`
(`ZetaLean/HardyZ.lean`), and `Λ = ζ · Γℝ` off the poles, so
`Z(a) Z(b) d(a) d(b) = X G` with `X` and `G` the two products above. The left
side is real, so multiplying by `conj X` and taking real parts gives
`Z(a) Z(b) d(a) d(b) Re X = ‖X‖² Re G > 0`, hence `Z(a) Z(b) < 0`, and the
intermediate value theorem on the continuous real `hardyZReal` finishes.

Nothing here is numerical. The two hypotheses are the open work: `hX` needs an
evaluation of `ζ` with a proved error bound, `hG` a crude bound on the phase
of `Γ` (`RESULTS.md`, routes E and P).
-/

open Complex
open scoped ComplexConjugate

namespace HardyFirstZero

/-- The critical-line point `1/2 + it`. -/
noncomputable abbrev sOf (t : ℝ) : ℂ := 1 / 2 + t * I

lemma sOf_re (t : ℝ) : (sOf t).re = 1 / 2 := by simp [sOf]

lemma sOf_ne_zero (t : ℝ) : sOf t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [sOf_re, Complex.zero_re] at this
  norm_num at this

/-- `Λ(1/2 + it) = ζ(1/2 + it) · Γℝ(1/2 + it)`. -/
lemma completed_eq (t : ℝ) :
    completedRiemannZeta (sOf t) = riemannZeta (sOf t) * Gammaℝ (sOf t) := by
  have hre : 0 < (sOf t).re := by rw [sOf_re]; norm_num
  rw [riemannZeta_def_of_ne_zero (sOf_ne_zero t)]
  exact (div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hre)).symm

/-- The positive real denominator of `hardyZ`. -/
noncomputable def den (t : ℝ) : ℝ := Real.pi ^ (-(1 / 4 : ℝ)) * ‖Gamma (1 / 4 + t / 2 * I)‖

lemma den_pos (t : ℝ) : 0 < den t := by
  unfold den
  refine mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (norm_pos_iff.mpr ?_)
  apply Gamma_ne_zero_of_re_pos
  simp

lemma hardyZ_eq (t : ℝ) : hardyZ t = completedRiemannZeta (sOf t) / ((den t : ℝ) : ℂ) := by
  unfold hardyZ den sOf
  congr 1
  rw [Complex.ofReal_mul, Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_neg]

/-- `Z(a) Z(b) d(a) d(b) = (ζ_a conj ζ_b) (Γℝ_a conj Γℝ_b)`, as complex numbers. -/
lemma hardyZReal_mul (a b : ℝ) :
    ((hardyZReal a * hardyZReal b : ℝ) : ℂ) * ((den a * den b : ℝ) : ℂ)
      = (riemannZeta (sOf a) * conj (riemannZeta (sOf b)))
        * (Gammaℝ (sOf a) * conj (Gammaℝ (sOf b))) := by
  have hb : ((hardyZReal b : ℝ) : ℂ) = conj (hardyZ b) := by
    rw [← hardyZReal_eq_hardyZ b, Complex.conj_ofReal]
  have hda : ((den a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (den_pos a).ne'
  have hdb : ((den b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (den_pos b).ne'
  rw [Complex.ofReal_mul, Complex.ofReal_mul, hb, hardyZReal_eq_hardyZ a, hardyZ_eq a,
    hardyZ_eq b, map_div₀, Complex.conj_ofReal, completed_eq a, completed_eq b, map_mul]
  field_simp

/-- The algebraic core: a real `P` with `P d = X G`, `d > 0`, `Re X < 0` and
`Re G > 0` is negative. -/
lemma neg_of_mul_eq {P d : ℝ} {X G : ℂ} (hd : 0 < d) (h : (P : ℂ) * (d : ℂ) = X * G)
    (hX : X.re < 0) (hG : 0 < G.re) : P < 0 := by
  have h2 : (P : ℂ) * (d : ℂ) * conj X = ((‖X‖ ^ 2 : ℝ) : ℂ) * G := by
    rw [h, Complex.ofReal_pow, ← Complex.mul_conj']
    ring
  have h3 := congrArg Complex.re h2
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, zero_mul, mul_zero, add_zero, sub_zero] at h3
  have hX0 : X ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hX
    exact lt_irrefl 0 hX
  have hn : 0 < ‖X‖ ^ 2 := by positivity
  have hrhs : 0 < ‖X‖ ^ 2 * G.re := mul_pos hn hG
  -- `P d Re X > 0` with `d > 0` and `Re X < 0` forces `P < 0`
  by_contra hP
  replace hP := not_lt.mp hP
  have : P * d * X.re ≤ 0 := by
    have hPd : 0 ≤ P * d := mul_nonneg hP hd.le
    exact mul_nonpos_of_nonneg_of_nonpos hPd hX.le
  linarith

/-- **The sign test.** Two inequalities, one about `ζ` and one about `Γℝ`,
give a zero of `ζ` on the critical line strictly between `a` and `b`. -/
theorem exists_zero_of_sign_data {a b : ℝ} (hab : a < b)
    (hX : (riemannZeta (sOf a) * conj (riemannZeta (sOf b))).re < 0)
    (hG : 0 < (Gammaℝ (sOf a) * conj (Gammaℝ (sOf b))).re) :
    ∃ t ∈ Set.Ioo a b, riemannZeta (1 / 2 + t * I) = 0 := by
  have hP : hardyZReal a * hardyZReal b < 0 :=
    neg_of_mul_eq (mul_pos (den_pos a) (den_pos b)) (hardyZReal_mul a b) hX hG
  have hc : ContinuousOn hardyZReal (Set.Icc a b) := continuous_hardyZReal.continuousOn
  rcases mul_neg_iff.mp hP with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨t, ht, h0⟩ := intermediate_value_Ioo' hab.le hc ⟨hb, ha⟩
    exact ⟨t, ht, (hardyZReal_zero_iff t).mp h0⟩
  · obtain ⟨t, ht, h0⟩ := intermediate_value_Ioo hab.le hc ⟨ha, hb⟩
    exact ⟨t, ht, (hardyZReal_zero_iff t).mp h0⟩

end HardyFirstZero

end

section

/-!
# The phase of `Γℝ` turns slowly (hunt `hardy_first_zero`, route P)

`Spine.lean` reduces the first zero to two inequalities. This file proves the one
about `Γ`, for any `0 < a < b` whose gap is small enough, with no evaluation of
`Γ` anywhere:

    0 < Re (Γℝ(1/2 + ia) · conj Γℝ(1/2 + ib)).

**The route.** Write `z = 1/4 + ia/2`, `w = 1/4 - ib/2`, `δ = (b - a)/2`,
`K = ab/4` and `c_j = j + 1/4`. Up to the positive factor `π^{-1/2}`, the
product is `V = π^{iδ} Γ(z) Γ(w)`, and Euler's limit (`Complex.GammaSeq_tendsto_Gamma`)
gives `V = lim V_n` with `V_n = π^{iδ} GammaSeq z n · GammaSeq w n`. Each `V_n` is
explicit: `(z + j)(w + j) = (c_j² + K) - i δ c_j`, so

    V_n = R_n · exp(i φ_n),   φ_n = δ log π - δ log n + Σ_{j ≤ n} arctan(δ c_j / (c_j² + K)),

with `R_n > 0`. Elementary bounds (`arctan x ≤ x`, `arctan x ≥ x - x³`, the
harmonic-number bounds of `Mathlib.NumberTheory.Harmonic.Bounds`, `Σ 1/j² ≤ 2`)
confine every `φ_n`, `n ≥ 1`, to `[-(δ(1 + 2K) + 66 δ³), δ(π + 4)]`, so
`Re V_n ≥ cos L · ‖V_n‖` with `L < π/2`, and the inequality survives the limit.

The window is crude on purpose: at `a = 14.13`, `b = 14.14` the true phase
increment is `-0.00405` while the window is `[-0.5045, 0.0357]`. Nothing here
needs the digamma function or Stirling's formula.
-/

open Complex Finset Filter
open scoped ComplexConjugate Topology

namespace HardyFirstZero

/-! ### One factor in polar form -/

/-- `A - iB = √(A² + B²) · exp(-i · arctan(B/A))` for `A > 0`. -/
lemma polar_of_re_pos {A B : ℝ} (hA : 0 < A) :
    ((A : ℂ) - (B : ℂ) * I)
      = ((Real.sqrt (A ^ 2 + B ^ 2) : ℝ) : ℂ) * exp (-(Real.arctan (B / A) : ℂ) * I) := by
  set θ := Real.arctan (B / A) with hθ
  have hsq : Real.sqrt (A ^ 2 + B ^ 2) = A * Real.sqrt (1 + (B / A) ^ 2) := by
    rw [show A ^ 2 + B ^ 2 = A ^ 2 * (1 + (B / A) ^ 2) by field_simp,
      Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA.le]
  have hs1 : 0 < Real.sqrt (1 + (B / A) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcos : Real.cos θ = 1 / Real.sqrt (1 + (B / A) ^ 2) := Real.cos_arctan _
  have hsin : Real.sin θ = B / A / Real.sqrt (1 + (B / A) ^ 2) := Real.sin_arctan _
  have hexp : exp (-(θ : ℂ) * I) = ((Real.cos θ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ) * I := by
    rw [show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp, hcos, hsin, hsq]
  apply Complex.ext <;> simp <;> field_simp

/-! ### The data of the partial products -/

/-- `δ = (b - a)/2`. -/
noncomputable def dl (a b : ℝ) : ℝ := (b - a) / 2

/-- `c_j = j + 1/4`. -/
noncomputable def cj (j : ℕ) : ℝ := j + 1 / 4

/-- `A_j = c_j² + ab/4`, the real part of `(z + j)(w + j)`. -/
noncomputable def Aj (a b : ℝ) (j : ℕ) : ℝ := cj j ^ 2 + a * b / 4

/-- The phase contributed by the `j`-th factor. -/
noncomputable def psi (a b : ℝ) (j : ℕ) : ℝ := Real.arctan (dl a b * cj j / Aj a b j)

/-- The modulus of the `j`-th factor. -/
noncomputable def rj (a b : ℝ) (j : ℕ) : ℝ := Real.sqrt (Aj a b j ^ 2 + (dl a b * cj j) ^ 2)

/-- The partial phase `φ_n = δ log π - δ log n + Σ_{j ≤ n} ψ_j`. -/
noncomputable def phi (a b : ℝ) (n : ℕ) : ℝ :=
  dl a b * Real.log Real.pi - dl a b * Real.log n + ∑ j ∈ range (n + 1), psi a b j

/-- `z = 1/4 + ia/2`, half of `1/2 + ia`. -/
noncomputable def zA (a : ℝ) : ℂ := 1 / 4 + ((a / 2 : ℝ) : ℂ) * I

/-- `w = 1/4 - ib/2`, the conjugate of half of `1/2 + ib`. -/
noncomputable def wB (b : ℝ) : ℂ := 1 / 4 - ((b / 2 : ℝ) : ℂ) * I

/-- The constant `π^{-1/2 + iδ}`, written as an exponential. -/
noncomputable def cpi (a b : ℝ) : ℂ :=
  exp ((Real.log Real.pi : ℂ) * (-(1 / 2) + (dl a b : ℂ) * I))

lemma cj_pos (j : ℕ) : 0 < cj j := by unfold cj; positivity

lemma Aj_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) : 0 < Aj a b j := by
  unfold Aj; have := cj_pos j; positivity

lemma zA_re (a : ℝ) : (zA a).re = 1 / 4 := by simp [zA]

lemma wB_re (b : ℝ) : (wB b).re = 1 / 4 := by simp [wB]

/-- `(z + j)(w + j) = A_j - i δ c_j`. -/
lemma factor_eq (a b : ℝ) (j : ℕ) :
    (zA a + j) * (wB b + j) = (Aj a b j : ℂ) - ((dl a b * cj j : ℝ) : ℂ) * I := by
  unfold zA wB Aj dl cj
  push_cast
  linear_combination (-(a : ℂ) * b / 4) * Complex.I_sq

/-- Each factor in polar form. -/
lemma factor_polar {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) :
    (zA a + j) * (wB b + j) = (rj a b j : ℂ) * exp (-(psi a b j : ℂ) * I) := by
  rw [factor_eq]
  exact polar_of_re_pos (Aj_pos ha hb j)

/-- The product of the factors in polar form. -/
lemma prod_polar {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (∏ j ∈ range (n + 1), (zA a + j)) * (∏ j ∈ range (n + 1), (wB b + j))
      = ((∏ j ∈ range (n + 1), rj a b j : ℝ) : ℂ)
        * exp (-(((∑ j ∈ range (n + 1), psi a b j : ℝ)) : ℂ) * I) := by
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun j _ => factor_polar ha hb j),
    Finset.prod_mul_distrib, Complex.ofReal_prod]
  congr 1
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]

/-- `n^z n^w = exp(log n · (1/2 - iδ))` for `n ≥ 1`. -/
lemma cpow_pair {n : ℕ} (hn : n ≠ 0) (a b : ℝ) :
    (n : ℂ) ^ zA a * (n : ℂ) ^ wB b
      = exp ((Real.log n : ℂ) * (1 / 2 - (dl a b : ℂ) * I)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← cpow_add _ _ hn', cpow_def_of_ne_zero hn', ← Complex.natCast_log]
  congr 1
  unfold zA wB dl
  push_cast
  ring

/-- The partial product `V_n = π^{-1/2+iδ} GammaSeq z n · GammaSeq w n`. -/
noncomputable def Vn (a b : ℝ) (n : ℕ) : ℂ :=
  cpi a b * (GammaSeq (zA a) n * GammaSeq (wB b) n)

lemma factor_ne_zero_A (a : ℝ) (j : ℕ) : zA a + j ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [zA] at this
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

lemma factor_ne_zero_B (b : ℝ) (j : ℕ) : wB b + j ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [wB] at this
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- **`V_n` in polar form**: a positive real times `exp(x + iφ_n)`. -/
lemma Vn_polar {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} (hn : n ≠ 0) :
    Vn a b n = (((n.factorial : ℝ) ^ 2 / ∏ j ∈ range (n + 1), rj a b j : ℝ) : ℂ)
      * exp (((Real.log n - Real.log Real.pi) / 2 : ℝ) + (phi a b n : ℂ) * I) := by
  have hPA : (∏ j ∈ range (n + 1), (zA a + j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => factor_ne_zero_A a j
  have hPB : (∏ j ∈ range (n + 1), (wB b + j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => factor_ne_zero_B b j
  have hr : (((∏ j ∈ range (n + 1), rj a b j : ℝ)) : ℂ) ≠ 0 := by
    have hpp := prod_polar ha hb n
    intro h0
    rw [h0, zero_mul] at hpp
    exact mul_ne_zero hPA hPB hpp
  have hsplit : Vn a b n
      = cpi a b * ((n : ℂ) ^ zA a * (n : ℂ) ^ wB b) * ((n.factorial : ℂ) ^ 2)
        / ((∏ j ∈ range (n + 1), (zA a + j)) * (∏ j ∈ range (n + 1), (wB b + j))) := by
    unfold Vn GammaSeq
    field_simp
  rw [hsplit, cpow_pair hn, prod_polar ha hb n]
  have hE : ((((Real.log n - Real.log Real.pi) / 2 : ℝ) : ℂ) + (phi a b n : ℂ) * I)
      = (Real.log Real.pi : ℂ) * (-(1 / 2) + (dl a b : ℂ) * I)
        + ((Real.log n : ℂ) * (1 / 2 - (dl a b : ℂ) * I)
        + ((∑ j ∈ range (n + 1), psi a b j : ℝ) : ℂ) * I) := by
    unfold phi
    push_cast
    ring
  rw [hE, Complex.exp_add, Complex.exp_add, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  unfold cpi
  set X := exp ((Real.log Real.pi : ℂ) * (-(1 / 2) + (dl a b : ℂ) * I))
  set Y := exp ((Real.log n : ℂ) * (1 / 2 - (dl a b : ℂ) * I))
  set Θ : ℂ := ((∑ j ∈ range (n + 1), psi a b j : ℝ) : ℂ)
  set P : ℂ := ((∏ j ∈ range (n + 1), rj a b j : ℝ) : ℂ)
  have hinv : exp (Θ * I) = (exp (-Θ * I))⁻¹ := by
    rw [← Complex.exp_neg, neg_mul, neg_neg]
  have hne : exp (-Θ * I) ≠ 0 := Complex.exp_ne_zero _
  rw [hinv]
  field_simp

/-- `Re (R e^{x + iy}) = ‖R e^{x + iy}‖ cos y` for `R ≥ 0`. -/
lemma re_eq_norm_mul_cos {R : ℝ} (hR : 0 ≤ R) (x y : ℝ) :
    ((R : ℂ) * exp ((x : ℂ) + (y : ℂ) * I)).re
      = ‖(R : ℂ) * exp ((x : ℂ) + (y : ℂ) * I)‖ * Real.cos y := by
  rw [Complex.re_ofReal_mul, Complex.exp_re, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hR]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  ring

lemma Vn_re {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} (hn : n ≠ 0) :
    (Vn a b n).re = ‖Vn a b n‖ * Real.cos (phi a b n) := by
  have hR : 0 ≤ (n.factorial : ℝ) ^ 2 / ∏ j ∈ range (n + 1), rj a b j :=
    div_nonneg (by positivity)
      (Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _)
  rw [Vn_polar ha hb hn]
  exact re_eq_norm_mul_cos hR _ _

/-! ### Elementary bounds on the partial phase -/

lemma arctan_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 ≤ Real.arctan x := by
  have h1 : Real.sin (Real.arctan x) ≤ Real.arctan x :=
    Real.sin_le (Real.arctan_nonneg.mpr hx)
  rw [Real.sin_arctan] at h1
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hs : Real.sqrt (1 + x ^ 2) ≤ 1 + x ^ 2 :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by nlinarith [sq_nonneg x]))
  have hspos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hpos
  have h2 : x / (1 + x ^ 2) ≤ x / Real.sqrt (1 + x ^ 2) :=
    div_le_div_of_nonneg_left hx hspos hs
  have h3 : x - x ^ 3 ≤ x / (1 + x ^ 2) := by
    rw [le_div_iff₀ hpos]
    nlinarith [pow_nonneg hx 5, sq_nonneg x]
  linarith

/-- `x_j = δ c_j / A_j`, the argument of the `j`-th arctangent. -/
noncomputable def xj (a b : ℝ) (j : ℕ) : ℝ := dl a b * cj j / Aj a b j

lemma xj_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) : 0 ≤ xj a b j := by
  unfold xj dl
  have := Aj_pos ha (ha.trans hab) j
  have := cj_pos j
  have : 0 ≤ b - a := by linarith
  positivity

lemma xj_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) : xj a b j ≤ dl a b / cj j := by
  have hc := cj_pos j
  have hA := Aj_pos ha (ha.trans hab) j
  have hd : 0 ≤ dl a b := by unfold dl; linarith
  unfold xj
  rw [div_le_div_iff₀ hA hc]
  have : cj j ^ 2 ≤ Aj a b j := by
    unfold Aj; have : 0 ≤ a * b := mul_nonneg ha (ha.trans hab); linarith
  nlinarith

/-- `x_j ≥ δ (1/c_j - K/c_j³)`. -/
lemma xj_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) :
    dl a b * (1 / cj j - (a * b / 4) / cj j ^ 3) ≤ xj a b j := by
  have hc := cj_pos j
  have hA := Aj_pos ha (ha.trans hab) j
  have hd : 0 ≤ dl a b := by unfold dl; linarith
  have hK : 0 ≤ a * b / 4 := by have := mul_nonneg ha (ha.trans hab); linarith
  have hx : xj a b j = dl a b * (cj j / Aj a b j) := by unfold xj; ring
  rw [hx]
  refine mul_le_mul_of_nonneg_left ?_ hd
  have hA' : Aj a b j = cj j ^ 2 + a * b / 4 := rfl
  have he : 1 / cj j - (a * b / 4) / cj j ^ 3 = (cj j ^ 2 - a * b / 4) / cj j ^ 3 := by
    field_simp
  rw [he, div_le_div_iff₀ (pow_pos hc 3) hA, hA']
  nlinarith [sq_nonneg (a * b / 4), pow_pos hc 4]

lemma psi_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) : psi a b j ≤ xj a b j :=
  by
    change Real.arctan (xj a b j) ≤ xj a b j
    simpa only [Real.tan_arctan] using Real.le_tan (Real.arctan_nonneg.mpr (xj_nonneg ha hab j)) (Real.arctan_lt_pi_div_two _)

lemma psi_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) :
    xj a b j - xj a b j ^ 3 ≤ psi a b j :=
  arctan_ge_sub_cube (xj_nonneg ha hab j)

/-- `Σ_{j<n} 1/(j+1)² ≤ 2`, in the form the induction wants. -/
lemma sum_inv_sq_le_aux (n : ℕ) :
    ∑ j ∈ range (n + 1), 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have key : 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2
        ≤ 1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_sub_div _ _ h1.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at key ⊢
    linarith

lemma sum_inv_sq_le (n : ℕ) : ∑ j ∈ range n, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  rcases n with _ | n
  · simp
  · have := sum_inv_sq_le_aux n
    have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- `Σ_{j ≤ n} 1/c_j ≤ 5 + log n`. -/
lemma sum_inv_cj_le (n : ℕ) : ∑ j ∈ range (n + 1), 1 / cj j ≤ 5 + Real.log n := by
  rw [Finset.sum_range_succ']
  have h0 : 1 / cj 0 = 4 := by unfold cj; norm_num
  have hterm : ∀ j ∈ range n, 1 / cj (j + 1) ≤ 1 / ((j : ℝ) + 1) := by
    intro j _
    unfold cj
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hH : ∑ j ∈ range n, 1 / ((j : ℝ) + 1) = (harmonic n : ℝ) := by
    simp [harmonic]
  have := harmonic_le_one_add_log n
  have := Finset.sum_le_sum hterm
  rw [h0]
  linarith

/-- `Σ_{j ≤ n} 1/c_j³ ≤ 66`. -/
lemma sum_inv_cj_cube_le (n : ℕ) : ∑ j ∈ range (n + 1), 1 / cj j ^ 3 ≤ 66 := by
  rw [Finset.sum_range_succ']
  have h0 : 1 / cj 0 ^ 3 = 64 := by unfold cj; norm_num
  have hterm : ∀ j ∈ range n, 1 / cj (j + 1) ^ 3 ≤ 1 / ((j : ℝ) + 1) ^ 2 := by
    intro j _
    unfold cj
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
    have h2 : (j : ℝ) + 1 ≤ (j : ℝ) + 1 + 1 / 4 := by linarith
    calc ((j : ℝ) + 1) ^ 2 ≤ ((j : ℝ) + 1) ^ 3 := by
          nlinarith [pow_le_pow_right₀ h1 (show 2 ≤ 3 by norm_num)]
      _ ≤ ((j : ℝ) + 1 + 1 / 4) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
  have := Finset.sum_le_sum hterm
  have := sum_inv_sq_le n
  rw [h0]
  linarith

/-- `Σ_{j<n} 1/c_{j+1} ≥ log n - 1` for `n ≥ 1`. -/
lemma sum_inv_cj_succ_ge {n : ℕ} (hn : n ≠ 0) :
    Real.log n - 1 ≤ ∑ j ∈ range n, 1 / cj (j + 1) := by
  have hterm : ∀ j ∈ range n, 1 / ((j : ℝ) + 2) ≤ 1 / cj (j + 1) := by
    intro j _
    unfold cj
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hH : (harmonic (n + 1) : ℝ) = 1 + ∑ j ∈ range n, 1 / ((j : ℝ) + 2) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rw [Finset.sum_range_succ']
    push_cast
    rw [add_comm]
    congr 1
    · norm_num
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_div]
      ring_nf
  have hlog := log_add_one_le_harmonic (n + 1)
  have hmono : Real.log n ≤ Real.log (((n + 1 : ℕ) : ℝ) + 1) := by
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  have := Finset.sum_le_sum hterm
  push_cast at hlog hmono
  linarith

/-- **Upper end of the window**: `φ_n ≤ δ(log π + 5)`. -/
lemma phi_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    phi a b n ≤ dl a b * (Real.log Real.pi + 5) := by
  have hd : 0 ≤ dl a b := by unfold dl; linarith
  have h1 : ∑ j ∈ range (n + 1), psi a b j ≤ ∑ j ∈ range (n + 1), dl a b * (1 / cj j) :=
    Finset.sum_le_sum fun j _ =>
      (psi_le ha hab j).trans ((xj_le ha hab j).trans (by rw [mul_one_div]))
  rw [← Finset.mul_sum] at h1
  have h2 := mul_le_mul_of_nonneg_left (sum_inv_cj_le n) hd
  unfold phi
  nlinarith

/-- **Lower end of the window**: `φ_n ≥ δ(log π - 1 - 2K) - 66 δ³` for `n ≥ 1`. -/
lemma le_phi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {n : ℕ} (hn : n ≠ 0) :
    dl a b * (Real.log Real.pi - 1 - 2 * (a * b / 4)) - 66 * dl a b ^ 3 ≤ phi a b n := by
  have hd : 0 ≤ dl a b := by unfold dl; linarith
  have hK : 0 ≤ a * b / 4 := by have := mul_nonneg ha (ha.trans hab); linarith
  -- the arctangents against the linear terms, minus the cubes
  have h1 : ∑ j ∈ range (n + 1), (xj a b j - xj a b j ^ 3) ≤ ∑ j ∈ range (n + 1), psi a b j :=
    Finset.sum_le_sum fun j _ => psi_ge ha hab j
  rw [Finset.sum_sub_distrib] at h1
  -- the cubes
  have h2 : ∑ j ∈ range (n + 1), xj a b j ^ 3 ≤ dl a b ^ 3 * 66 := by
    have : ∀ j ∈ range (n + 1), xj a b j ^ 3 ≤ dl a b ^ 3 * (1 / cj j ^ 3) := by
      intro j _
      have hx := xj_le ha hab j
      have hx0 := xj_nonneg ha hab j
      calc xj a b j ^ 3 ≤ (dl a b / cj j) ^ 3 := pow_le_pow_left₀ hx0 hx 3
        _ = dl a b ^ 3 * (1 / cj j ^ 3) := by rw [div_pow]; ring
    calc ∑ j ∈ range (n + 1), xj a b j ^ 3
        ≤ ∑ j ∈ range (n + 1), dl a b ^ 3 * (1 / cj j ^ 3) := Finset.sum_le_sum this
      _ = dl a b ^ 3 * ∑ j ∈ range (n + 1), 1 / cj j ^ 3 := by rw [Finset.mul_sum]
      _ ≤ dl a b ^ 3 * 66 :=
          mul_le_mul_of_nonneg_left (sum_inv_cj_cube_le n) (pow_nonneg hd 3)
  -- the linear terms, dropping `j = 0`
  have h3 : ∑ j ∈ range n, xj a b (j + 1) ≤ ∑ j ∈ range (n + 1), xj a b j := by
    rw [Finset.sum_range_succ' (fun j => xj a b j)]
    linarith [xj_nonneg ha hab 0]
  have h4 : ∑ j ∈ range n, dl a b * (1 / cj (j + 1) - (a * b / 4) / cj (j + 1) ^ 3)
      ≤ ∑ j ∈ range n, xj a b (j + 1) :=
    Finset.sum_le_sum fun j _ => xj_ge ha hab (j + 1)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at h4
  have h5 : ∑ j ∈ range n, (a * b / 4) / cj (j + 1) ^ 3 ≤ (a * b / 4) * 2 := by
    have : ∀ j ∈ range n, (a * b / 4) / cj (j + 1) ^ 3 ≤ (a * b / 4) * (1 / ((j : ℝ) + 1) ^ 2) := by
      intro j _
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ hK
      unfold cj
      push_cast
      apply one_div_le_one_div_of_le (by positivity)
      have h1' : (1 : ℝ) ≤ (j : ℝ) + 1 := by
        have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
      calc ((j : ℝ) + 1) ^ 2 ≤ ((j : ℝ) + 1) ^ 3 := by
            nlinarith [pow_le_pow_right₀ h1' (show 2 ≤ 3 by norm_num)]
        _ ≤ ((j : ℝ) + 1 + 1 / 4) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    calc ∑ j ∈ range n, (a * b / 4) / cj (j + 1) ^ 3
        ≤ ∑ j ∈ range n, (a * b / 4) * (1 / ((j : ℝ) + 1) ^ 2) := Finset.sum_le_sum this
      _ = (a * b / 4) * ∑ j ∈ range n, 1 / ((j : ℝ) + 1) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ (a * b / 4) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le n) hK
  have h6 := sum_inv_cj_succ_ge hn
  have h7 : dl a b * (Real.log n - 1 - (a * b / 4) * 2)
      ≤ dl a b * (∑ j ∈ range n, 1 / cj (j + 1) - ∑ j ∈ range n, (a * b / 4) / cj (j + 1) ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith) hd
  unfold phi
  nlinarith

/-! ### From the partial products to `Γℝ` -/

lemma sOf_half (t : ℝ) : sOf t / 2 = zA t := by
  unfold sOf zA; push_cast; ring

lemma conj_sOf_half (t : ℝ) : conj (sOf t / 2) = wB t := by
  unfold sOf wB
  rw [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
    map_div₀, map_one, map_ofNat]
  push_cast
  ring

/-- `Γℝ(1/2 + ia) · conj Γℝ(1/2 + ib) = π^{-1/2 + iδ} Γ(z) Γ(w)`. -/
lemma gammaR_prod (a b : ℝ) :
    Gammaℝ (sOf a) * conj (Gammaℝ (sOf b)) = cpi a b * (Gamma (zA a) * Gamma (wB b)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlog : Complex.log (Real.pi : ℂ) = ((Real.log Real.pi : ℝ) : ℂ) :=
    (Complex.ofReal_log Real.pi_pos.le).symm
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Complex.Gamma_conj, sOf_half, conj_sOf_half,
    cpow_def_of_ne_zero hpi, cpow_def_of_ne_zero hpi, hlog, ← Complex.exp_conj]
  have hc : exp ((Real.log Real.pi : ℂ) * (-sOf a / 2))
      * exp (conj ((Real.log Real.pi : ℂ) * (-sOf b / 2))) = cpi a b := by
    rw [← Complex.exp_add]
    unfold cpi
    congr 1
    rw [map_mul, Complex.conj_ofReal, map_div₀, map_neg, map_ofNat]
    unfold sOf dl
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_one, map_ofNat]
    push_cast
    ring
  rw [← hc]
  ring

lemma tendsto_Vn (a b : ℝ) :
    Tendsto (Vn a b) atTop (𝓝 (cpi a b * (Gamma (zA a) * Gamma (wB b)))) :=
  ((GammaSeq_tendsto_Gamma _).mul (GammaSeq_tendsto_Gamma _)).const_mul _

/-- **The phase lemma.** If the explicit window `[-L, L]` with `L < π/2` holds the
two ends of the partial-phase bounds, the product of the two `Γℝ` values has
positive real part. No value of `Γ` is used. -/
theorem gammaR_re_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {L : ℝ}
    (hL : L < Real.pi / 2)
    (hup : dl a b * (Real.log Real.pi + 5) ≤ L)
    (hlo : -L ≤ dl a b * (Real.log Real.pi - 1 - 2 * (a * b / 4)) - 66 * dl a b ^ 3) :
    0 < (Gammaℝ (sOf a) * conj (Gammaℝ (sOf b))).re := by
  rw [gammaR_prod]
  set V := cpi a b * (Gamma (zA a) * Gamma (wB b)) with hVdef
  have hd : 0 ≤ dl a b := by unfold dl; linarith
  have hlogpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hL0 : 0 ≤ L := le_trans (mul_nonneg hd (by linarith)) hup
  have hcosL : 0 < Real.cos L :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hL⟩
  have hev : ∀ᶠ n in atTop, Real.cos L * ‖Vn a b n‖ ≤ (Vn a b n).re := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : n ≠ 0 := by omega
    rw [Vn_re ha (ha.trans hab) hn0]
    have hphi : |phi a b n| ≤ L :=
      abs_le.mpr ⟨hlo.trans (le_phi ha hab hn0), (phi_le ha hab n).trans hup⟩
    have hcos : Real.cos L ≤ Real.cos (phi a b n) := by
      rw [← Real.cos_abs (phi a b n)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) hphi
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hcos (norm_nonneg _)
  have hlim := tendsto_Vn a b
  have hre : Tendsto (fun n => (Vn a b n).re) atTop (𝓝 V.re) :=
    (Complex.continuous_re.tendsto _).comp hlim
  have hnorm : Tendsto (fun n => Real.cos L * ‖Vn a b n‖) atTop (𝓝 (Real.cos L * ‖V‖)) :=
    hlim.norm.const_mul _
  have hle : Real.cos L * ‖V‖ ≤ V.re := le_of_tendsto_of_tendsto hnorm hre hev
  have hV : V ≠ 0 := by
    refine mul_ne_zero (by unfold cpi; exact Complex.exp_ne_zero _) (mul_ne_zero ?_ ?_)
    · exact Gamma_ne_zero_of_re_pos (by rw [zA_re]; norm_num)
    · exact Gamma_ne_zero_of_re_pos (by rw [wB_re]; norm_num)
  have : 0 < Real.cos L * ‖V‖ := mul_pos hcosL (norm_pos_iff.mpr hV)
  linarith

/-- **The phase lemma at the planned endpoints** `a = 14.13`, `b = 14.14`, with
`L = 11/20`: the window is `[-0.5045, 0.0357]` against the true increment
`-0.00405` (`sizing.py`). -/
theorem gammaR_re_pos_first :
    0 < (Gammaℝ (sOf (1413 / 100)) * conj (Gammaℝ (sOf (707 / 50)))).re := by
  have hlogpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hlogpi' : Real.log Real.pi ≤ Real.pi - 1 := Real.log_le_sub_one_of_pos Real.pi_pos
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  refine gammaR_re_pos (L := 11 / 20) (by norm_num) (by norm_num) (by linarith) ?_ ?_
  · unfold dl; nlinarith
  · unfold dl; nlinarith

/-- **The target, conditional on one inequality.** A zero of `ζ` on the critical line
with ordinate strictly between `14.13` and `14.14`, given only that
`ζ(1/2 + 14.13i) · conj ζ(1/2 + 14.14i)` has negative real part. That hypothesis is
the open work of the hunt (`RESULTS.md`, section 5); this theorem is not the target
until it is discharged. -/
theorem first_zero_on_line_of_zeta_product
    (hX : (riemannZeta (sOf (1413 / 100)) * conj (riemannZeta (sOf (707 / 50)))).re < 0) :
    ∃ t ∈ Set.Ioo (1413 / 100 : ℝ) (707 / 50), riemannZeta (1 / 2 + t * I) = 0 :=
  exists_zero_of_sign_data (by norm_num) hX gammaR_re_pos_first

end HardyFirstZero

end

section

/-!
# The corrected trapezoid rule with a fourth-derivative remainder (hunt `hardy_first_zero`)

Item 1 of `RESULTS.md` section 5, the domain-independent half of the order-4
Euler-Maclaurin representation the plan uses for `ζ` on the critical line:

    ∫_a^{a+1} g = (g(a) + g(a+1))/2 - (g'(a+1) - g'(a))/12 + ∫_a^{a+1} k g'''',
    0 ≤ k,  ∫_a^{a+1} k = 1/720,

with the quartic kernel `k(t) = (t-a)²(a+1-t)²/24`. One fundamental-theorem step
does all four integrations by parts at once: since `k'''' = 1`, the function
`k g''' - k' g'' + k'' g' - k''' g` has derivative `k g'''' - g`, and at both ends
`k = k' = 0`, `k'' = 1/12`, `k''' = ∓1/2`.

The lab's `ZetaLean/DHTailBound2.lean` proves the order-2 version
(`norm_trapezoid_sub_integral_le`); at `t = 14.13` the order-2 remainder needs 471
terms of the zeta partial sum where this one needs 15 (`sizing.py`).
-/

open intervalIntegral MeasureTheory Complex

namespace HardyFirstZero

/-- The quartic kernel on `[a, a+1]` and its first three derivatives. -/
noncomputable def kq (a t : ℝ) : ℝ := (t - a) ^ 2 * (a + 1 - t) ^ 2 / 24
noncomputable def kq1 (a t : ℝ) : ℝ := (t - a) * (a + 1 - t) * (2 * a + 1 - 2 * t) / 12
noncomputable def kq2 (a t : ℝ) : ℝ := (1 - 6 * (t - a) + 6 * (t - a) ^ 2) / 12
noncomputable def kq3 (a t : ℝ) : ℝ := (t - a) - 1 / 2

lemma hasDerivAt_kq (a t : ℝ) : HasDerivAt (kq a) (kq1 a t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
  have h2 : HasDerivAt (fun x : ℝ => a + 1 - x) (-1) t := (hasDerivAt_id' t).const_sub (a + 1)
  have h := ((h1.fun_pow 2).fun_mul (h2.fun_pow 2)).div_const 24
  unfold kq kq1
  convert h using 1 <;> first | rfl | (push_cast; ring)

lemma hasDerivAt_kq1 (a t : ℝ) : HasDerivAt (kq1 a) (kq2 a t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
  have h2 : HasDerivAt (fun x : ℝ => a + 1 - x) (-1) t := (hasDerivAt_id' t).const_sub (a + 1)
  have h3 : HasDerivAt (fun x : ℝ => 2 * a + 1 - 2 * x) (-(2 * 1)) t :=
    ((hasDerivAt_id' t).const_mul 2).const_sub (2 * a + 1)
  have h := ((h1.fun_mul h2).fun_mul h3).div_const 12
  unfold kq1 kq2
  convert h using 1 <;> first | rfl | ring

lemma hasDerivAt_kq2 (a t : ℝ) : HasDerivAt (kq2 a) (kq3 a t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
  have h := (((h1.const_mul 6).const_sub 1).fun_add ((h1.fun_pow 2).const_mul 6)).div_const 12
  unfold kq2 kq3
  convert h using 1 <;> first | rfl | (push_cast; ring)

lemma hasDerivAt_kq3 (a t : ℝ) : HasDerivAt (kq3 a) 1 t :=
  ((hasDerivAt_id' t).sub_const a).sub_const (1 / 2 : ℝ)

lemma kq_nonneg (a t : ℝ) : 0 ≤ kq a t := by unfold kq; positivity

lemma integral_kq (a : ℝ) : ∫ t in a..a + 1, kq a t = 1 / 720 := by
  have hQ : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt
      (fun t => ((t - a) ^ 3 / 3 - (t - a) ^ 4 / 2 + (t - a) ^ 5 / 5) / 24) (kq a t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
    have h := ((((h1.fun_pow 3).div_const 3).sub ((h1.fun_pow 4).div_const 2)).add
      ((h1.fun_pow 5).div_const 5)).div_const 24
    convert h using 1 <;> first | rfl | (dsimp [kq]; ring)
  rw [integral_eq_sub_of_hasDerivAt hQ
    ((continuous_iff_continuousAt.mpr fun t => (hasDerivAt_kq a t).continuousAt).intervalIntegrable _ _)]
  norm_num

/-- **The corrected trapezoid rule.** For a `C⁴` function on `[a, a+1]` whose fourth
derivative is bounded by `M`, the endpoint average corrected by the first
Bernoulli term misses the integral by at most `M/720`. -/
theorem corrected_trapezoid {g g1 g2 g3 g4 : ℝ → ℂ} {a M : ℝ}
    (h0 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g (g1 t) t)
    (h1 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g1 (g2 t) t)
    (h2 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g2 (g3 t) t)
    (h3 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g3 (g4 t) t)
    (hc : ContinuousOn g4 (Set.uIcc a (a + 1)))
    (hM : ∀ t ∈ Set.Icc a (a + 1), ‖g4 t‖ ≤ M) :
    ‖(∫ t in a..a + 1, g t) - ((g a + g (a + 1)) / 2 - (g1 (a + 1) - g1 a) / 12)‖
      ≤ M / 720 := by
  have hab : a ≤ a + 1 := by linarith
  have hcg : ContinuousOn g (Set.uIcc a (a + 1)) := fun t ht =>
    (h0 t ht).continuousAt.continuousWithinAt
  have hck : Continuous fun t => ((kq a t : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_kq a t).continuousAt)
  -- the one fundamental-theorem step
  have hF : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt
      (fun t => ((kq a t : ℝ) : ℂ) * g3 t - ((kq1 a t : ℝ) : ℂ) * g2 t
        + ((kq2 a t : ℝ) : ℂ) * g1 t - ((kq3 a t : ℝ) : ℂ) * g t)
      (((kq a t : ℝ) : ℂ) * g4 t - g t) t := by
    intro t ht
    have e0 := (hasDerivAt_kq a t).ofReal_comp.mul (h3 t ht)
    have e1 := (hasDerivAt_kq1 a t).ofReal_comp.mul (h2 t ht)
    have e2 := (hasDerivAt_kq2 a t).ofReal_comp.mul (h1 t ht)
    have e3 := (hasDerivAt_kq3 a t).ofReal_comp.mul (h0 t ht)
    convert ((e0.sub e1).add e2).sub e3 using 1 <;> first | rfl | (push_cast; ring)
  have hint : IntervalIntegrable (fun t => ((kq a t : ℝ) : ℂ) * g4 t - g t) volume a (a + 1) :=
    ((hck.continuousOn.mul hc).sub hcg).intervalIntegrable
  have hftc := integral_eq_sub_of_hasDerivAt hF hint
  have hkg : IntervalIntegrable (fun t => ((kq a t : ℝ) : ℂ) * g4 t) volume a (a + 1) :=
    (hck.continuousOn.mul hc).intervalIntegrable
  rw [integral_sub hkg hcg.intervalIntegrable] at hftc
  have hend : ((kq a (a + 1) : ℝ) : ℂ) = 0 ∧ ((kq1 a (a + 1) : ℝ) : ℂ) = 0
      ∧ ((kq2 a (a + 1) : ℝ) : ℂ) = 1 / 12 ∧ ((kq3 a (a + 1) : ℝ) : ℂ) = 1 / 2
      ∧ ((kq a a : ℝ) : ℂ) = 0 ∧ ((kq1 a a : ℝ) : ℂ) = 0
      ∧ ((kq2 a a : ℝ) : ℂ) = 1 / 12 ∧ ((kq3 a a : ℝ) : ℂ) = -1 / 2 := by
    simp only [kq, kq1, kq2, kq3]; push_cast; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hend
  simp only [e1, e2, e3, e4, e5, e6, e7, e8] at hftc
  have hkey : (∫ t in a..a + 1, g t) - ((g a + g (a + 1)) / 2 - (g1 (a + 1) - g1 a) / 12)
      = ∫ t in a..a + 1, ((kq a t : ℝ) : ℂ) * g4 t := by
    linear_combination (-1 : ℂ) * hftc
  rw [hkey]
  calc ‖∫ t in a..a + 1, ((kq a t : ℝ) : ℂ) * g4 t‖
      ≤ ∫ t in a..a + 1, ‖((kq a t : ℝ) : ℂ) * g4 t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in a..a + 1, kq a t * M := by
        refine intervalIntegral.integral_mono_on hab hkg.norm ?_ fun t ht => ?_
        · exact ((continuous_iff_continuousAt.mpr fun t =>
            (hasDerivAt_kq a t).continuousAt).mul continuous_const).intervalIntegrable _ _
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kq_nonneg a t)]
          exact mul_le_mul_of_nonneg_left (hM t ht) (kq_nonneg a t)
    _ = M / 720 := by
        rw [intervalIntegral.integral_mul_const, integral_kq]
        ring

/-! ### The zeta block -/

/-- The order-4 block on `[x, x+1]`: the integral of `t^{-s}` minus its corrected
trapezoid, in closed form. -/
noncomputable def eBlock (s : ℂ) (x : ℝ) : ℂ :=
  (((x + 1 : ℝ) : ℂ) ^ (1 - s) - ((x : ℝ) : ℂ) ^ (1 - s)) / (1 - s)
    - (((x : ℝ) : ℂ) ^ (-s) + ((x + 1 : ℝ) : ℂ) ^ (-s)) / 2
    - s / 12 * (((x + 1 : ℝ) : ℂ) ^ (-s - 1) - ((x : ℝ) : ℂ) ^ (-s - 1))

/-- `P(s) = s(s+1)(s+2)(s+3)`, the constant of the fourth derivative of `t^{-s}`. -/
noncomputable def P4 (s : ℂ) : ℂ := s * (s + 1) * (s + 2) * (s + 3)

private lemma ne_zero_of_re_neg {r : ℂ} (h : r.re < 0) : r ≠ 0 := by
  rintro rfl; simp at h

/-- **The block bound**: `‖e(s, x)‖ ≤ ‖P(s)‖ x^{-σ-4} / 720` for `x ≥ 1`, `Re s > 0`, `s ≠ 1`. -/
theorem norm_eBlock_le {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {x : ℝ} (hx : 1 ≤ x) :
    ‖eBlock s x‖ ≤ ‖P4 s‖ * x ^ (-s.re - 4) / 720 := by
  have hx0 : 0 < x := by linarith
  have hpos : ∀ t ∈ Set.uIcc x (x + 1), 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    linarith [ht.1]
  have r0 : (-s : ℂ) ≠ 0 := ne_zero_of_re_neg (by simp; linarith)
  have r1 : (-s - 1 : ℂ) ≠ 0 := ne_zero_of_re_neg (by simp; linarith)
  have r2 : (-s - 1 - 1 : ℂ) ≠ 0 := ne_zero_of_re_neg (by simp; linarith)
  have r3 : (-s - 1 - 1 - 1 : ℂ) ≠ 0 := ne_zero_of_re_neg (by simp; linarith)
  set g : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  set g1 : ℝ → ℂ := fun t => -s * (t : ℂ) ^ (-s - 1)
  set g2 : ℝ → ℂ := fun t => -s * (-s - 1) * (t : ℂ) ^ (-s - 1 - 1)
  set g3 : ℝ → ℂ := fun t => -s * (-s - 1) * (-s - 1 - 1) * (t : ℂ) ^ (-s - 1 - 1 - 1)
  set g4 : ℝ → ℂ := fun t =>
    -s * (-s - 1) * (-s - 1 - 1) * (-s - 1 - 1 - 1) * (t : ℂ) ^ (-s - 1 - 1 - 1 - 1)
  have d0 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g (g1 t) t := fun t ht =>
    hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r0
  have d1 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g1 (g2 t) t := fun t ht => by
    have := (hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r1).const_mul (-s)
    convert this using 1 <;> first | rfl | (dsimp [g2]; ring)
  have d2 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g2 (g3 t) t := fun t ht => by
    have := (hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r2).const_mul (-s * (-s - 1))
    convert this using 1 <;> first | rfl | (dsimp [g3]; ring)
  have d3 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g3 (g4 t) t := fun t ht => by
    have := (hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r3).const_mul
      (-s * (-s - 1) * (-s - 1 - 1))
    convert this using 1 <;> first | rfl | (dsimp [g4]; ring)
  have r4 : (-s - 1 - 1 - 1 - 1 : ℂ) ≠ 0 := ne_zero_of_re_neg (by simp; linarith)
  have hc4 : ContinuousOn g4 (Set.uIcc x (x + 1)) := fun t ht =>
    ((hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r4).continuousAt.const_mul
      _).continuousWithinAt
  have hM : ∀ t ∈ Set.Icc x (x + 1), ‖g4 t‖ ≤ ‖P4 s‖ * x ^ (-s.re - 4) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    simp only [g4]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hP : ‖-s * (-s - 1) * (-s - 1 - 1) * (-s - 1 - 1 - 1)‖ = ‖P4 s‖ := by
      rw [show -s * (-s - 1) * (-s - 1 - 1) * (-s - 1 - 1 - 1) = P4 s by unfold P4; ring]
    rw [hP]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hre : (-s - 1 - 1 - 1 - 1).re = -s.re - 4 := by simp; ring
    rw [hre]
    exact Real.rpow_le_rpow_of_nonpos hx0 ht.1 (by linarith)
  have hT := corrected_trapezoid d0 d1 d2 d3 hc4 hM
  -- the integral in closed form
  have h0 : (0 : ℝ) ∉ Set.uIcc x (x + 1) := fun h => (lt_irrefl 0) (hpos 0 h)
  have hI : ∫ t in x..x + 1, g t
      = ((((x + 1 : ℝ) : ℂ) ^ (-s + 1) - ((x : ℝ) : ℂ) ^ (-s + 1)) / (-s + 1)) := by
    simp only [g]
    rw [integral_cpow (Or.inr ⟨fun h => hs1 (by linear_combination -h), h0⟩)]
  have hE : eBlock s x
      = (∫ t in x..x + 1, g t) - ((g x + g (x + 1)) / 2 - (g1 (x + 1) - g1 x) / 12) := by
    rw [hI]
    simp only [eBlock, g, g1]
    rw [show (-s + 1 : ℂ) = 1 - s by ring]
    push_cast
    ring
  rw [hE]
  calc _ ≤ ‖P4 s‖ * x ^ (-s.re - 4) / 720 := hT
    _ = _ := rfl

/-! ### The representation where everything converges: `Re s > 2` -/

/-- The block at a natural point, written with natural-number casts. -/
lemma eBlock_nat (s : ℂ) (n : ℕ) :
    eBlock s (n : ℝ)
      = (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s)
        - ((n : ℂ) ^ (-s) + ((n + 1 : ℕ) : ℂ) ^ (-s)) / 2
        - s / 12 * (((n + 1 : ℕ) : ℂ) ^ (-s - 1) - (n : ℂ) ^ (-s - 1)) := by
  simp only [eBlock]
  push_cast
  ring

/-- The shifted Dirichlet series `Σ_k (k + N)^{-w}`, for `Re w > 1`. -/
lemma hasSum_shift {w : ℂ} (hw : 1 < w.re) (N : ℕ) :
    HasSum (fun k : ℕ => ((k + N : ℕ) : ℂ) ^ (-w))
      (riemannZeta w - ∑ i ∈ Finset.range N, (i : ℂ) ^ (-w)) := by
  have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ w) := Complex.summable_one_div_nat_cpow.mpr hw
  have h : HasSum (fun n : ℕ => (n : ℂ) ^ (-w)) (riemannZeta w) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hw]
    convert hsum.hasSum using 1
    funext n; rw [Complex.cpow_neg, one_div]
  exact (hasSum_nat_add_iff' N).mpr h

/-- The same series with one more shift. -/
lemma hasSum_shift_succ {w : ℂ} (hw : 1 < w.re) (N : ℕ) :
    HasSum (fun k : ℕ => ((k + 1 + N : ℕ) : ℂ) ^ (-w))
      (riemannZeta w - ∑ i ∈ Finset.range N, (i : ℂ) ^ (-w) - (N : ℂ) ^ (-w)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_shift hw N)
  simpa [Finset.sum_range_one, add_comm, add_left_comm, add_assoc] using h

/-- **The order-4 representation on `Re s > 2`**, by absolute convergence. -/
theorem zeta_em4_of_two_lt {s : ℂ} (hs : 2 < s.re) (N : ℕ) :
    riemannZeta s
      = ∑ i ∈ Finset.range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
        + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1)
        - ∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ) := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have h1s : (1 - s : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hA := hasSum_shift (w := s) (by linarith) N
  have hA1 := hasSum_shift_succ (w := s) (by linarith) N
  have hC := hasSum_shift (w := s - 1) (by simp; linarith) N
  have hC1 := hasSum_shift_succ (w := s - 1) (by simp; linarith) N
  have hD := hasSum_shift (w := s + 1) (by simp; linarith) N
  have hD1 := hasSum_shift_succ (w := s + 1) (by simp; linarith) N
  have hE := (((hC1.sub hC).div_const (1 - s)).sub ((hA.add hA1).div_const 2)).sub
    ((hD1.sub hD).mul_left (s / 12))
  have hfun : (fun k : ℕ => eBlock s ((k + N : ℕ) : ℝ))
      = fun k : ℕ =>
        (((k + 1 + N : ℕ) : ℂ) ^ (-(s - 1)) - ((k + N : ℕ) : ℂ) ^ (-(s - 1))) / (1 - s)
        - (((k + N : ℕ) : ℂ) ^ (-s) + ((k + 1 + N : ℕ) : ℂ) ^ (-s)) / 2
        - s / 12 * (((k + 1 + N : ℕ) : ℂ) ^ (-(s + 1)) - ((k + N : ℕ) : ℂ) ^ (-(s + 1))) := by
    funext k
    rw [eBlock_nat]
    have e1 : (k + N + 1 : ℕ) = k + 1 + N := by omega
    rw [e1, show (-(s - 1) : ℂ) = 1 - s by ring, show (-(s + 1) : ℂ) = -s - 1 by ring]
  rw [← hfun] at hE
  rw [hE.tsum_eq]
  rw [show (-(s - 1) : ℂ) = 1 - s by ring, show (-(s + 1) : ℂ) = -s - 1 by ring]
  field_simp
  ring

/-! ### Continuation to the quarter plane `Re s > 0, Im s > 0` -/

/-- The right side of the representation, as a function of `s`. -/
noncomputable def emRHS (N : ℕ) (s : ℂ) : ℂ :=
  ∑ i ∈ Finset.range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
    + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1)
    - ∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ)

/-- The open quarter plane; it contains the critical line above the axis and
avoids the pole at `1`. -/
def QP : Set ℂ := {z | 0 < z.re ∧ 0 < z.im}

lemma isOpen_QP : IsOpen QP :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)

lemma convex_QP : Convex ℝ QP := by
  have hre : IsLinearMap ℝ (fun z : ℂ => z.re) :=
    ⟨fun x y => Complex.add_re x y, fun c x => by simp [Complex.real_smul, Complex.mul_re]⟩
  have him : IsLinearMap ℝ (fun z : ℂ => z.im) :=
    ⟨fun x y => Complex.add_im x y, fun c x => by simp [Complex.real_smul, Complex.mul_im]⟩
  exact (convex_halfSpace_gt hre 0).inter (convex_halfSpace_gt him 0)

lemma ne_one_of_QP {z : ℂ} (hz : z ∈ QP) : z ≠ 1 := by
  rintro rfl; simp [QP] at hz

lemma differentiableAt_eBlock {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun w => eBlock w x) s := by
  have hb0 : ((x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hb1 : ((x + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hl : DifferentiableAt ℂ (fun w : ℂ => 1 - w) s :=
    (differentiableAt_const _).sub differentiableAt_id
  have hn : DifferentiableAt ℂ (fun w : ℂ => -w) s := differentiableAt_id.neg
  have hn1 : DifferentiableAt ℂ (fun w : ℂ => -w - 1) s := hn.sub (differentiableAt_const _)
  unfold eBlock
  refine (((hl.const_cpow (Or.inl hb1)).sub (hl.const_cpow (Or.inl hb0))).div hl
    (sub_ne_zero.mpr (Ne.symm hs))).sub
    (((hn.const_cpow (Or.inl hb0)).add (hn.const_cpow (Or.inl hb1))).div_const 2) |>.sub
    ((differentiableAt_id.div_const 12).mul
      ((hn1.const_cpow (Or.inl hb1)).sub (hn1.const_cpow (Or.inl hb0))))

private lemma summable_shift_rpow {p : ℝ} (hp : 1 < p) (N : ℕ) :
    Summable (fun k : ℕ => (((k + N : ℕ) : ℝ)) ^ (-p)) := by
  have hbase : Summable (fun k : ℕ => ((k : ℝ)) ^ (-p)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact (summable_nat_add_iff (f := fun k : ℕ => ((k : ℝ)) ^ (-p)) N).mpr hbase |>.congr
    fun k => by push_cast; ring_nf

lemma differentiableOn_tail {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ (fun s => ∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ)) QP := by
  intro s₀ hs₀
  obtain ⟨hre0, him0⟩ := hs₀
  set δ : ℝ := min s₀.re s₀.im / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδre : δ ≤ s₀.re / 2 := by rw [hδ]; linarith [min_le_left s₀.re s₀.im]
  have hδim : δ ≤ s₀.im / 2 := by rw [hδ]; linarith [min_le_right s₀.re s₀.im]
  have hball : ∀ w ∈ Metric.ball s₀ δ, s₀.re / 2 ≤ w.re ∧ 0 < w.im ∧ ‖w‖ ≤ ‖s₀‖ + δ := by
    intro w hw
    have hd : ‖w - s₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hw
    have h1 := Complex.abs_re_le_norm (w - s₀)
    have h2 := Complex.abs_im_le_norm (w - s₀)
    rw [Complex.sub_re] at h1
    rw [Complex.sub_im] at h2
    refine ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h2).1], ?_⟩
    calc ‖w‖ = ‖s₀ + (w - s₀)‖ := by ring_nf
      _ ≤ ‖s₀‖ + ‖w - s₀‖ := norm_add_le _ _
      _ ≤ ‖s₀‖ + δ := by linarith
  set R : ℝ := ‖s₀‖ + δ + 3 with hR
  have hsub : Metric.ball s₀ δ ⊆ QP := fun w hw => by
    obtain ⟨h1, h2, -⟩ := hball w hw
    exact ⟨by linarith, h2⟩
  have hu : Summable (fun k : ℕ => R ^ 4 * (((k + N : ℕ) : ℝ)) ^ (-(s₀.re / 2 + 4)) / 720) :=
    ((summable_shift_rpow (p := s₀.re / 2 + 4) (by linarith) N).mul_left (R ^ 4)).div_const 720
  have hF_le : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball s₀ δ →
      ‖eBlock w ((k + N : ℕ) : ℝ)‖ ≤ R ^ 4 * (((k + N : ℕ) : ℝ)) ^ (-(s₀.re / 2 + 4)) / 720 := by
    intro k w hw
    obtain ⟨h1, h2, h3⟩ := hball w hw
    have hx1 : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by
      have : 1 ≤ k + N := by omega
      exact_mod_cast this
    refine (norm_eBlock_le (by linarith) (ne_one_of_QP (hsub hw)) hx1).trans ?_
    have hP : ‖P4 w‖ ≤ R ^ 4 := by
      unfold P4
      have e1 : ‖w + 1‖ ≤ R := by
        calc ‖w + 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ R := by simp; linarith
      have e2 : ‖w + 2‖ ≤ R := by
        calc ‖w + 2‖ ≤ ‖w‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
          _ ≤ R := by simp; linarith
      have e3 : ‖w + 3‖ ≤ R := by
        calc ‖w + 3‖ ≤ ‖w‖ + ‖(3 : ℂ)‖ := norm_add_le _ _
          _ ≤ R := by simp; linarith
      have e0 : ‖w‖ ≤ R := by linarith
      rw [norm_mul, norm_mul, norm_mul]
      calc ‖w‖ * ‖w + 1‖ * ‖w + 2‖ * ‖w + 3‖ ≤ R * R * R * R := by gcongr
        _ = R ^ 4 := by ring
    have hpow : (((k + N : ℕ) : ℝ)) ^ (-w.re - 4) ≤ (((k + N : ℕ) : ℝ)) ^ (-(s₀.re / 2 + 4)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hnn : 0 ≤ (((k + N : ℕ) : ℝ)) ^ (-w.re - 4) := Real.rpow_nonneg (by linarith) _
    have := mul_le_mul hP hpow hnn (by positivity)
    linarith
  have hdiff : ∀ k : ℕ, DifferentiableOn ℂ (fun w => eBlock w ((k + N : ℕ) : ℝ)) (Metric.ball s₀ δ) :=
    fun k w hw => (differentiableAt_eBlock (by
      have : 1 ≤ k + N := by omega
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one this))
      (ne_one_of_QP (hsub hw))).differentiableWithinAt
  have hD := differentiableOn_tsum_of_summable_norm hu hdiff Metric.isOpen_ball hF_le
  exact (hD.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ0))).differentiableWithinAt

lemma differentiableOn_emRHS {N : ℕ} (hN : 1 ≤ N) : DifferentiableOn ℂ (emRHS N) QP := by
  intro s hs
  have hs0 : s ≠ 0 := by rintro rfl; simp [QP] at hs
  have hs1 := ne_one_of_QP hs
  have hn : DifferentiableAt ℂ (fun w : ℂ => -w) s := differentiableAt_id.neg
  have hsum : DifferentiableAt ℂ (fun w => ∑ i ∈ Finset.range N, (i : ℂ) ^ (-w)) s :=
    DifferentiableAt.fun_sum fun i _ => hn.const_cpow (Or.inr (neg_ne_zero.mpr hs0))
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (N : ℂ) ^ (1 - w) / (w - 1)) s :=
    (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hNne)).div
      (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hs1)
  have h3 : DifferentiableAt ℂ (fun w : ℂ => (N : ℂ) ^ (-w) / 2) s :=
    (hn.const_cpow (Or.inl hNne)).div_const 2
  have h4 : DifferentiableAt ℂ (fun w : ℂ => w / 12 * (N : ℂ) ^ (-w - 1)) s :=
    (differentiableAt_id.div_const 12).mul
      ((hn.sub (differentiableAt_const _)).const_cpow (Or.inl hNne))
  have h5 : DifferentiableAt ℂ (fun s => ∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ)) s :=
    (differentiableOn_tail hN).differentiableAt (isOpen_QP.mem_nhds hs)
  exact ((((hsum.add h2).add h3).add h4).sub h5).differentiableWithinAt

/-- **The order-4 representation on the quarter plane**, by the identity theorem. -/
theorem zeta_em4 {s : ℂ} (hs : s ∈ QP) {N : ℕ} (hN : 1 ≤ N) : riemannZeta s = emRHS N s := by
  have hzd : DifferentiableOn ℂ riemannZeta QP := fun z hz =>
    (differentiableAt_riemannZeta (ne_one_of_QP hz)).differentiableWithinAt
  have hz : AnalyticOnNhd ℂ riemannZeta QP := hzd.analyticOnNhd isOpen_QP
  have he : AnalyticOnNhd ℂ (emRHS N) QP := (differentiableOn_emRHS hN).analyticOnNhd isOpen_QP
  have hmem : (3 + I : ℂ) ∈ QP := by simp [QP]
  have hev : riemannZeta =ᶠ[nhds (3 + I : ℂ)] emRHS N := by
    have hopen : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds (by simp; norm_num)) fun z hz => ?_
    exact zeta_em4_of_two_lt hz N
  exact hz.eqOn_of_preconnected_of_eventuallyEq he convex_QP.isPreconnected hmem hev hs

/-! ### The tail, by the integral test -/

theorem norm_tail_le {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {N : ℕ} (hN : 2 ≤ N) :
    ‖∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ)‖
      ≤ ‖P4 s‖ * (((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3)) / 720 := by
  set p : ℝ := s.re + 4 with hp
  have hsumb : Summable (fun k : ℕ => (((k + N : ℕ) : ℝ)) ^ (-p)) :=
    summable_shift_rpow (by linarith) N
  have hb : ∀ k : ℕ, ‖eBlock s ((k + N : ℕ) : ℝ)‖
      ≤ ‖P4 s‖ * (((k + N : ℕ) : ℝ)) ^ (-p) / 720 := by
    intro k
    have hx1 : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + N)
    have := norm_eBlock_le hs hs1 hx1
    rwa [show -s.re - 4 = -p by rw [hp]; ring] at this
  have hg : Summable (fun k : ℕ => ‖P4 s‖ * (((k + N : ℕ) : ℝ)) ^ (-p) / 720) :=
    (hsumb.mul_left _).div_const _
  have hnorm : Summable (fun k : ℕ => ‖eBlock s ((k + N : ℕ) : ℝ)‖) :=
    hg.of_nonneg_of_le (fun k => norm_nonneg _) hb
  have hKR : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-p)) (Set.Ici ((N - 1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hKR hx) hxy (by linarith)
  have hintg : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-p)) (Set.Ioi ((N - 1 : ℕ) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hKR
  have hnonneg : ∀ t ∈ Set.Ioi ((N - 1 : ℕ) : ℝ), 0 ≤ (fun t : ℝ => t ^ (-p)) t := fun t ht =>
    Real.rpow_nonneg (le_of_lt (lt_of_le_of_lt hKR.le ht)) _
  have htail := AntitoneOn.tsum_comp_add_le_integral (N - 1) hanti hintg hnonneg
  have hidx : ∀ n : ℕ, n + (N - 1) + 1 = n + N := fun n => by omega
  simp only [hidx] at htail
  have hint : ∫ t in Set.Ioi ((N - 1 : ℕ) : ℝ), t ^ (-p)
      = ((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) hKR, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
      show -p + 1 = -(s.re + 3) by rw [hp]; ring, neg_div_neg_eq]
    congr 1
    ring_nf
  rw [hint] at htail
  calc ‖∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ)‖
      ≤ ∑' k : ℕ, ‖eBlock s ((k + N : ℕ) : ℝ)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, ‖P4 s‖ * (((k + N : ℕ) : ℝ)) ^ (-p) / 720 := hnorm.tsum_le_tsum hb hg
    _ = ‖P4 s‖ * (∑' k : ℕ, (((k + N : ℕ) : ℝ)) ^ (-p)) / 720 := by
        rw [tsum_div_const, tsum_mul_left]
    _ ≤ ‖P4 s‖ * (((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3)) / 720 := by
        gcongr

/-- **The order-4 Euler-Maclaurin remainder for zeta**, on the quarter plane:
for `Re s > 0`, `Im s > 0` and `N ≥ 2`,

    ‖ζ(s) - (Σ_{n<N} n^{-s} + N^{1-s}/(s-1) + N^{-s}/2 + s N^{-s-1}/12)‖
      ≤ ‖s(s+1)(s+2)(s+3)‖ (N-1)^{-σ-3} / (720 (σ+3)). -/
theorem zeta_em4_error {s : ℂ} (hs : s ∈ QP) {N : ℕ} (hN : 2 ≤ N) :
    ‖riemannZeta s - (∑ i ∈ Finset.range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
        + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1))‖
      ≤ ‖P4 s‖ * (((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3)) / 720 := by
  rw [zeta_em4 hs (N := N) (by omega)]
  have h : emRHS N s - (∑ i ∈ Finset.range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
        + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1))
      = -∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ) := by
    unfold emRHS; ring
  rw [h, norm_neg]
  exact norm_tail_le hs.1 (ne_one_of_QP hs) hN

end HardyFirstZero

end

section

/-!
# Certified Interval Evaluation

Exact rational interval arithmetic with kernel-checked soundness. This is the
Lean analogue of `zeta/rigor.py`'s ball arithmetic: every operation returns an
interval **together with a proved containment lemma**, so a chain of
operations carries its enclosure by construction and nothing is ever silently
upgraded to a certificate.

Two layers:

* `Interval`: closed rational intervals `[lo, hi]` regarded as sets of reals
  via `Interval.contains`, with sound `exact` / `add` / `neg` / `sub` / `mul`.
* `ComplexInterval`: axis-aligned rational rectangles in `ℂ`, componentwise
  on `re` / `im`, with the complex product routed through the real layer via
  `Complex.mul_re` / `Complex.mul_im`.

The only genuinely mathematical step is interval multiplication: the product
of `a ∈ [xl, xu]` and `b ∈ [yl, yu]` is bounded by the four corner products,
in every sign configuration. That is `mul_corners_le` / `le_mul_corners`
below, proved once over `ℝ` and reused by both layers.

Supports Rung 3 Phase B (rigorous evaluation of Dirichlet partial sums for
the Davenport–Heilbronn certificate, `ZetaLean/DirichletEval.lean`).
-/

namespace ZetaLean

/-- Lower corner bound: if `a ∈ [xl, xu]` and `b ∈ [yl, yu]` then `a * b` is
at least the smallest of the four corner products. -/
theorem mul_corners_le {a b xl xu yl yu : ℝ}
    (hx1 : xl ≤ a) (hx2 : a ≤ xu) (hy1 : yl ≤ b) (hy2 : b ≤ yu) :
    min (min (xl * yl) (xl * yu)) (min (xu * yl) (xu * yu)) ≤ a * b := by
  rcases le_total 0 b with hb | hb
  · -- 0 ≤ b: a * b ≥ xl * b, and xl * b is over a corner of the xl row
    refine le_trans (le_trans (min_le_left _ _) ?_)
      (mul_le_mul_of_nonneg_right hx1 hb)
    rcases le_total 0 xl with h | h
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy1 h)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy2 h)
  · -- b ≤ 0: a * b ≥ xu * b, and xu * b is over a corner of the xu row
    refine le_trans (le_trans (min_le_right _ _) ?_)
      (mul_le_mul_of_nonpos_right hx2 hb)
    rcases le_total 0 xu with h | h
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy1 h)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy2 h)

/-- Upper corner bound: if `a ∈ [xl, xu]` and `b ∈ [yl, yu]` then `a * b` is
at most the largest of the four corner products. -/
theorem le_mul_corners {a b xl xu yl yu : ℝ}
    (hx1 : xl ≤ a) (hx2 : a ≤ xu) (hy1 : yl ≤ b) (hy2 : b ≤ yu) :
    a * b ≤ max (max (xl * yl) (xl * yu)) (max (xu * yl) (xu * yu)) := by
  rcases le_total 0 b with hb | hb
  · -- 0 ≤ b: a * b ≤ xu * b, bounded by a corner of the xu row
    refine le_trans (mul_le_mul_of_nonneg_right hx2 hb)
      (le_trans ?_ (le_max_right _ _))
    rcases le_total 0 xu with h | h
    · exact le_trans (mul_le_mul_of_nonneg_left hy2 h) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hy1 h) (le_max_left _ _)
  · -- b ≤ 0: a * b ≤ xl * b, bounded by a corner of the xl row
    refine le_trans (mul_le_mul_of_nonpos_right hx1 hb)
      (le_trans ?_ (le_max_left _ _))
    rcases le_total 0 xl with h | h
    · exact le_trans (mul_le_mul_of_nonneg_left hy2 h) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hy1 h) (le_max_left _ _)

/-- A closed rational interval `[lo, hi]`, the certified enclosure primitive. -/
structure Interval where
  lo : ℚ
  hi : ℚ
  le : lo ≤ hi
  deriving Repr, DecidableEq

namespace Interval

/-- The set of reals an interval encloses. -/
def contains (x : Interval) (r : ℝ) : Prop :=
  (x.lo : ℝ) ≤ r ∧ r ≤ (x.hi : ℝ)

/-- The degenerate interval `[q, q]`. -/
def exact (q : ℚ) : Interval :=
  { lo := q, hi := q, le := le_refl q }

theorem contains_exact (q : ℚ) : (exact q).contains (q : ℝ) :=
  ⟨le_refl _, le_refl _⟩

def add (x y : Interval) : Interval :=
  { lo := x.lo + y.lo,
    hi := x.hi + y.hi,
    le := add_le_add x.le y.le }

theorem contains_add {x y : Interval} {a b : ℝ}
    (hx : x.contains a) (hy : y.contains b) : (x.add y).contains (a + b) := by
  refine ⟨?_, ?_⟩ <;> simp only [add] <;> push_cast
  · exact add_le_add hx.1 hy.1
  · exact add_le_add hx.2 hy.2

def neg (x : Interval) : Interval :=
  { lo := -x.hi,
    hi := -x.lo,
    le := neg_le_neg x.le }

theorem contains_neg {x : Interval} {a : ℝ}
    (hx : x.contains a) : x.neg.contains (-a) := by
  refine ⟨?_, ?_⟩ <;> simp only [neg] <;> push_cast
  · exact neg_le_neg hx.2
  · exact neg_le_neg hx.1

def sub (x y : Interval) : Interval :=
  x.add y.neg

theorem contains_sub {x y : Interval} {a b : ℝ}
    (hx : x.contains a) (hy : y.contains b) : (x.sub y).contains (a - b) :=
  sub_eq_add_neg a b ▸ contains_add hx (contains_neg hy)

/-- Interval product: the enclosure is the min/max of the four corner
products, which is sound in every sign configuration (`mul_corners_le`,
`le_mul_corners`). -/
def mul (x y : Interval) : Interval :=
  { lo := min (min (x.lo * y.lo) (x.lo * y.hi)) (min (x.hi * y.lo) (x.hi * y.hi)),
    hi := max (max (x.lo * y.lo) (x.lo * y.hi)) (max (x.hi * y.lo) (x.hi * y.hi)),
    le := le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (le_max_left _ _) (le_max_left _ _)) }

theorem contains_mul {x y : Interval} {a b : ℝ}
    (hx : x.contains a) (hy : y.contains b) : (x.mul y).contains (a * b) := by
  refine ⟨?_, ?_⟩ <;> simp only [mul] <;> push_cast
  · exact mul_corners_le hx.1 hx.2 hy.1 hy.2
  · exact le_mul_corners hx.1 hx.2 hy.1 hy.2

end Interval

/-- An axis-aligned rational rectangle in `ℂ`: certified enclosures for the
real and imaginary parts. -/
structure ComplexInterval where
  re : Interval
  im : Interval
  deriving Repr, DecidableEq

namespace ComplexInterval

/-- The set of complex numbers a rectangle encloses. -/
def contains (x : ComplexInterval) (z : ℂ) : Prop :=
  x.re.contains z.re ∧ x.im.contains z.im

/-- The degenerate rectangle `{q + r*I}`. -/
def exact (q r : ℚ) : ComplexInterval :=
  { re := Interval.exact q, im := Interval.exact r }

theorem contains_exact (q r : ℚ) :
    (exact q r).contains ⟨(q : ℝ), (r : ℝ)⟩ :=
  ⟨Interval.contains_exact q, Interval.contains_exact r⟩

theorem contains_zero : (exact 0 0).contains 0 := by
  constructor <;> simp [exact, Interval.contains, Interval.exact]

def add (x y : ComplexInterval) : ComplexInterval :=
  { re := x.re.add y.re, im := x.im.add y.im }

theorem contains_add {x y : ComplexInterval} {z w : ℂ}
    (hx : x.contains z) (hy : y.contains w) : (x.add y).contains (z + w) :=
  ⟨Interval.contains_add hx.1 hy.1, Interval.contains_add hx.2 hy.2⟩

def neg (x : ComplexInterval) : ComplexInterval :=
  { re := x.re.neg, im := x.im.neg }

theorem contains_neg {x : ComplexInterval} {z : ℂ}
    (hx : x.contains z) : x.neg.contains (-z) :=
  ⟨Interval.contains_neg hx.1, Interval.contains_neg hx.2⟩

def sub (x y : ComplexInterval) : ComplexInterval :=
  { re := x.re.sub y.re, im := x.im.sub y.im }

theorem contains_sub {x y : ComplexInterval} {z w : ℂ}
    (hx : x.contains z) (hy : y.contains w) : (x.sub y).contains (z - w) :=
  ⟨Interval.contains_sub hx.1 hy.1, Interval.contains_sub hx.2 hy.2⟩

/-- Complex product, routed through the real layer:
`(z*w).re = z.re*w.re − z.im*w.im` and `(z*w).im = z.re*w.im + z.im*w.re`. -/
def mul (x y : ComplexInterval) : ComplexInterval :=
  { re := (x.re.mul y.re).sub (x.im.mul y.im),
    im := (x.re.mul y.im).add (x.im.mul y.re) }

theorem contains_mul {x y : ComplexInterval} {z w : ℂ}
    (hx : x.contains z) (hy : y.contains w) : (x.mul y).contains (z * w) := by
  refine ⟨?_, ?_⟩
  · have h := Interval.contains_sub
      (Interval.contains_mul hx.1 hy.1) (Interval.contains_mul hx.2 hy.2)
    simpa [mul, Complex.mul_re] using h
  · have h := Interval.contains_add
      (Interval.contains_mul hx.1 hy.2) (Interval.contains_mul hx.2 hy.1)
    simpa [mul, Complex.mul_im] using h

end ComplexInterval

end ZetaLean

end

section

/-!
# Certified interval `exp` and `log`

The first stone of rung 3's numeric half.  `ZetaLean/DHZeroCriterion.lean`
reduced the Davenport-Heilbronn theorem to two interval inequalities about
`DH`; discharging them inside the kernel requires evaluating terms
`n^{-s} = exp(-s·log n)` with certified enclosures.  This file supplies the
real elementary functions that evaluation is made of, on the `Interval`
layer of `ZetaLean/Rigor.lean`:

* `Interval.exp1`, certified `exp` on intervals inside `[-1, 1]`: Taylor
  partial sums at the rational endpoints, inflated by the Lagrange remainder
  of Mathlib's `Real.exp_bound`, tightened by monotonicity (endpoints
  suffice; no interval Taylor needed).
* `Interval.expI`: `exp` on intervals inside `[-2^k, 2^k]`, by `k`
  halvings and certified squarings (`exp t = exp(t/2)²`).
* `Interval.log1`: certified `log` on intervals inside `(0, 2)`, from the
  alternating series bound `Real.abs_log_sub_add_sum_range_le`, again
  tightened by monotonicity.
* `Interval.log2I`: an enclosure of `log 2 = -log(1/2)`, the anchor for
  extending `log1` to all positive rationals by binary reduction
  (`log q = k·log 2 + log(q/2^k)`, future work).

Every operation returns an interval together with a containment theorem; the
smoke tests at the bottom (`exp_one_gt`, …) kernel-check concrete digits of
`e` and `log 2` end-to-end, which is the point: the same pipeline, pointed
at `DH`, is what will eventually discharge the two hypotheses of
`davenport_heilbronn_of_certified_disk`.
-/

namespace ZetaLean.Interval

open Finset

/-! ### Certified `exp` on `[-1, 1]` -/

/-- Rational Taylor partial sum of `exp`. -/
def expSum (n : ℕ) (q : ℚ) : ℚ :=
  ∑ i ∈ Finset.range n, q ^ i / i.factorial

/-- Rational Lagrange remainder bound, matching `Real.exp_bound`. -/
def expRem (n : ℕ) (q : ℚ) : ℚ :=
  |q| ^ n * ((n + 1) / (n.factorial * n))

private lemma expSum_cast (n : ℕ) (q : ℚ) :
    ((expSum n q : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (q : ℝ) ^ i / i.factorial := by
  unfold expSum
  push_cast
  rfl

private lemma expRem_cast (n : ℕ) (q : ℚ) :
    ((expRem n q : ℚ) : ℝ) = |(q : ℝ)| ^ n * ((n + 1) / (n.factorial * n)) := by
  unfold expRem
  push_cast
  rfl

/-- Taylor lower bound for `exp` at a rational point. -/
theorem exp_lower {n : ℕ} (hn : 0 < n) {q : ℚ} (hq : |q| ≤ 1) :
    ((expSum n q - expRem n q : ℚ) : ℝ) ≤ Real.exp q := by
  have hq' : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq
  have h := Real.exp_bound hq' hn
  have h1 := (abs_sub_le_iff.mp h).1
  have h2 := (abs_sub_le_iff.mp h).2
  push_cast
  rw [expSum_cast, expRem_cast]
  have hsucc : (n.succ : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hsucc] at h1 h2
  linarith

/-- Taylor upper bound for `exp` at a rational point. -/
theorem exp_upper {n : ℕ} (hn : 0 < n) {q : ℚ} (hq : |q| ≤ 1) :
    Real.exp q ≤ ((expSum n q + expRem n q : ℚ) : ℝ) := by
  have hq' : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq
  have h := Real.exp_bound hq' hn
  have h1 := (abs_sub_le_iff.mp h).1
  have h2 := (abs_sub_le_iff.mp h).2
  push_cast
  rw [expSum_cast, expRem_cast]
  have hsucc : (n.succ : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hsucc] at h1 h2
  linarith

/-- Certified `exp` on an interval inside `[-1, 1]`: Taylor at the two
endpoints plus monotonicity.  The `max` in `hi` only discharges the
`lo ≤ hi` obligation; soundness never routes through it. -/
def exp1 (n : ℕ) (x : Interval) : Interval :=
  { lo := expSum n x.lo - expRem n x.lo,
    hi := max (expSum n x.hi + expRem n x.hi) (expSum n x.lo - expRem n x.lo),
    le := le_max_right _ _ }

theorem contains_exp1 {n : ℕ} (hn : 0 < n) {x : Interval} {t : ℝ}
    (hx : x.contains t) (hlo : -1 ≤ x.lo) (hhi : x.hi ≤ 1) :
    (exp1 n x).contains (Real.exp t) := by
  have hqlo : |x.lo| ≤ 1 := abs_le.mpr ⟨hlo, x.le.trans hhi⟩
  have hqhi : |x.hi| ≤ 1 := abs_le.mpr ⟨hlo.trans x.le, hhi⟩
  refine ⟨?_, ?_⟩
  · exact (exp_lower hn hqlo).trans (Real.exp_le_exp.mpr hx.1)
  · have h2 : Real.exp t ≤ ((expSum n x.hi + expRem n x.hi : ℚ) : ℝ) :=
      (Real.exp_le_exp.mpr hx.2).trans (exp_upper hn hqhi)
    refine h2.trans ?_
    change ((expSum n x.hi + expRem n x.hi : ℚ) : ℝ) ≤ ((exp1 n x).hi : ℝ)
    rw [exp1, Rat.cast_max]
    exact le_max_left _ _

/-! ### Range extension by halving and squaring -/

/-- Exact halving (tighter than routing through `mul`). -/
def halve (x : Interval) : Interval :=
  { lo := x.lo / 2, hi := x.hi / 2,
    le := by have := x.le; linarith }

theorem contains_halve {x : Interval} {t : ℝ} (hx : x.contains t) :
    x.halve.contains (t / 2) := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨?_, ?_⟩ <;> simp only [halve] <;> push_cast <;> linarith

/-- Certified `exp` on an interval inside `[-2^k, 2^k]`: halve `k` times
into `[-1, 1]`, take `exp1`, square back up (`exp t = exp(t/2)²`). -/
def expI (n : ℕ) : ℕ → Interval → Interval
  | 0, x => exp1 n x
  | k + 1, x =>
    let y := expI n k x.halve
    y.mul y

/-! ### Certified `log` on `(0, 2)` -/

/-- Rational partial sum of the series for `-log(1-q)`. -/
def logSum (n : ℕ) (q : ℚ) : ℚ :=
  ∑ i ∈ Finset.range n, q ^ (i + 1) / (i + 1)

/-- Rational tail bound, matching `Real.abs_log_sub_add_sum_range_le`. -/
def logRem (n : ℕ) (q : ℚ) : ℚ :=
  |q| ^ (n + 1) / (1 - |q|)

private lemma logSum_cast (n : ℕ) (q : ℚ) :
    ((logSum n q : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (q : ℝ) ^ (i + 1) / (i + 1) := by
  unfold logSum
  push_cast
  rfl

private lemma logRem_cast (n : ℕ) (q : ℚ) :
    ((logRem n q : ℚ) : ℝ) = |(q : ℝ)| ^ (n + 1) / (1 - |(q : ℝ)|) := by
  unfold logRem
  push_cast
  rfl

/-- Series lower bound for `log (1 - q)` at a rational point. -/
theorem log_one_sub_lower {n : ℕ} {q : ℚ} (hq : |q| < 1) :
    ((-logSum n q - logRem n q : ℚ) : ℝ) ≤ Real.log (1 - q) := by
  have hq' : |(q : ℝ)| < 1 := by exact_mod_cast hq
  have h := Real.abs_log_sub_add_sum_range_le hq' n
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  push_cast
  rw [logSum_cast, logRem_cast]
  linarith

/-- Series upper bound for `log (1 - q)` at a rational point. -/
theorem log_one_sub_upper {n : ℕ} {q : ℚ} (hq : |q| < 1) :
    Real.log (1 - q) ≤ ((-logSum n q + logRem n q : ℚ) : ℝ) := by
  have hq' : |(q : ℝ)| < 1 := by exact_mod_cast hq
  have h := Real.abs_log_sub_add_sum_range_le hq' n
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  push_cast
  rw [logSum_cast, logRem_cast]
  linarith

/-- Certified `log` on an interval inside `(0, 2)`: the series for
`log(1-x)` at the endpoints `x = 1 - lo`, `x = 1 - hi`, plus monotonicity. -/
def log1 (n : ℕ) (x : Interval) : Interval :=
  { lo := -logSum n (1 - x.lo) - logRem n (1 - x.lo),
    hi := max (-logSum n (1 - x.hi) + logRem n (1 - x.hi))
      (-logSum n (1 - x.lo) - logRem n (1 - x.lo)),
    le := le_max_right _ _ }

theorem contains_log1 {n : ℕ} {x : Interval} {t : ℝ}
    (hx : x.contains t) (hlo : 0 < x.lo) (hhi : x.hi < 2) :
    (log1 n x).contains (Real.log t) := by
  have hlo2 : x.lo < 2 := lt_of_le_of_lt x.le hhi
  have hhi0 : 0 < x.hi := lt_of_lt_of_le hlo x.le
  have hq1 : |(1 - x.lo : ℚ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hq2 : |(1 - x.hi : ℚ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by exact_mod_cast hlo) hx.1
  have hxlo : (0 : ℝ) < (x.lo : ℝ) := by exact_mod_cast hlo
  have hxhi : (0 : ℝ) < (x.hi : ℝ) := by exact_mod_cast hhi0
  have hcast_lo : (1 : ℝ) - ((1 - x.lo : ℚ) : ℝ) = (x.lo : ℝ) := by push_cast; ring
  have hcast_hi : (1 : ℝ) - ((1 - x.hi : ℚ) : ℝ) = (x.hi : ℝ) := by push_cast; ring
  refine ⟨?_, ?_⟩
  · have h1 := log_one_sub_lower (n := n) hq1
    rw [hcast_lo] at h1
    exact h1.trans ((Real.log_le_log_iff hxlo ht0).mpr hx.1)
  · have h2 := log_one_sub_upper (n := n) hq2
    rw [hcast_hi] at h2
    have h3 : Real.log t ≤ ((-logSum n (1 - x.hi) + logRem n (1 - x.hi) : ℚ) : ℝ) :=
      ((Real.log_le_log_iff ht0 hxhi).mpr hx.2).trans h2
    refine h3.trans ?_
    change _ ≤ (((log1 n x).hi : ℚ) : ℝ)
    rw [log1, Rat.cast_max]
    exact le_max_left _ _

/-- An enclosure of `log 2 = -log(1/2)`. -/
def log2I (n : ℕ) : Interval :=
  (log1 n (Interval.exact (1 / 2))).neg

theorem contains_log2I (n : ℕ) : (log2I n).contains (Real.log 2) := by
  have h := contains_log1 (n := n) (Interval.contains_exact (1 / 2))
    (by norm_num [Interval.exact]) (by norm_num [Interval.exact])
  have h2 := Interval.contains_neg h
  rw [show -Real.log ((1 / 2 : ℚ) : ℝ) = Real.log 2 by
    rw [← Real.log_inv]; norm_num] at h2
  exact h2

/-! ### `log` of any positive rational -/

/-- Certified `log q` for a positive rational, by the binary reduction the
module docstring promised: `log q = k·log 2 + log (q / 2^k)`, with the second
summand landed in the domain of `log1`.  The caller picks `k`;
`contains_logQ` demands exactly the side conditions that make the choice
correct, and both are `norm_num`-decidable at any concrete call site. -/
def logQ (n k : ℕ) (q : ℚ) : Interval :=
  ((Interval.exact (k : ℚ)).mul (log2I n)).add (log1 n (Interval.exact (q / 2 ^ k)))

theorem contains_logQ {n k : ℕ} {q : ℚ} (h0 : 0 < q / 2 ^ k) (h2 : q / 2 ^ k < 2) :
    (logQ n k q).contains (Real.log q) := by
  have h2k : (0 : ℚ) < 2 ^ k := by positivity
  have hq0 : (0 : ℚ) < q := by
    have := mul_pos h0 h2k
    rwa [div_mul_cancel₀ _ h2k.ne'] at this
  have hid : Real.log q = (k : ℝ) * Real.log 2 + Real.log ((q : ℝ) / 2 ^ k) := by
    rw [Real.log_div (by exact_mod_cast hq0.ne') (by positivity), Real.log_pow]
    ring
  have hA := Interval.contains_mul (Interval.contains_exact (k : ℚ)) (contains_log2I n)
  have hB := contains_log1 (n := n) (Interval.contains_exact (q / 2 ^ k)) h0 h2
  have hC := Interval.contains_add hA hB
  have hcast : ((q / 2 ^ k : ℚ) : ℝ) = (q : ℝ) / 2 ^ k := by push_cast; ring
  rw [hcast] at hC
  rw [hid, show ((k : ℝ)) = (((k : ℚ) : ℝ)) by push_cast; rfl]
  exact hC

/-! ### Smoke tests: kernel-checked digits of `e` and `log 2`

These are the end-to-end proof that the pipeline computes: the same
machinery, pointed at `DH`'s Dirichlet terms, is what will discharge the
hypotheses of `davenport_heilbronn_of_certified_disk`. -/

theorem exp_one_gt : (2.71828 : ℝ) < Real.exp 1 := by
  obtain ⟨h1, -⟩ := contains_exp1 (n := 10) (by norm_num) (x := Interval.exact 1)
    (Interval.contains_exact 1) (by norm_num [Interval.exact]) (by norm_num [Interval.exact])
  push_cast at h1
  refine lt_of_lt_of_le ?_ h1
  norm_num [exp1, Interval.exact, expSum, expRem, Finset.sum_range_succ, Nat.factorial]

end ZetaLean.Interval

end

section

/-
Copyright (c) 2026 Thomas Lince. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Thomas Lince
-/

/-!
# Certified complex `exp`, and the Dirichlet term `n^{-s}`

The second and third stones of rung 3's numeric half.  `IntervalExp.lean`
certified the real elementary functions; this file lifts `exp` to `ℂ` on the
`ComplexInterval` layer of `ZetaLean/Rigor.lean` and then ties the Dirichlet
term `n^{-s} = exp(-s · log n)` to a kernel-checked enclosure, the gap
`ZetaLean/OracleDH.lean` names as “nothing here is kernel-checked about
`n^{-s}` itself”.

* `ComplexInterval.expSumC`: the Taylor partial sum `∑_{i<n} z^i/i!` as
  rectangle arithmetic, sound by induction from `Rigor.lean`.
* `ComplexInterval.expSmall`, `exp` on a box with `normBound ≤ 1`: the
  Taylor sum inflated by the Lagrange-style remainder of Mathlib's
  `Complex.exp_bound`.  Since `exp(it)` has real part `cos t` and imaginary
  part `sin t`, this is simultaneously certified sin/cos, no separate
  trigonometric development is needed.
* `ComplexInterval.expC`: `exp` on a box with `normBound ≤ 2^k`, by `k`
  halvings and certified squarings (`exp z = exp(z/2)²`), mirroring
  `Interval.expI`.
* `ComplexInterval.dirichletTerm`: the enclosure of `m^{-s}` for natural
  `m ≥ 1` and rational `s`, composed from `Interval.logQ` and `expC` through
  Mathlib's `cpow_def_of_ne_zero` bridge.  `contains_dirichletTerm` is the
  theorem the oracle could not fake: the box is computed by kernel-reducible
  rational arithmetic and provably contains `(m : ℂ) ^ (-s)`.

What remains open of rung 3 Phase B after this file: the tail bound for the
analytic continuation (the series does not converge absolutely at
`Re s ≈ 0.808`; see the note at the bottom of `OracleDH.lean`), and the
assembly of the two disk inequalities of
`davenport_heilbronn_of_certified_disk` from term enclosures.

The smoke tests kernel-check digits of `cos 1`, `sin 1` and `cos 2`
end-to-end through the complex pipeline.
-/

namespace ZetaLean

/-- `|t| ≤ max |lo| |hi|` for `t ∈ [lo, hi]`: the endpoint bound that turns
interval containment into a norm bound. -/
private theorem abs_le_max_abs_endpoints {lo t hi : ℝ} (h1 : lo ≤ t) (h2 : t ≤ hi) :
    |t| ≤ max |lo| |hi| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · calc -(max |lo| |hi|) ≤ -|lo| := neg_le_neg (le_max_left _ _)
      _ ≤ lo := neg_abs_le lo
      _ ≤ t := h1
  · calc t ≤ hi := h2
      _ ≤ |hi| := le_abs_self hi
      _ ≤ max |lo| |hi| := le_max_right _ _

namespace ComplexInterval

open Finset

/-! ### Powers, rational scaling, Taylor partial sums -/

/-- Interval power by iterated corner multiplication. -/
def powI (x : ComplexInterval) : ℕ → ComplexInterval
  | 0 => exact 1 0
  | m + 1 => (powI x m).mul x

theorem contains_powI {x : ComplexInterval} {z : ℂ} (hx : x.contains z) :
    ∀ m, (powI x m).contains (z ^ m)
  | 0 => by
    rw [pow_zero]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      norm_num [powI, exact, Interval.exact, Interval.contains]
  | m + 1 => by
    rw [pow_succ]
    exact contains_mul (contains_powI hx m) hx

/-- Scale a box by a rational scalar (viewed in `ℂ` through `ℝ`). -/
def smulQ (q : ℚ) (x : ComplexInterval) : ComplexInterval :=
  (exact q 0).mul x

theorem contains_smulQ {q : ℚ} {x : ComplexInterval} {z : ℂ} (hx : x.contains z) :
    (smulQ q x).contains ((((q : ℚ) : ℝ) : ℂ) * z) := by
  have hq : (exact q 0).contains (((q : ℝ) : ℂ)) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      norm_num [exact, Interval.exact, Interval.contains]
  exact contains_mul hq hx

/-- The Taylor partial sum `∑_{i<m} z^i / i!` as rectangle arithmetic. -/
def expSumC (x : ComplexInterval) : ℕ → ComplexInterval
  | 0 => exact 0 0
  | m + 1 => (expSumC x m).add (smulQ (1 / m.factorial) (powI x m))

theorem contains_expSumC {x : ComplexInterval} {z : ℂ} (hx : x.contains z) :
    ∀ m, (expSumC x m).contains (∑ i ∈ range m, z ^ i / i.factorial)
  | 0 => by simpa [expSumC] using contains_zero
  | m + 1 => by
    rw [Finset.sum_range_succ]
    have h := contains_smulQ (q := 1 / m.factorial) (contains_powI hx m)
    rw [show ((((1 / m.factorial : ℚ) : ℝ)) : ℂ) * z ^ m = z ^ m / m.factorial by
      push_cast; ring] at h
    exact contains_add (contains_expSumC hx m) h

/-! ### Norm bound and remainder inflation -/

/-- A rational bound on `‖z‖` valid for every `z` in the box: endpoint bounds
per component, combined by the triangle inequality `‖z‖ ≤ |re z| + |im z|`. -/
def normBound (x : ComplexInterval) : ℚ :=
  max |x.re.lo| |x.re.hi| + max |x.im.lo| |x.im.hi|

theorem norm_le_normBound {x : ComplexInterval} {z : ℂ} (hx : x.contains z) :
    ‖z‖ ≤ (normBound x : ℝ) := by
  have hre : |z.re| ≤ ((max |x.re.lo| |x.re.hi| : ℚ) : ℝ) := by
    push_cast
    exact abs_le_max_abs_endpoints hx.1.1 hx.1.2
  have him : |z.im| ≤ ((max |x.im.lo| |x.im.hi| : ℚ) : ℝ) := by
    push_cast
    exact abs_le_max_abs_endpoints hx.2.1 hx.2.2
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ _ := add_le_add hre him
    _ = ((normBound x : ℚ) : ℝ) := by rw [normBound]; push_cast; ring

/-- Widen a box by `|r|` in every direction. -/
def inflate (x : ComplexInterval) (r : ℚ) : ComplexInterval :=
  { re := { lo := x.re.lo - |r|, hi := x.re.hi + |r|,
            le := by have h1 := x.re.le; have h2 := abs_nonneg r; linarith },
    im := { lo := x.im.lo - |r|, hi := x.im.hi + |r|,
            le := by have h1 := x.im.le; have h2 := abs_nonneg r; linarith } }

/-- Soundness of `inflate`: if the box contains `z` and `‖w - z‖ ≤ r`, the
inflated box contains `w`. -/
theorem contains_inflate {x : ComplexInterval} {z w : ℂ} {r : ℚ}
    (hx : x.contains z) (hw : ‖w - z‖ ≤ (r : ℝ)) : (x.inflate r).contains w := by
  have hre : |w.re - z.re| ≤ |(r : ℝ)| :=
    calc |w.re - z.re| = |(w - z).re| := by rw [Complex.sub_re]
      _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
      _ ≤ (r : ℝ) := hw
      _ ≤ |(r : ℝ)| := le_abs_self _
  have him : |w.im - z.im| ≤ |(r : ℝ)| :=
    calc |w.im - z.im| = |(w - z).im| := by rw [Complex.sub_im]
      _ ≤ ‖w - z‖ := Complex.abs_im_le_norm _
      _ ≤ (r : ℝ) := hw
      _ ≤ |(r : ℝ)| := le_abs_self _
  obtain ⟨hre1, hre2⟩ := abs_le.mp hre
  obtain ⟨him1, him2⟩ := abs_le.mp him
  obtain ⟨⟨ha, hb⟩, hc, hd⟩ := hx
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [inflate] <;> push_cast <;> linarith

/-! ### `exp` on a small box, then on any box by halving and squaring -/

/-- Certified `exp` on a box with `normBound ≤ 1`: Taylor sum plus the
remainder of `Complex.exp_bound`, which is monotone in `‖z‖` and therefore
bounded by the same expression in `normBound`. -/
def expSmall (n : ℕ) (x : ComplexInterval) : ComplexInterval :=
  (expSumC x n).inflate (normBound x ^ n * ((n + 1) / (n.factorial * n)))

theorem contains_expSmall {n : ℕ} (hn : 0 < n) {x : ComplexInterval} {z : ℂ}
    (hx : x.contains z) (hb : normBound x ≤ 1) :
    (expSmall n x).contains (Complex.exp z) := by
  have hzb : ‖z‖ ≤ (normBound x : ℝ) := norm_le_normBound hx
  have hz1 : ‖z‖ ≤ 1 := hzb.trans (by exact_mod_cast hb)
  have h := Complex.exp_bound hz1 hn
  refine contains_inflate (contains_expSumC hx n) (h.trans ?_)
  have h1 : ‖z‖ ^ n ≤ (normBound x : ℝ) ^ n :=
    pow_le_pow_left₀ (norm_nonneg z) hzb n
  have h2 : (0 : ℝ) ≤ (n.succ : ℝ) * ((n.factorial * n : ℝ))⁻¹ := by positivity
  calc ‖z‖ ^ n * ((n.succ : ℝ) * ((n.factorial * n : ℝ))⁻¹)
      ≤ (normBound x : ℝ) ^ n * ((n.succ : ℝ) * ((n.factorial * n : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = ((normBound x ^ n * ((n + 1) / (n.factorial * n)) : ℚ) : ℝ) := by
        push_cast [Nat.succ_eq_add_one]
        ring

/-- Componentwise exact halving. -/
def halveC (x : ComplexInterval) : ComplexInterval :=
  { re := x.re.halve, im := x.im.halve }

theorem contains_halveC {x : ComplexInterval} {z : ℂ} (hx : x.contains z) :
    (halveC x).contains (z / 2) := by
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  constructor
  · rw [show (z / 2).re = z.re / 2 by rw [h2, Complex.div_ofReal_re]]
    exact Interval.contains_halve hx.1
  · rw [show (z / 2).im = z.im / 2 by rw [h2, Complex.div_ofReal_im]]
    exact Interval.contains_halve hx.2

theorem normBound_halveC (x : ComplexInterval) :
    normBound (halveC x) = normBound x / 2 := by
  simp only [normBound, halveC, Interval.halve, abs_div, abs_two]
  rw [max_div_div_right (by norm_num : (0 : ℚ) ≤ 2),
    max_div_div_right (by norm_num : (0 : ℚ) ≤ 2)]
  ring

/-- Certified `exp` on a box with `normBound ≤ 2^k`: halve `k` times into
the domain of `expSmall`, square back up (`exp z = exp(z/2)²`). -/
def expC (n : ℕ) : ℕ → ComplexInterval → ComplexInterval
  | 0, x => expSmall n x
  | k + 1, x =>
    let y := expC n k (halveC x)
    y.mul y

theorem contains_expC (n : ℕ) (hn : 0 < n) :
    ∀ (k : ℕ) (x : ComplexInterval) (z : ℂ), x.contains z →
      normBound x ≤ 2 ^ k → (expC n k x).contains (Complex.exp z)
  | 0, x, z, hx, hb => by
    exact contains_expSmall hn hx (by simpa using hb)
  | k + 1, x, z, hx, hb => by
    have hy : (expC n k (halveC x)).contains (Complex.exp (z / 2)) := by
      refine contains_expC n hn k (halveC x) (z / 2) (contains_halveC hx) ?_
      rw [normBound_halveC]
      rw [pow_succ] at hb
      linarith
    have h := contains_mul hy hy
    rwa [show Complex.exp (z / 2) * Complex.exp (z / 2) = Complex.exp z by
      rw [← Complex.exp_add]; ring_nf] at h

/-! ### The Dirichlet term `m^{-s}` -/

/-- The enclosure of `m^{-s}`: `logQ` for `log m`, a corner product with the
exact rectangle for `-s`, and `expC` on the result.  `kL` steers the log
reduction (`m / 2^kL ∈ (0, 2)`), `kE` the exp range reduction
(`normBound ≤ 2^kE`); both side conditions are hypotheses of the containment
theorem, decidable by `norm_num` at any concrete call site. -/
def dirichletTerm (n kL kE : ℕ) (m : ℕ) (sre sim : ℚ) : ComplexInterval :=
  expC n kE ((exact (-sre) (-sim)).mul
    { re := Interval.logQ n kL (m : ℚ), im := Interval.exact 0 })

/-- **The oracle gap, closed for individual terms**: the box computed by
`dirichletTerm` provably contains `(m : ℂ) ^ (-s)`.  Every arithmetic step
is kernel-reducible rational interval arithmetic; the analytic inputs are
Mathlib's `Complex.exp_bound`, the `log` series bound, and the `cpow`
definition, no step is an oracle claim. -/
theorem contains_dirichletTerm {n kL kE : ℕ} (hn : 0 < n) {m : ℕ} (hm : 0 < m)
    {sre sim : ℚ}
    (h0 : 0 < (m : ℚ) / 2 ^ kL) (h2 : (m : ℚ) / 2 ^ kL < 2)
    (hb : normBound ((exact (-sre) (-sim)).mul
      { re := Interval.logQ n kL (m : ℚ), im := Interval.exact 0 }) ≤ 2 ^ kE) :
    (dirichletTerm n kL kE m sre sim).contains
      ((m : ℂ) ^ (-(⟨(sre : ℝ), (sim : ℝ)⟩ : ℂ))) := by
  -- the log box contains `log m`, viewed in `ℂ`
  have hlogQ := Interval.contains_logQ (n := n) (k := kL) (q := (m : ℚ)) h0 h2
  rw [show (((m : ℚ) : ℝ)) = ((m : ℕ) : ℝ) by push_cast; rfl] at hlogQ
  have hL : ({ re := Interval.logQ n kL (m : ℚ), im := Interval.exact 0 } :
      ComplexInterval).contains ((Real.log m : ℝ) : ℂ) := by
    constructor
    · rw [Complex.ofReal_re]; exact hlogQ
    · rw [Complex.ofReal_im]; norm_num [Interval.contains, Interval.exact]
  -- the exact rectangle contains `-s`
  have hs : (exact (-sre) (-sim)).contains (-(⟨(sre : ℝ), (sim : ℝ)⟩ : ℂ)) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      norm_num [exact, Interval.exact, Interval.contains, Complex.neg_re, Complex.neg_im]
  -- multiply and exponentiate
  have hexp := contains_expC n hn kE _ _ (contains_mul hs hL) hb
  -- bridge to `cpow`
  have hm0 : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [show ((m : ℂ) ^ (-(⟨(sre : ℝ), (sim : ℝ)⟩ : ℂ))) =
      Complex.exp (-(⟨(sre : ℝ), (sim : ℝ)⟩ : ℂ) * ((Real.log m : ℝ) : ℂ)) by
    rw [Complex.cpow_def_of_ne_zero hm0,
      show Complex.log ((m : ℕ) : ℂ) = ((Real.log m : ℝ) : ℂ) by
        rw [show ((m : ℕ) : ℂ) = (((m : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_log (by positivity : (0 : ℝ) ≤ ((m : ℕ) : ℝ))]
    , mul_comm]]
  exact hexp

/-! ### Outward rounding

Exact rational interval arithmetic doubles digit counts at every squaring:
one Dirichlet term at the oracle point, evaluated without rounding, has
560000-bit endpoints.  `coarsen` is the primitive Arb has and the exact
layer lacked: round the endpoints outward to `p` dyadic bits.  Containment
is preserved, the box only grows, by at most `2^{-p}` per side. -/

/-- Round an interval's endpoints outward to `p` dyadic bits. -/
def _root_.ZetaLean.Interval.coarsen (p : ℕ) (x : Interval) : Interval :=
  { lo := (⌊x.lo * 2 ^ p⌋ : ℤ) / 2 ^ p,
    hi := (⌈x.hi * 2 ^ p⌉ : ℤ) / 2 ^ p,
    le := by
      have h2 : (0 : ℚ) < 2 ^ p := by positivity
      rw [div_le_div_iff_of_pos_right h2]
      calc ((⌊x.lo * 2 ^ p⌋ : ℤ) : ℚ) ≤ x.lo * 2 ^ p := Int.floor_le _
        _ ≤ x.hi * 2 ^ p := by nlinarith [x.le]
        _ ≤ ((⌈x.hi * 2 ^ p⌉ : ℤ) : ℚ) := Int.le_ceil _ }

theorem _root_.ZetaLean.Interval.contains_coarsen (p : ℕ) {x : Interval} {t : ℝ}
    (hx : x.contains t) : (x.coarsen p).contains t := by
  obtain ⟨h1, h2⟩ := hx
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  constructor
  · show (((⌊x.lo * 2 ^ p⌋ : ℤ) / 2 ^ p : ℚ) : ℝ) ≤ t
    rw [show (((⌊x.lo * 2 ^ p⌋ : ℤ) / 2 ^ p : ℚ) : ℝ)
        = ((⌊x.lo * 2 ^ p⌋ : ℤ) : ℝ) / 2 ^ p by push_cast; ring,
      div_le_iff₀ h2p]
    calc ((⌊x.lo * 2 ^ p⌋ : ℤ) : ℝ) ≤ ((x.lo * 2 ^ p : ℚ) : ℝ) := by
          exact_mod_cast Int.floor_le _
      _ = (x.lo : ℝ) * 2 ^ p := by push_cast; ring
      _ ≤ t * 2 ^ p := by nlinarith
  · show t ≤ (((⌈x.hi * 2 ^ p⌉ : ℤ) / 2 ^ p : ℚ) : ℝ)
    rw [show (((⌈x.hi * 2 ^ p⌉ : ℤ) / 2 ^ p : ℚ) : ℝ)
        = ((⌈x.hi * 2 ^ p⌉ : ℤ) : ℝ) / 2 ^ p by push_cast; ring,
      le_div_iff₀ h2p]
    calc t * 2 ^ p ≤ (x.hi : ℝ) * 2 ^ p := by nlinarith
      _ = ((x.hi * 2 ^ p : ℚ) : ℝ) := by push_cast; ring
      _ ≤ ((⌈x.hi * 2 ^ p⌉ : ℤ) : ℝ) := by exact_mod_cast Int.le_ceil _

/-- Componentwise outward rounding of a rectangle. -/
def coarsen (p : ℕ) (x : ComplexInterval) : ComplexInterval :=
  { re := x.re.coarsen p, im := x.im.coarsen p }

theorem contains_coarsen (p : ℕ) {x : ComplexInterval} {z : ℂ}
    (hx : x.contains z) : (x.coarsen p).contains z :=
  ⟨Interval.contains_coarsen p hx.1, Interval.contains_coarsen p hx.2⟩

/-- `expC` with outward rounding to `p` bits after every squaring, the
digit-growth-free evaluator.  Identical enclosure semantics, boxes wider by
at most `2^{-p}` per level. -/
def expCr (n p : ℕ) : ℕ → ComplexInterval → ComplexInterval
  | 0, x => (expSmall n x).coarsen p
  | k + 1, x =>
    let y := expCr n p k (halveC x)
    (y.mul y).coarsen p

theorem contains_expCr (n p : ℕ) (hn : 0 < n) :
    ∀ (k : ℕ) (x : ComplexInterval) (z : ℂ), x.contains z →
      normBound x ≤ 2 ^ k → (expCr n p k x).contains (Complex.exp z)
  | 0, x, z, hx, hb =>
    contains_coarsen p (contains_expSmall hn hx (by simpa using hb))
  | k + 1, x, z, hx, hb => by
    have hy : (expCr n p k (halveC x)).contains (Complex.exp (z / 2)) := by
      refine contains_expCr n p hn k (halveC x) (z / 2) (contains_halveC hx) ?_
      rw [normBound_halveC]
      rw [pow_succ] at hb
      linarith
    have h := contains_mul hy hy
    rw [show Complex.exp (z / 2) * Complex.exp (z / 2) = Complex.exp z by
      rw [← Complex.exp_add]; ring_nf] at h
    exact contains_coarsen p h

/-! ### The boxed-`s` Dirichlet term

The square-contour boundary segments range over sets of `s`, so the
enclosure must accept a rectangle for `s`, not only an exact point.  Same
pipeline; only the `-s` factor changes from an exact rectangle to `S.neg`. -/

/-- The enclosure of `m^{-s}` for every `s` in the box `S`, computed with
outward rounding to `p` bits (`expCr`) so endpoints stay `p`-bit dyadics
instead of doubling digits at every squaring. -/
def dirichletTermBox (n p kL kE : ℕ) (m : ℕ) (S : ComplexInterval) : ComplexInterval :=
  expCr n p kE (S.neg.mul { re := Interval.logQ n kL (m : ℚ), im := Interval.exact 0 })

/-! ### Separating the two Taylor orders

`dirichletTermBox` uses one order `n` for both series it runs: the logarithm
`Interval.logQ n kL m` and the exponential `expCr n p kE`.  Measured on plan v2's
worst grid site, that coupling is what makes the plan infeasible, and the two
orders want opposite things:

* The **width** is set almost entirely by the log.  `logRem n q ≈ q^{n+1}/(1-q)`
  with `q ≤ 1/2`, so at `n = 20` the log carries width `7.6e-6`, which `|s| ≈ 86`
  amplifies to `6.6e-4` and the squaring tower to `3.0e-3`.  Multiplied over the
  `5K` terms of one site that is a box width of `1.5` against a `β` of `0.038`,
  infeasible by a factor of 30, before any Lean is generated.  Raising `kE` or
  the coarsening precision does not touch it: at `kE = 18` and `p = 128` the
  final width is still `3.0e-3`.  Raising the log order does: `n = 28` gives
  `3.0e-8` and `n = 32` gives `1.9e-9`.
* The **literal size** is set almost entirely by the exponential.  `expSmall`
  forms `powI x i` up to `i = n`, so `n` multiplies the endpoint bit-width by
  `n`; that is where the “multi-thousand-bit rationals” that defeated one-shot
  `norm_num` evaluation come from.  The log's own endpoints are small and stay
  small, order 20 to 32 takes them from 91 to 158 bits.

So the orders are split.  `nLog` is raised until the width fits; `nExp` stays
small so the generated literals stay evaluable.  Nothing else changes: the two
series are independent and the containment proof is the same argument. -/

/-- `dirichletTermBox` with the logarithm's Taylor order separated from the
exponential's.  `dirichletTermBox n p kL kE m S` is the `nLog = nExp = n` case. -/
def dirichletTermBox2 (nLog nExp p kL kE : ℕ) (m : ℕ) (S : ComplexInterval) :
    ComplexInterval :=
  expCr nExp p kE (S.neg.mul { re := Interval.logQ nLog kL (m : ℚ), im := Interval.exact 0 })

theorem contains_dirichletTermBox2 {nLog nExp p kL kE : ℕ} (_hnL : 0 < nLog)
    (hnE : 0 < nExp) {m : ℕ} (hm : 0 < m) {S : ComplexInterval} {s : ℂ}
    (hS : S.contains s) (h0 : 0 < (m : ℚ) / 2 ^ kL) (h2 : (m : ℚ) / 2 ^ kL < 2)
    (hb : normBound (S.neg.mul
      { re := Interval.logQ nLog kL (m : ℚ), im := Interval.exact 0 }) ≤ 2 ^ kE) :
    (dirichletTermBox2 nLog nExp p kL kE m S).contains ((m : ℂ) ^ (-s)) := by
  have hlogQ := Interval.contains_logQ (n := nLog) (k := kL) (q := (m : ℚ)) h0 h2
  rw [show (((m : ℚ) : ℝ)) = ((m : ℕ) : ℝ) by push_cast; rfl] at hlogQ
  have hL : ({ re := Interval.logQ nLog kL (m : ℚ), im := Interval.exact 0 } :
      ComplexInterval).contains ((Real.log m : ℝ) : ℂ) := by
    constructor
    · rw [Complex.ofReal_re]; exact hlogQ
    · rw [Complex.ofReal_im]; norm_num [Interval.contains, Interval.exact]
  have hexp := contains_expCr nExp p hnE kE _ _ (contains_mul (contains_neg hS) hL) hb
  have hm0 : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [show ((m : ℂ) ^ (-s)) = Complex.exp (-s * ((Real.log m : ℝ) : ℂ)) by
    rw [Complex.cpow_def_of_ne_zero hm0,
      show Complex.log ((m : ℕ) : ℂ) = ((Real.log m : ℝ) : ℂ) by
        rw [show ((m : ℕ) : ℂ) = (((m : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_log (by positivity : (0 : ℝ) ≤ ((m : ℕ) : ℝ))]
    , mul_comm]]
  exact hexp

/-! ### Reading a norm lower bound off a computed box -/

/-! ### Smoke tests: kernel-checked digits of `cos 1`, `sin 1`, `cos 2`

`exp(it)` has real part `cos t` and imaginary part `sin t`, so the complex
pipeline certifies trigonometric digits with no trigonometric code.  `cos 2`
routes through one halving-and-squaring step, exercising `expC`'s recursion
end-to-end. -/

/-- `1^{-s} = 1` runs the whole `dirichletTerm` pipeline and lands on the
exact value, so the enclosure must contain `1`. -/
example : (dirichletTerm 8 0 1 1 (1 / 2) 1).contains 1 := by
  have h := contains_dirichletTerm (n := 8) (kL := 0) (kE := 1)
    (by norm_num) (by norm_num : 0 < 1) (sre := 1 / 2) (sim := 1)
    (by norm_num) (by norm_num)
    (by norm_num [normBound, mul, exact, Interval.logQ, Interval.log2I,
      Interval.log1, Interval.exact, Interval.mul, Interval.add, Interval.neg,
      Interval.sub, Interval.logSum, Interval.logRem, Finset.sum_range_succ])
  rwa [show ((1 : ℕ) : ℂ) ^ (-(⟨((1 / 2 : ℚ) : ℝ), ((1 : ℚ) : ℝ)⟩ : ℂ)) = 1 by
    rw [Nat.cast_one, Complex.one_cpow]] at h

end ComplexInterval

end ZetaLean

end

section

/-!
# Support for the two term-box tables (hunt `hardy_first_zero`)

Generic pieces between `EulerMaclaurin.lean` (the remainder) and the generated
`Boxes.lean` (the term boxes at the two endpoints):

* `lit`, `sumBoxes`, `contains_sumBoxes`: literal rectangles and their running sum;
* `ptBox`, `ptBox_contains`: the exact rectangle of `1/2 + it`;
* `main_eq`: the order-4 main term as `Σ_{i<N} i^{-s} + N^{-s} · c_N(s)` with
  `c_N(s) = N/(s-1) + 1/2 + s/(12N)`, so that it needs `N` term boxes and one
  exact product;
* `em30_bound`: the remainder at `N = 30` on the critical line, bounded by an
  explicit rational function of the height.
-/

open Complex Finset ZetaLean ZetaLean.ComplexInterval
open scoped ComplexConjugate

namespace HardyFirstZero

/-- A literal rectangle. -/
def lit (a b c d : ℚ) (h1 : a ≤ b) (h2 : c ≤ d) : ComplexInterval := ⟨⟨a, b, h1⟩, ⟨c, d, h2⟩⟩

/-- The running sum `B 0 + ⋯ + B (n-1)` of rectangles. -/
def sumBoxes (B : ℕ → ComplexInterval) : ℕ → ComplexInterval
  | 0 => ComplexInterval.exact 0 0
  | n + 1 => (sumBoxes B n).add (B n)

theorem contains_sumBoxes {B : ℕ → ComplexInterval} {f : ℕ → ℂ} :
    ∀ {N : ℕ}, (∀ m < N, (B m).contains (f m)) →
      (sumBoxes B N).contains (∑ m ∈ range N, f m)
  | 0, _ => by simpa [sumBoxes] using contains_zero
  | n + 1, h => by
    rw [Finset.sum_range_succ]
    exact contains_add (contains_sumBoxes fun m hm => h m (by omega)) (h n (by omega))

/-- The exact rectangle of `1/2 + it`. -/
def ptBox (t : ℚ) : ComplexInterval := ComplexInterval.exact (1 / 2) t

theorem ptBox_contains (t : ℚ) : (ptBox t).contains (sOf (t : ℝ)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [ptBox, ComplexInterval.exact, Interval.exact, sOf]

/-- The order-4 main term, regrouped around the single power `N^{-s}`. -/
theorem main_eq (s : ℂ) {N : ℕ} (hN : N ≠ 0) :
    ∑ i ∈ range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
        + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1)
      = ∑ i ∈ range N, (i : ℂ) ^ (-s)
        + (N : ℂ) ^ (-s) * ((N : ℂ) / (s - 1) + 1 / 2 + s / (12 * N)) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : (N : ℂ) ^ (1 - s) = N * (N : ℂ) ^ (-s) := by
    rw [show (1 - s) = 1 + (-s) by ring, cpow_add _ _ hN', cpow_one]
  have h2 : (N : ℂ) ^ (-s - 1) = (N : ℂ) ^ (-s) * (N : ℂ)⁻¹ := by
    rw [show (-s - 1) = -s + (-1) by ring, cpow_add _ _ hN', cpow_neg_one]
  rw [h1, h2]
  ring

/-- `‖z + j‖ ≤ (1/2 + j) + t` on the critical line. -/
private lemma norm_add_le_of_sOf {t : ℝ} (ht : 0 ≤ t) (j : ℝ) (hj : 0 ≤ j) :
    ‖sOf t + j‖ ≤ 1 / 2 + j + t := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
  have hre : (sOf t + j).re = 1 / 2 + j := by simp [sOf]
  have him : (sOf t + j).im = t := by simp [sOf]
  rw [hre, him, abs_of_nonneg (by linarith), abs_of_nonneg ht]

/-- **The remainder at `N = 30` on the critical line**, for `0 < t ≤ T`:
`‖ζ(1/2+it) - M_30‖ ≤ (1/2+T)(3/2+T)(5/2+T)(7/2+T) / (24389 · 5 · (7/2) · 720)`,
from `zeta_em4_error`, `‖z‖ ≤ |Re z| + |Im z|` and `29^{-7/2} ≤ 1/(29³ · 5)`. -/
theorem em30_bound {t T : ℝ} (ht : 0 < t) (hT : t ≤ T) :
    ‖riemannZeta (sOf t) - (∑ i ∈ range 30, (i : ℂ) ^ (-sOf t) + ((30 : ℕ) : ℂ) ^ (1 - sOf t)
        / (sOf t - 1) + ((30 : ℕ) : ℂ) ^ (-sOf t) / 2
        + sOf t / 12 * ((30 : ℕ) : ℂ) ^ (-sOf t - 1))‖
      ≤ (1 / 2 + T) * (3 / 2 + T) * (5 / 2 + T) * (7 / 2 + T) / (24389 * 5 * (7 / 2) * 720) := by
  have hQP : sOf t ∈ QP := ⟨by simp [sOf], by simp [sOf, ht]⟩
  have h := zeta_em4_error hQP (N := 30) (by norm_num)
  refine h.trans ?_
  have hre : (sOf t).re = 1 / 2 := sOf_re t
  rw [hre]
  -- the four norms
  have e0 : ‖sOf t‖ ≤ 1 / 2 + T := by
    have := norm_add_le_of_sOf ht.le 0 le_rfl; simp at this; linarith
  have e1 : ‖sOf t + 1‖ ≤ 3 / 2 + T := by
    have := norm_add_le_of_sOf ht.le 1 zero_le_one; push_cast at this; linarith
  have e2 : ‖sOf t + 2‖ ≤ 5 / 2 + T := by
    have := norm_add_le_of_sOf ht.le 2 zero_le_two; push_cast at this; linarith
  have e3 : ‖sOf t + 3‖ ≤ 7 / 2 + T := by
    have := norm_add_le_of_sOf ht.le 3 (by norm_num); push_cast at this; linarith
  have hT0 : 0 ≤ T := by linarith
  have hP : ‖P4 (sOf t)‖ ≤ (1 / 2 + T) * (3 / 2 + T) * (5 / 2 + T) * (7 / 2 + T) := by
    unfold P4
    rw [norm_mul, norm_mul, norm_mul]
    have a1 := mul_le_mul e0 e1 (norm_nonneg _) (by linarith)
    have a2 := mul_le_mul a1 e2 (norm_nonneg _) (mul_nonneg (by linarith) (by linarith))
    exact mul_le_mul a2 e3 (norm_nonneg _)
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  -- the power of 29
  have h29 : ((30 : ℕ) : ℝ) - 1 = 29 := by norm_num
  rw [h29]
  have hpow : (29 : ℝ) ^ (-(1 / 2 : ℝ) - 3) ≤ 1 / (24389 * 5) := by
    rw [show (-(1 / 2 : ℝ) - 3) = -(1 / 2) + (-3 : ℝ) by ring,
      Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hs : (5 : ℝ) ≤ Real.sqrt 29 := Real.le_sqrt_of_sq_le (by norm_num)
    have hs0 : 0 < Real.sqrt 29 := by positivity
    rw [show (1 : ℝ) / (24389 * 5) = (5 : ℝ)⁻¹ * ((29 : ℝ) ^ 3)⁻¹ by norm_num]
    gcongr
  have hnn : 0 ≤ (29 : ℝ) ^ (-(1 / 2 : ℝ) - 3) := Real.rpow_nonneg (by norm_num) _
  have hQ0 : 0 ≤ (1 / 2 + T) * (3 / 2 + T) * (5 / 2 + T) * (7 / 2 + T) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  calc ‖P4 (sOf t)‖ * ((29 : ℝ) ^ (-(1 / 2 : ℝ) - 3) / (1 / 2 + 3)) / 720
      ≤ ((1 / 2 + T) * (3 / 2 + T) * (5 / 2 + T) * (7 / 2 + T))
          * ((1 / (24389 * 5)) / (1 / 2 + 3)) / 720 :=
        div_le_div_of_nonneg_right (mul_le_mul hP
          (div_le_div_of_nonneg_right hpow (by norm_num)) (by positivity) hQ0) (by norm_num)
    _ = _ := by ring

end HardyFirstZero

end

section

/-!
# The term-box tables at `t = 1413/100` and `t = 707/50` (generated)

Generated by `hunts/hardy_first_zero/gen_boxes.py` from the lab's bit-exact rational
mirror of the interval layer; do not edit by hand. Every literal is checked by the
kernel against `dirichletTermBox2` itself (`decide +kernel`), so the mirror is not
trusted. Parameters: `nLog = 40`, `nExp = 24`, `p = 96`, `kE = 8`, `kL` the bit
length of `m`.
-/

open Complex ZetaLean ZetaLean.ComplexInterval

namespace HardyFirstZero

/- Term boxes `m^(-s)` at `s = 1/2 + i · 1413/100`, `1 ≤ m ≤ 30`. -/
set_option maxRecDepth 100000 in
def tA : ℕ → ComplexInterval
  | 1 => lit (79228162514192279999479885307 / 79228162514264337593543950336 : ℚ) (79228162514336395187608080645 / 79228162514264337593543950336 : ℚ)
      (-127271725469605983 / 4951760157141521099596496896 : ℚ) (127271725469605983 / 4951760157141521099596496896 : ℚ) (by norm_num) (by norm_num)
  | 2 => lit (-3265242190802629529759108251 / 4951760157141521099596496896 : ℚ) (-52243875041974136066060479175 / 79228162514264337593543950336 : ℚ)
      (20226922343841466287171781983 / 79228162514264337593543950336 : ℚ) (10113461177369513466105374921 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 3 => lit (-2810341521717817063327738697 / 4951760157141521099596496896 : ℚ) (-44965464340557772098093879997 / 79228162514264337593543950336 : ℚ)
      (-8394894967397569280129677265 / 79228162514264337593543950336 : ℚ) (-2098723740118738348761116551 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 4 => lit (29286228761137521261720263453 / 79228162514264337593543950336 : ℚ) (14643114387228614781478272717 / 39614081257132168796771975168 : ℚ)
      (-3334460785594491179487753267 / 9903520314283042199192993792 : ℚ) (-13337843135710095928822016273 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 5 => lit (-6480020957272638570240429575 / 19807040628566084398385987584 : ℚ) (-6480020954998386017633865585 / 19807040628566084398385987584 : ℚ)
      (1509824080949385872639306687 / 4951760157141521099596496896 : ℚ) (24157185304296327605610911977 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 6 => lit (31793908997839001620103519953 / 79228162514264337593543950336 : ℚ) (7948477250464484688790543947 / 19807040628566084398385987584 : ℚ)
      (-2971993148452365699435427995 / 39614081257132168796771975168 : ℚ) (-371499143305010589856994501 / 4951760157141521099596496896 : ℚ) (by norm_num) (by norm_num)
  | 7 => lit (-21317581505885999169984919827 / 79228162514264337593543950336 : ℚ) (-333087210897608084135300649 / 1237940039285380274899124224 : ℚ)
      (-5257670220961567324690999233 / 19807040628566084398385987584 : ℚ) (-657208777356658089723942751 / 2475880078570760549798248448 : ℚ) (by norm_num) (by norm_num)
  | 8 => lit (-12501350663933768525959970973 / 79228162514264337593543950336 : ℚ) (-12501350647367668182453120639 / 79228162514264337593543950336 : ℚ)
      (25066989214751116014483957939 / 79228162514264337593543950336 : ℚ) (6266747307830664909171501735 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 9 => lit (12315183515039557416621989055 / 39614081257132168796771975168 : ℚ) (24630367039491270932123861487 / 79228162514264337593543950336 : ℚ)
      (9528943698987775562627519059 / 79228162514264337593543950336 : ℚ) (4764471854197783622467201843 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 10 => lit (10924652059946820146233864017 / 79228162514264337593543950336 : ℚ) (10924652072445832441435057193 / 79228162514264337593543950336 : ℚ)
      (-11273443917600810623206292611 / 39614081257132168796771975168 : ℚ) (-5636721955674829751448827293 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 11 => lit (-9322904587353814025539704965 / 39614081257132168796771975168 : ℚ) (-18645809162329602899033380971 / 79228162514264337593543950336 : ℚ)
      (-14932495201536062751724150377 / 79228162514264337593543950336 : ℚ) (-14932495189161650508252836507 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 12 => lit (-19447736907777523150173768459 / 79228162514264337593543950336 : ℚ) (-9723868448343488631356348513 / 39614081257132168796771975168 : ℚ)
      (6018250171982964569207058761 / 39614081257132168796771975168 : ℚ) (12036500355059750506597104363 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 13 => lit (2508751648508056559818294835 / 79228162514264337593543950336 : ℚ) (1254375829488090205946553427 / 39614081257132168796771975168 : ℚ)
      (10915128773364434099717926463 / 39614081257132168796771975168 : ℚ) (21830257557196204194094237117 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 14 => lit (303533760181170284091189521 / 1237940039285380274899124224 : ℚ) (9713080329056459277575744473 / 39614081257132168796771975168 : ℚ)
      (4212739364933333364627369355 / 39614081257132168796771975168 : ℚ) (8425478736381005853857128251 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 15 => lit (17270445186724315440204817955 / 79228162514264337593543950336 : ℚ) (2158805649206432200755960931 / 9903520314283042199192993792 : ℚ)
      (-10963811929913875974417200499 / 79228162514264337593543950336 : ℚ) (-2740952980745706466260405277 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 16 => lit (460981776653402268759530055 / 19807040628566084398385987584 : ℚ) (1843927120890014507609315521 / 79228162514264337593543950336 : ℚ)
      (-19721024099737660944201543731 / 79228162514264337593543950336 : ℚ) (-9860512042730227019971535763 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 17 => lit (-6642651859712205702896121405 / 39614081257132168796771975168 : ℚ) (-13285303707094064112453783269 / 79228162514264337593543950336 : ℚ)
      (-54231072982957590408883785 / 309485009821345068724781056 : ℚ) (-6941577335655042407421185873 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 18 => lit (-18674256420050032289326115507 / 79228162514264337593543950336 : ℚ) (-18674256410499862777271236395 / 79228162514264337593543950336 : ℚ)
      (2319736238216033248945605 / 39614081257132168796771975168 : ℚ) (2319741013301743663507873 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 19 => lit (-13121816715496002643082806605 / 79228162514264337593543950336 : ℚ) (-13121816703390005058668785595 / 79228162514264337593543950336 : ℚ)
      (12577428260108975104425183219 / 79228162514264337593543950336 : ℚ) (6288714136108893541659383513 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 20 => lit (-1447616668037912346476196885 / 79228162514264337593543950336 : ℚ) (-90476040986804564216737939 / 4951760157141521099596496896 : ℚ)
      (2207089049210356163794241097 / 9903520314283042199192993792 : ℚ) (17656712405932312486718751443 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 21 => lit (9870285624193137767395758969 / 79228162514264337593543950336 : ℚ) (9870285634634353209000411841 / 79228162514264337593543950336 : ℚ)
      (3548653511303924721552786975 / 19807040628566084398385987584 : ℚ) (14194614055654229392317933695 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 22 => lit (16107501478739551929958114721 / 79228162514264337593543950336 : ℚ) (16107501486288473893584337673 / 79228162514264337593543950336 : ℚ)
      (5086374161069364823645784621 / 79228162514264337593543950336 : ℚ) (5086374168616145798856530437 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 23 => lit (15669912468359363001750571505 / 79228162514264337593543950336 : ℚ) (15669912475649190390106859315 / 79228162514264337593543950336 : ℚ)
      (-1307939933489089836100573967 / 19807040628566084398385987584 : ℚ) (-5231759726664343546124252063 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 24 => lit (9751125784989309219083929427 / 79228162514264337593543950336 : ℚ) (9751125794029572229485176201 / 79228162514264337593543950336 : ℚ)
      (-12901994093742868224954652983 / 79228162514264337593543950336 : ℚ) (-12901994084699931033190401339 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 25 => lit (278566171037384316234909885 / 19807040628566084398385987584 : ℚ) (34820771683436132663244451 / 2475880078570760549798248448 : ℚ)
      (-7903203207750177628913217811 / 39614081257132168796771975168 : ℚ) (-15806406405779592180519663477 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 26 => lit (-7227554123299420357640871811 / 79228162514264337593543950336 : ℚ) (-1806888528491260054164433191 / 19807040628566084398385987584 : ℚ)
      (-13754615640329481701036763897 / 79228162514264337593543950336 : ℚ) (-3438653907749275415353056349 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 27 => lit (-1621142938454124551316786593 / 9903520314283042199192993792 : ℚ) (-12969143499546487233193728831 / 79228162514264337593543950336 : ℚ)
      (-8017890390053030419124342669 / 79228162514264337593543950336 : ℚ) (-1002236297746113818463152431 / 9903520314283042199192993792 : ℚ) (by norm_num) (by norm_num)
  | 28 => lit (-14960834337526044813516483213 / 79228162514264337593543950336 : ℚ) (-14960834331241806210629187449 / 79228162514264337593543950336 : ℚ)
      (-149089079523256750184705957 / 19807040628566084398385987584 : ℚ) (-298178155904524742948074475 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 29 => lit (-6604506116562973888698852869 / 39614081257132168796771975168 : ℚ) (-3302253056575471610305984323 / 19807040628566084398385987584 : ℚ)
      (6478717454088944482358833461 / 79228162514264337593543950336 : ℚ) (1619679365228822316810575425 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 30 => lit (-4294626978079917572585867539 / 39614081257132168796771975168 : ℚ) (-8589253949239917517701433811 / 79228162514264337593543950336 : ℚ)
      (2909697589187446226696481233 / 19807040628566084398385987584 : ℚ) (11638790363672308667189496331 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | _ => ComplexInterval.exact 0 0

def klog (m : ℕ) : ℕ := if m < 2 then 1 else if m < 4 then 2 else if m < 8 then 3 else if m < 16 then 4 else 5

theorem tmem {m : ℕ} {q : ℚ} {T : ComplexInterval} (hm : 0 < m)
    (h : dirichletTermBox2 40 24 96 (klog m) 8 m (ptBox q) = T)
    (h0 : 0 < (m : ℚ) / 2 ^ klog m) (h2 : (m : ℚ) / 2 ^ klog m < 2)
    (hb : normBound ((ptBox q).neg.mul
      { re := Interval.logQ 40 (klog m) (m : ℚ), im := Interval.exact 0 }) ≤ 2 ^ 8) :
    T.contains ((m : ℂ) ^ (-sOf (q : ℝ))) := by
  rw [← h]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) hm (ptBox_contains _) h0 h2 hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tA_mem : ∀ m < 31,
    (tA m).contains ((m : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  intro m hm
  interval_cases m
  · rw [Nat.cast_zero, zero_cpow (neg_ne_zero.mpr (sOf_ne_zero _))]
    exact contains_zero
  all_goals refine tmem ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

/- `c_30(s)` at `s = 1/2 + i · 1413/100`, exactly. -/
set_option maxRecDepth 100000 in
def cA : ComplexInterval := ComplexInterval.exact (613663909 / 1439329680 : ℚ) (-16642146167 / 7996276000 : ℚ)

/- The remainder bound at `t = 1413/100`, rounded up. -/
set_option maxRecDepth 100000 in
def epsA : ℚ := (1091 / 5000000 : ℚ)

/- Term boxes `m^(-s)` at `s = 1/2 + i · 707/50`, `1 ≤ m ≤ 30`. -/
set_option maxRecDepth 100000 in
def tB : ℕ → ComplexInterval
  | 1 => lit (19807040628548069999869962033 / 19807040628566084398385987584 : ℚ) (19807040628584098796902029455 / 19807040628566084398385987584 : ℚ)
      (-509447189848613879 / 19807040628566084398385987584 : ℚ) (509447189848613879 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 2 => lit (-52102418802217544929411817195 / 79228162514264337593543950336 : ℚ) (-52102418791318782370261627953 / 79228162514264337593543950336 : ℚ)
      (20588560488644666406399026943 / 79228162514264337593543950336 : ℚ) (20588560499573437056816994415 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 3 => lit (-45054976316221652535070984349 / 79228162514264337593543950336 : ℚ) (-11263744077328714113993511753 / 19807040628566084398385987584 : ℚ)
      (-3950201091065087846429853093 / 39614081257132168796771975168 : ℚ) (-7900402175227813652542631255 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 4 => lit (28913622984895495417012846499 / 79228162514264337593543950336 : ℚ) (28913622998293848857028606879 / 79228162514264337593543950336 : ℚ)
      (-3384887922142683280078172095 / 9903520314283042199192993792 : ℚ) (-13539551681863565463661458901 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 5 => lit (-12763974380104333091560810239 / 39614081257132168796771975168 : ℚ) (-6381987187773543870169723837 / 19807040628566084398385987584 : ℚ)
      (24571206302948865428536800967 / 79228162514264337593543950336 : ℚ) (24571206312072504565518433227 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 6 => lit (31682309334085611673573318869 / 79228162514264337593543950336 : ℚ) (31682309338167890308350463209 / 79228162514264337593543950336 : ℚ)
      (-3256336043819667195975183165 / 39614081257132168796771975168 : ℚ) (-6512672083551005607389813323 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 7 => lit (-21722757938796638947908139315 / 79228162514264337593543950336 : ℚ) (-21722757930357543254267192679 / 79228162514264337593543950336 : ℚ)
      (-20611904502752908545577289797 / 79228162514264337593543950336 : ℚ) (-5152976123579920220465894481 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 8 => lit (-5988716049416538909879488001 / 39614081257132168796771975168 : ℚ) (-2924177754446455226733853 / 19342813113834066795298816 : ℚ)
      (25321509374824247487262381591 / 79228162514264337593543950336 : ℚ) (25321509391449899420848355207 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 9 => lit (12416888598394929724876455061 / 39614081257132168796771975168 : ℚ) (12416888603051538850186663183 / 39614081257132168796771975168 : ℚ)
      (4492751334138960756849434427 / 39614081257132168796771975168 : ℚ) (2246375669396735794218237111 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 10 => lit (10402640714621139047655451441 / 79228162514264337593543950336 : ℚ) (10402640727204111561923502501 / 79228162514264337593543950336 : ℚ)
      (-22792438216592829794968686439 / 79228162514264337593543950336 : ℚ) (-11396219102003354625558699801 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 11 => lit (-18998480136355880535815718399 / 79228162514264337593543950336 : ℚ) (-9499240062017313842229928017 / 39614081257132168796771975168 : ℚ)
      (-14481138257363592472740285749 / 79228162514264337593543950336 : ℚ) (-14481138245045928646571634397 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 12 => lit (-9571333971274056651496445741 / 39614081257132168796771975168 : ℚ) (-19142667931397086712552232971 / 79228162514264337593543950336 : ℚ)
      (12515992785131429803592227529 / 79228162514264337593543950336 : ℚ) (12515992796285793165851276487 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 13 => lit (1533900050281223339636314663 / 39614081257132168796771975168 : ℚ) (3067800110978245456195779985 / 79228162514264337593543950336 : ℚ)
      (21758735761288913011656695103 / 79228162514264337593543950336 : ℚ) (10879367885851872993230130895 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 14 => lit (9820861827136840558059829643 / 39614081257132168796771975168 : ℚ) (9820861830342796529043916381 / 39614081257132168796771975168 : ℚ)
      (7909936876045922188969444617 / 79228162514264337593543950336 : ℚ) (7909936882454279382381029425 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 15 => lit (8483621829692995201277964159 / 39614081257132168796771975168 : ℚ) (8483621833212180685937140323 / 39614081257132168796771975168 : ℚ)
      (-5713713582029962601006094325 / 39614081257132168796771975168 : ℚ) (-5713713578508806450375522777 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 16 => lit (648252788682980629325666073 / 39614081257132168796771975168 : ℚ) (648252795867362252736296913 / 39614081257132168796771975168 : ℚ)
      (-19764562530320137554833580861 / 79228162514264337593543950336 : ℚ) (-19764562515950812746370049819 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 17 => lit (-13673258724548789256947949009 / 79228162514264337593543950336 : ℚ) (-6836629356122336767097860843 / 39614081257132168796771975168 : ℚ)
      (-6750616170729548768231733105 / 39614081257132168796771975168 : ℚ) (-13501232329158283138096275001 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 18 => lit (-18666322414396136147158896733 / 79228162514264337593543950336 : ℚ) (-18666322404692843922810124981 / 79228162514264337593543950336 : ℚ)
      (272158908471728063839736421 / 39614081257132168796771975168 : ℚ) (544317826646968826909719155 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 19 => lit (-1593230976365015409721345515 / 9903520314283042199192993792 : ℚ) (-12745847798742496691553992307 / 79228162514264337593543950336 : ℚ)
      (6479142287466424986139725927 / 39614081257132168796771975168 : ℚ) (6479142293556639294200055881 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 20 => lit (-918098422434097187552906877 / 79228162514264337593543950336 : ℚ) (-918098410206275360187514415 / 79228162514264337593543950336 : ℚ)
      (17692150289068233650254562001 / 79228162514264337593543950336 : ℚ) (17692150301296325500845800765 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 21 => lit (10297802986743819629813747129 / 79228162514264337593543950336 : ℚ) (10297802997088473325891984835 / 79228162514264337593543950336 : ℚ)
      (13887579337057855464873473665 / 79228162514264337593543950336 : ℚ) (6943789673699870444561206687 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 22 => lit (16257004049898416571997203825 / 79228162514264337593543950336 : ℚ) (8128502028654862829492606717 / 39614081257132168796771975168 : ℚ)
      (2293067013907989318897706029 / 39614081257132168796771975168 : ℚ) (4586134035225301759076074693 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 23 => lit (7749097827035240068581143253 / 39614081257132168796771975168 : ℚ) (15498195661485835396075869609 / 79228162514264337593543950336 : ℚ)
      (-5720436884682049260137957953 / 79228162514264337593543950336 : ℚ) (-2860218438632182881705038353 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 24 => lit (1167029821197964808984575009 / 9903520314283042199192993792 : ℚ) (9336238578705569731967353105 / 79228162514264337593543950336 : ℚ)
      (-13205322981596661566291477101 / 79228162514264337593543950336 : ℚ) (-13205322972472211215672897773 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 25 => lit (302493370775299921552278135 / 39614081257132168796771975168 : ℚ) (604986751294126187280806715 / 79228162514264337593543950336 : ℚ)
      (-15834079089307039768670138943 / 79228162514264337593543950336 : ℚ) (-15834079079563326575189763961 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 26 => lit (-3835888871954840377443492203 / 39614081257132168796771975168 : ℚ) (-7671777734611668975038908757 / 79228162514264337593543950336 : ℚ)
      (-13511876859547694243148558887 / 79228162514264337593543950336 : ℚ) (-211123075785184027314799233 / 1237940039285380274899124224 : ℚ) (by norm_num) (by norm_num)
  | 27 => lit (-13226309000949170124124903827 / 79228162514264337593543950336 : ℚ) (-13226308992948677144182405039 / 79228162514264337593543950336 : ℚ)
      (-7586171619248705895802188555 / 79228162514264337593543950336 : ℚ) (-7586171611250544906760376943 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 28 => lit (-14972397294536110035786693863 / 79228162514264337593543950336 : ℚ) (-14972397288371110704899637901 / 79228162514264337593543950336 : ℚ)
      (-97591919425428102254212389 / 79228162514264337593543950336 : ℚ) (-97591913260472389261558607 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 29 => lit (-6491703971822442552708985645 / 39614081257132168796771975168 : ℚ) (-6491703968390205539153607123 / 39614081257132168796771975168 : ℚ)
      (1729936815850884553976292307 / 19807040628566084398385987584 : ℚ) (216242102195949910003092943 / 2475880078570760549798248448 : ℚ) (by norm_num) (by norm_num)
  | 30 => lit (-8188504433911391641142113715 / 79228162514264337593543950336 : ℚ) (-1023563053374373511520145439 / 9903520314283042199192993792 : ℚ)
      (5962070102381763385956261599 / 39614081257132168796771975168 : ℚ) (5962070105841239484579370171 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | _ => ComplexInterval.exact 0 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tB_mem : ∀ m < 31,
    (tB m).contains ((m : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  intro m hm
  interval_cases m
  · rw [Nat.cast_zero, zero_cpow (neg_ne_zero.mpr (sOf_ne_zero _))]
    exact contains_zero
  all_goals refine tmem ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

/- `c_30(s)` at `s = 1/2 + i · 707/50`, exactly. -/
set_option maxRecDepth 100000 in
def cB : ComplexInterval := ComplexInterval.exact (76835557 / 180170640 : ℚ) (-9367582441 / 4504266000 : ℚ)

/- The remainder bound at `t = 707/50`, rounded up. -/
set_option maxRecDepth 100000 in
def epsB : ℚ := (547 / 2500000 : ℚ)

end HardyFirstZero

end

section

/-!
# A zero of zeta on the critical line between 14.13 and 14.14 (hunt `hardy_first_zero`)

The assembly. `Boxes.lean` encloses every term `m^{-s}`, `1 ≤ m ≤ 30`, at the two
endpoints in a kernel-checked rational rectangle; `main_eq` regroups the order-4
main term around `30^{-s}`; `em30_bound` bounds the remainder; the rectangles,
inflated by that bound, contain `ζ(1/2 + 14.13i)` and `ζ(1/2 + 14.14i)`; one interval
product shows `Re(ζ_a · conj ζ_b) < 0`; and `first_zero_on_line_of_zeta_product`
(`Phase.lean`, which also carries the phase lemma) turns that into the zero.
-/

open Complex Finset ZetaLean ZetaLean.ComplexInterval
open scoped ComplexConjugate

namespace HardyFirstZero

/- The rectangle for the order-4 main term at `t = 1413/100`. -/
set_option maxRecDepth 100000 in
def MA : ComplexInterval := (sumBoxes tA 30).add ((tA 30).mul cA)

/- The rectangle for the order-4 main term at `t = 707/50`. -/
set_option maxRecDepth 100000 in
def MB : ComplexInterval := (sumBoxes tB 30).add ((tB 30).mul cB)

set_option maxRecDepth 100000 in
lemma cA_mem : cA.contains (((30 : ℕ) : ℂ) / (sOf ((1413 / 100 : ℚ) : ℝ) - 1) + 1 / 2
    + sOf ((1413 / 100 : ℚ) : ℝ) / (12 * ((30 : ℕ) : ℂ))) := by
  have h := contains_exact (613663909 / 1439329680 : ℚ) (-16642146167 / 7996276000 : ℚ)
  unfold cA
  convert h using 1
  apply Complex.ext <;>
    simp [sOf, Complex.div_re, Complex.div_im, Complex.normSq] <;> norm_num

set_option maxRecDepth 100000 in
lemma cB_mem : cB.contains (((30 : ℕ) : ℂ) / (sOf ((707 / 50 : ℚ) : ℝ) - 1) + 1 / 2
    + sOf ((707 / 50 : ℚ) : ℝ) / (12 * ((30 : ℕ) : ℂ))) := by
  have h := contains_exact (76835557 / 180170640 : ℚ) (-9367582441 / 4504266000 : ℚ)
  unfold cB
  convert h using 1
  apply Complex.ext <;>
    simp [sOf, Complex.div_re, Complex.div_im, Complex.normSq] <;> norm_num

/- `ζ(1/2 + 14.13i)` lies in `MA` inflated by `epsA`. -/
set_option maxRecDepth 100000 in
theorem zetaA_mem : (MA.inflate epsA).contains (riemannZeta (sOf ((1413 / 100 : ℚ) : ℝ))) := by
  set s := sOf ((1413 / 100 : ℚ) : ℝ)
  have hM : MA.contains (∑ i ∈ range 30, (i : ℂ) ^ (-s) + ((30 : ℕ) : ℂ) ^ (1 - s) / (s - 1)
      + ((30 : ℕ) : ℂ) ^ (-s) / 2 + s / 12 * ((30 : ℕ) : ℂ) ^ (-s - 1)) := by
    rw [main_eq s (by norm_num)]
    exact contains_add (contains_sumBoxes fun m hm => tA_mem m (by omega))
      (contains_mul (tA_mem 30 (by norm_num)) cA_mem)
  refine contains_inflate hM ((em30_bound (T := 1413 / 100) (by norm_num) (by norm_num)).trans ?_)
  simp only [epsA]
  norm_num

/- `ζ(1/2 + 14.14i)` lies in `MB` inflated by `epsB`. -/
set_option maxRecDepth 100000 in
theorem zetaB_mem : (MB.inflate epsB).contains (riemannZeta (sOf ((707 / 50 : ℚ) : ℝ))) := by
  set s := sOf ((707 / 50 : ℚ) : ℝ)
  have hM : MB.contains (∑ i ∈ range 30, (i : ℂ) ^ (-s) + ((30 : ℕ) : ℂ) ^ (1 - s) / (s - 1)
      + ((30 : ℕ) : ℂ) ^ (-s) / 2 + s / 12 * ((30 : ℕ) : ℂ) ^ (-s - 1)) := by
    rw [main_eq s (by norm_num)]
    exact contains_add (contains_sumBoxes fun m hm => tB_mem m (by omega))
      (contains_mul (tB_mem 30 (by norm_num)) cB_mem)
  refine contains_inflate hM ((em30_bound (T := 707 / 50) (by norm_num) (by norm_num)).trans ?_)
  simp only [epsB]
  norm_num

/- The interval product decides the sign: its upper end is negative. -/
set_option maxRecDepth 100000 in
theorem product_hi_neg :
    (((MA.inflate epsA).re.mul (MB.inflate epsB).re).add
      ((MA.inflate epsA).im.mul (MB.inflate epsB).im)).hi < 0 := by
  decide +kernel

/- **`hX` at the planned endpoints**: `Re(ζ(1/2 + 14.13i) · conj ζ(1/2 + 14.14i)) < 0`. -/
set_option maxRecDepth 100000 in
theorem zeta_product_re_neg :
    (riemannZeta (sOf (1413 / 100)) * conj (riemannZeta (sOf (707 / 50)))).re < 0 := by
  have ha : ((1413 / 100 : ℚ) : ℝ) = 1413 / 100 := by norm_num
  have hb : ((707 / 50 : ℚ) : ℝ) = 707 / 50 := by norm_num
  have hA := zetaA_mem
  have hB := zetaB_mem
  rw [ha] at hA
  rw [hb] at hB
  set z := riemannZeta (sOf (1413 / 100))
  set w := riemannZeta (sOf (707 / 50))
  have hre : (z * conj w).re = z.re * w.re + z.im * w.im := by
    simp [Complex.mul_re]
  have hc := Interval.contains_add (Interval.contains_mul hA.1 hB.1)
    (Interval.contains_mul hA.2 hB.2)
  rw [hre]
  have hneg : ((((MA.inflate epsA).re.mul (MB.inflate epsB).re).add
      ((MA.inflate epsA).im.mul (MB.inflate epsB).im)).hi : ℝ) < 0 := by
    exact_mod_cast product_hi_neg
  exact lt_of_le_of_lt hc.2 hneg

/- `ζ` has a zero `1/2 + it` with `14.13 < t < 14.14`. No minimality is asserted. -/
set_option maxRecDepth 100000 in
theorem first_zero_on_line :
    ∃ t ∈ Set.Ioo (1413 / 100 : ℝ) (707 / 50), riemannZeta (1 / 2 + t * I) = 0 :=
  first_zero_on_line_of_zeta_product zeta_product_re_neg

end HardyFirstZero

end

-- Zeta continuation and the nonnegative Mellin integral lemma from proofs/oeis-a336279.lean.
namespace OMA.S_mo_347741_Oscillation

open Complex MeasureTheory Filter Topology Finset

/-! Part 1: Non-vanishing of `riemannZeta` on `[0, 2] \ {1}` and holomorphy of `invZeta` -/

private noncomputable def etaTerm (n : ℕ) (s : ℂ) : ℂ :=
  ((2 * n + 1 : ℕ) : ℂ) ^ (-s) - ((2 * n + 2 : ℕ) : ℂ) ^ (-s)

private noncomputable def etaFun (s : ℂ) : ℂ :=
  ∑' n : ℕ, etaTerm n s

private lemma hasDerivAt_ofReal_cpow_neg {s : ℂ} {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s) * (t⁻¹ : ℂ)) t := by
  have heq : (fun x : ℝ => (x : ℂ) ^ (-s)) =ᶠ[𝓝 t]
      fun x : ℝ => Complex.exp ((-s) * (Real.log x : ℂ)) := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      Complex.ofReal_log hx.le, mul_comm]
  have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) (t⁻¹ : ℂ) t := by
    have h1 := (Real.hasDerivAt_log ht.ne').ofReal_comp
    exact h1.congr_deriv (by simp)
  have hmul : HasDerivAt (fun x : ℝ => (-s) * (Real.log x : ℂ)) ((-s) * (t⁻¹ : ℂ)) t :=
    hlog.const_mul (-s)
  have hexp := hmul.cexp
  have hval : Complex.exp ((-s) * (Real.log t : ℂ)) = (t : ℂ) ^ (-s) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
      Complex.ofReal_log ht.le, mul_comm]
  rw [hval] at hexp
  exact (hexp.congr_of_eventuallyEq heq).congr_deriv (by ring)

private lemma norm_etaTerm_le {δ R : ℝ} (hδ : 0 < δ) {s : ℂ} (hs_re : δ < s.re)
    (hs_norm : ‖s‖ < R) (n : ℕ) :
    ‖etaTerm n s‖ ≤ R * ((n + 1 : ℝ) ^ (δ + 1))⁻¹ := by
  have hR : 0 ≤ R := (norm_nonneg s).trans hs_norm.le
  set a : ℝ := ((2 * n + 1 : ℕ) : ℝ)
  set b : ℝ := ((2 * n + 2 : ℕ) : ℝ)
  have ha_pos : (0 : ℝ) < a := by positivity
  have hab : a ≤ b := by
    dsimp only [a, b]
    exact_mod_cast (show 2 * n + 1 ≤ 2 * n + 2 by omega)
  have hba : b - a = 1 := by
    dsimp only [a, b]
    push_cast
    ring
  have hbound : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun x : ℝ => (x : ℂ) ^ (-s))
        ((-s) * (t : ℂ) ^ (-s) * (t⁻¹ : ℂ)) (Set.Icc a b) t ∧
      ‖(-s) * (t : ℂ) ^ (-s) * (t⁻¹ : ℂ)‖ ≤ R * ((n + 1 : ℝ) ^ (δ + 1))⁻¹ := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    refine ⟨(hasDerivAt_ofReal_cpow_neg ht_pos).hasDerivWithinAt, ?_⟩
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos,
      Complex.neg_re, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hpow : t ^ (-s.re) * t⁻¹ = (t ^ (s.re + 1))⁻¹ := by
      rw [← Real.rpow_neg ht_pos.le, show -(s.re + 1) = -s.re + -1 by ring,
        Real.rpow_add ht_pos, Real.rpow_neg_one]
    rw [mul_assoc, hpow]
    have ht1 : (n + 1 : ℝ) ≤ t := by
      have h1 : (n + 1 : ℝ) ≤ a := by
        dsimp only [a]
        push_cast
        linarith
      exact h1.trans ht.1
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle1 : (n + 1 : ℝ) ^ (δ + 1) ≤ (n + 1 : ℝ) ^ (s.re + 1) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hle2 : (n + 1 : ℝ) ^ (s.re + 1) ≤ t ^ (s.re + 1) :=
      Real.rpow_le_rpow (by positivity) ht1 (by linarith)
    have hinv : (t ^ (s.re + 1))⁻¹ ≤ ((n + 1 : ℝ) ^ (δ + 1))⁻¹ :=
      inv_anti₀ (by positivity) (hle1.trans hle2)
    exact mul_le_mul hs_norm.le hinv (by positivity) hR
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => (x : ℂ) ^ (-s)) (s := Set.Icc a b)
    (fun t ht => (hbound t ht).1) (fun t ht => (hbound t ht).2) (convex_Icc a b)
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_of_nonneg (by linarith), hba, mul_one, norm_sub_rev] at hmvt
  simpa only [etaTerm, a, b, Complex.ofReal_natCast] using hmvt

private lemma differentiableOn_etaTerm (n : ℕ) (U : Set ℂ) :
    DifferentiableOn ℂ (etaTerm n) U := by
  have h1 : Differentiable ℂ (fun s : ℂ => ((2 * n + 1 : ℕ) : ℂ) ^ (-s)) := by
    have heq : (fun s : ℂ => ((2 * n + 1 : ℕ) : ℂ) ^ (-s)) =
        fun s : ℂ => Complex.exp (Complex.log ((2 * n + 1 : ℕ) : ℂ) * (-s)) := by
      funext s
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))]
    rw [heq]
    exact (differentiable_id.neg.const_mul _).cexp
  have h2 : Differentiable ℂ (fun s : ℂ => ((2 * n + 2 : ℕ) : ℂ) ^ (-s)) := by
    have heq : (fun s : ℂ => ((2 * n + 2 : ℕ) : ℂ) ^ (-s)) =
        fun s : ℂ => Complex.exp (Complex.log ((2 * n + 2 : ℕ) : ℂ) * (-s)) := by
      funext s
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))]
    rw [heq]
    exact (differentiable_id.neg.const_mul _).cexp
  exact (h1.sub h2).differentiableOn

private lemma differentiableOn_etaFun : DifferentiableOn ℂ etaFun {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 0 < s₀.re := hs₀
  have hδ : 0 < s₀.re / 2 := by linarith
  set δ : ℝ := s₀.re / 2
  set R : ℝ := ‖s₀‖ + 1
  let V : Set ℂ := {s : ℂ | δ < s.re} ∩ Metric.ball 0 R
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hs₀V : s₀ ∈ V := by
    refine ⟨by change δ < s₀.re; dsimp only [δ]; linarith, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [R]
    linarith
  have hu : Summable (fun n : ℕ => R * ((n + 1 : ℝ) ^ (δ + 1))⁻¹) := by
    have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (δ + 1))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    have hshift : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (δ + 1))⁻¹) :=
      (hbase.comp_injective Nat.succ_injective).congr fun n => by
        simp [Nat.succ_eq_add_one]
    exact hshift.mul_left R
  have hdiffV : DifferentiableOn ℂ etaFun V :=
    Complex.differentiableOn_tsum_of_summable_norm hu (fun n => differentiableOn_etaTerm n V) hV_open
      fun n w hw => norm_etaTerm_le hδ hw.1 (by simpa [Metric.mem_ball, dist_zero_right] using hw.2) n
  exact (hdiffV.differentiableAt (hV_open.mem_nhds hs₀V)).differentiableWithinAt

private lemma etaFun_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    etaFun s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have hsum_all : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℂ) ^ (-s)) := by
    have h1 : Summable (fun k : ℕ => 1 / ((k : ℂ) ^ s)) :=
      Complex.summable_one_div_nat_cpow.mpr hs
    have h2 : Summable (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℂ) ^ s)) :=
      h1.comp_injective Nat.succ_injective
    refine h2.congr fun k => ?_
    rw [one_div, Complex.cpow_neg]
  have hsum_odd : Summable (fun n : ℕ => ((2 * n + 1 : ℕ) : ℂ) ^ (-s)) := by
    have hinj : Function.Injective (fun n : ℕ => 2 * n) := fun a b h => by dsimp only at h; omega
    simpa only [Function.comp_def] using hsum_all.comp_injective hinj
  have hsum_even : Summable (fun n : ℕ => ((2 * n + 2 : ℕ) : ℂ) ^ (-s)) := by
    have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) := fun a b h => by dsimp only at h; omega
    simpa only [Function.comp_def] using hsum_all.comp_injective hinj
  have hzeta : riemannZeta s = ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ (-s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    refine tsum_congr fun k => ?_
    rw [one_div, Complex.cpow_neg, Nat.cast_add, Nat.cast_one]
  have hsum_even' : Summable (fun n : ℕ => (((2 * n + 1) + 1 : ℕ) : ℂ) ^ (-s)) :=
    hsum_even.congr fun n => by
      have : 2 * n + 2 = 2 * n + 1 + 1 := by omega
      rw [this]
  have hsplit : ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ (-s) =
      (∑' n : ℕ, ((2 * n + 1 : ℕ) : ℂ) ^ (-s)) + (∑' n : ℕ, ((2 * n + 2 : ℕ) : ℂ) ^ (-s)) := by
    exact (tsum_even_add_odd (f := fun k : ℕ => ((k + 1 : ℕ) : ℂ) ^ (-s)) hsum_odd hsum_even').symm
  have heven : ∑' n : ℕ, ((2 * n + 2 : ℕ) : ℂ) ^ (-s) =
      (2 : ℂ) ^ (-s) * riemannZeta s := by
    rw [hzeta, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hmul : (2 * n + 2 : ℕ) = 2 * (n + 1) := by omega
    rw [hmul, Nat.cast_mul, ← Complex.ofReal_natCast 2, ← Complex.ofReal_natCast (n + 1),
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg 2) (Nat.cast_nonneg (n + 1)),
      Complex.ofReal_natCast, Complex.ofReal_natCast, Nat.cast_ofNat]
  have heta : etaFun s =
      (∑' n : ℕ, ((2 * n + 1 : ℕ) : ℂ) ^ (-s)) - (∑' n : ℕ, ((2 * n + 2 : ℕ) : ℂ) ^ (-s)) :=
    hsum_odd.tsum_sub hsum_even
  have h2pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add 1 (-s) (by norm_num), Complex.cpow_one]
  rw [heta, h2pow]
  have hsub : (∑' n : ℕ, ((2 * n + 1 : ℕ) : ℂ) ^ (-s)) =
      riemannZeta s - (∑' n : ℕ, ((2 * n + 2 : ℕ) : ℂ) ^ (-s)) := by
    rw [hzeta, hsplit]
    ring
  rw [hsub, heven]
  ring

private noncomputable def etaCont : ℂ → ℂ :=
  Function.update (fun s : ℂ => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) 1 (Real.log 2 : ℂ)

private lemma differentiableOn_etaCont : DifferentiableOn ℂ etaCont {s : ℂ | 0 < s.re} := by
  intro s hs
  rcases ne_or_eq s 1 with hs1 | rfl
  · have hdiff1 : DifferentiableAt ℂ (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) s := by
      have heq : (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) =
          fun z : ℂ => 1 - Complex.exp (Complex.log (2 : ℂ) * (1 - z)) := by
        funext z
        rw [Complex.cpow_def_of_ne_zero (by norm_num)]
      rw [heq]
      exact (differentiableAt_const 1).sub
        (((differentiableAt_const 1).sub differentiableAt_id).const_mul _).cexp
    have hdiff : DifferentiableAt ℂ etaCont s :=
      (hdiff1.mul (differentiableAt_riemannZeta hs1)).congr_of_eventuallyEq
        (by filter_upwards [eventually_ne_nhds hs1] with z hz using Function.update_of_ne hz ..)
    exact hdiff.differentiableWithinAt
  · have hdiff_punct : ∀ᶠ z in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ etaCont z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hdiff1 : DifferentiableAt ℂ (fun w : ℂ => 1 - (2 : ℂ) ^ (1 - w)) z := by
        have heq : (fun w : ℂ => 1 - (2 : ℂ) ^ (1 - w)) =
            fun w : ℂ => 1 - Complex.exp (Complex.log (2 : ℂ) * (1 - w)) := by
          funext w
          rw [Complex.cpow_def_of_ne_zero (by norm_num)]
        rw [heq]
        exact (differentiableAt_const 1).sub
          (((differentiableAt_const 1).sub differentiableAt_id).const_mul _).cexp
      exact (hdiff1.mul (differentiableAt_riemannZeta hz)).congr_of_eventuallyEq
        (by filter_upwards [eventually_ne_nhds hz] with w hw using Function.update_of_ne hw ..)
    have hcont : ContinuousAt etaCont 1 := by
      rw [etaCont, continuousAt_update_same]
      have hg_deriv : HasDerivAt (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) (Real.log 2 : ℂ) 1 := by
        have heq : (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) =
            fun z : ℂ => 1 - Complex.exp ((Real.log 2 : ℂ) * (1 - z)) := by
          funext z
          rw [Complex.cpow_def_of_ne_zero (by norm_num),
            show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.ofReal_log (by norm_num)]
        rw [heq]
        have h1 : HasDerivAt (fun z : ℂ => (Real.log 2 : ℂ) * (1 - z)) (-(Real.log 2 : ℂ)) 1 := by
          have hd := ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id 1)).const_mul
            (Real.log 2 : ℂ)
          exact hd.congr_deriv (by ring)
        have h2 : HasDerivAt (fun z : ℂ => Complex.exp ((Real.log 2 : ℂ) * (1 - z)))
            (-(Real.log 2 : ℂ)) 1 := by
          have hd := h1.cexp
          exact hd.congr_deriv (by simp)
        exact ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub h2).congr_deriv (by ring)
      have hslope : Tendsto (fun z : ℂ => (z - 1)⁻¹ * (1 - (2 : ℂ) ^ (1 - z)))
          (𝓝[≠] 1) (𝓝 (Real.log 2 : ℂ)) := by
        have hs' := hasDerivAt_iff_tendsto_slope.mp hg_deriv
        refine hs'.congr fun z => ?_
        simp [slope, vsub_eq_sub, smul_eq_mul]
      have hprod := hslope.mul riemannZeta_residue_one
      rw [mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
      calc
        (z - 1)⁻¹ * (1 - (2 : ℂ) ^ (1 - z)) * ((z - 1) * riemannZeta z)
            = ((z - 1)⁻¹ * (z - 1)) * ((1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) := by ring
        _ = (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z := by rw [inv_mul_cancel₀ hsub, one_mul]
    exact (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff_punct hcont
      |>.differentiableAt).differentiableWithinAt

private lemma etaFun_eq_etaCont {s : ℂ} (hs : 0 < s.re) : etaFun s = etaCont s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := by
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    change 0 < (a • x + b • y).re
    simp only [add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : b = 1 := by linarith
      rw [hb']
      nlinarith
    · nlinarith [mul_lt_mul_of_pos_left hx' ha', mul_le_mul_of_nonneg_left hy'.le hb]
  have hEq := (differentiableOn_etaFun.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (differentiableOn_etaCont.analyticOnNhd hopen) hconv.isPreconnected
    (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp)
    (by
      refine eventuallyEq_of_mem
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp : 1 < (2 : ℂ).re))
        fun z hz => ?_
      have hz' : 1 < z.re := hz
      have hz1 : z ≠ 1 := fun h => by
        rw [h, Complex.one_re] at hz'
        linarith
      rw [etaFun_eq_of_one_lt_re hz', etaCont, Function.update_of_ne hz1])
  exact hEq hs

private lemma riemannZeta_ne_zero_of_real_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    riemannZeta (x : ℂ) ≠ 0 := by
  have hx_ne : (x : ℂ) ≠ 1 := by
    intro h
    have : x = 1 := Complex.ofReal_injective h
    linarith
  have heq : etaFun (x : ℂ) = (1 - (2 : ℂ) ^ (1 - (x : ℂ))) * riemannZeta (x : ℂ) := by
    rw [etaFun_eq_etaCont (by simpa using hx0), etaCont, Function.update_of_ne hx_ne]
  have hcast_term : ∀ n : ℕ, etaTerm n (x : ℂ) =
      (((2 * n + 1 : ℝ) ^ (-x) - (2 * n + 2 : ℝ) ^ (-x) : ℝ) : ℂ) := by
    intro n
    rw [etaTerm, Complex.ofReal_sub,
      show ((2 * n + 1 : ℕ) : ℂ) = (((2 * n + 1 : ℝ) : ℂ)) by push_cast; rfl,
      show ((2 * n + 2 : ℕ) : ℂ) = (((2 * n + 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1),
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 2)]
  have hsum_real : Summable (fun n : ℕ => ((2 * n + 1 : ℝ) ^ (-x) - (2 * n + 2 : ℝ) ^ (-x))) := by
    have hnorm : Summable (fun n : ℕ => (‖(x : ℂ)‖ + 1) * ((n + 1 : ℝ) ^ (x / 2 + 1))⁻¹) := by
      have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (x / 2 + 1))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by linarith)
      have hshift : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (x / 2 + 1))⁻¹) :=
        (hbase.comp_injective Nat.succ_injective).congr fun n => by
          simp [Nat.succ_eq_add_one]
      exact hshift.mul_left (‖(x : ℂ)‖ + 1)
    refine hnorm.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    · have hlt : (2 * n + 1 : ℝ) < (2 * n + 2 : ℝ) := by linarith
      have hpow : (2 * n + 2 : ℝ) ^ (-x) < (2 * n + 1 : ℝ) ^ (-x) :=
        Real.rpow_lt_rpow_of_neg (by positivity) hlt (by linarith)
      linarith
    · have hnonneg : 0 ≤ (2 * n + 1 : ℝ) ^ (-x) - (2 * n + 2 : ℝ) ^ (-x) := by
        have hlt : (2 * n + 1 : ℝ) < (2 * n + 2 : ℝ) := by linarith
        have hpow : (2 * n + 2 : ℝ) ^ (-x) < (2 * n + 1 : ℝ) ^ (-x) :=
          Real.rpow_lt_rpow_of_neg (by positivity) hlt (by linarith)
        linarith
      have h1 := norm_etaTerm_le (δ := x / 2) (R := ‖(x : ℂ)‖ + 1) (s := (x : ℂ)) (by linarith)
        (by simp only [Complex.ofReal_re]; linarith) (by linarith) n
      rw [hcast_term n, Complex.norm_real, Real.norm_of_nonneg hnonneg] at h1
      exact h1
  have hpos : 0 < ∑' n : ℕ, ((2 * n + 1 : ℝ) ^ (-x) - (2 * n + 2 : ℝ) ^ (-x)) := by
    refine hsum_real.tsum_pos (fun n => ?_) 0 ?_
    · have hlt : (2 * n + 1 : ℝ) < (2 * n + 2 : ℝ) := by linarith
      exact sub_nonneg.mpr (Real.rpow_lt_rpow_of_neg (by positivity) hlt (by linarith)).le
    · have hlt : (2 * (0 : ℕ) + 1 : ℝ) < (2 * (0 : ℕ) + 2 : ℝ) := by norm_num
      exact sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num) hlt (by linarith))
  have heta_eq : etaFun (x : ℂ) =
      ((∑' n : ℕ, ((2 * n + 1 : ℝ) ^ (-x) - (2 * n + 2 : ℝ) ^ (-x)) : ℝ) : ℂ) := by
    rw [etaFun, Complex.ofReal_tsum]
    exact tsum_congr hcast_term
  intro hz
  rw [hz, mul_zero, heta_eq] at heq
  have hzero : (∑' n : ℕ, ((2 * n + 1 : ℝ) ^ (-x) - (2 * n + 2 : ℝ) ^ (-x))) = 0 :=
    Complex.ofReal_injective heq
  linarith

private noncomputable def invZeta : ℂ → ℂ :=
  Function.update (fun w : ℂ => (riemannZeta w)⁻¹) 1 0

private def zetaDomain : Set ℂ :=
  {w : ℂ | w = 1 ∨ riemannZeta w ≠ 0}

private lemma isOpen_zetaDomain : IsOpen zetaDomain := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  rcases hw with rfl | hnz
  · have hne : ∀ᶠ z in 𝓝[≠] (1 : ℂ), (z - 1) * riemannZeta z ≠ 0 :=
      riemannZeta_residue_one.eventually_ne one_ne_zero
    rw [eventually_nhdsWithin_iff] at hne
    filter_upwards [hne] with z hz
    rcases eq_or_ne z 1 with rfl | hz1
    · exact Or.inl rfl
    · exact Or.inr (right_ne_zero_of_mul (hz hz1))
  · rcases eq_or_ne w 1 with rfl | hw1
    · have hne : ∀ᶠ z in 𝓝[≠] (1 : ℂ), (z - 1) * riemannZeta z ≠ 0 :=
        riemannZeta_residue_one.eventually_ne one_ne_zero
      rw [eventually_nhdsWithin_iff] at hne
      filter_upwards [hne] with z hz
      rcases eq_or_ne z 1 with rfl | hz1
      · exact Or.inl rfl
      · exact Or.inr (right_ne_zero_of_mul (hz hz1))
    · have hcont : ContinuousAt riemannZeta w := (differentiableAt_riemannZeta hw1).continuousAt
      filter_upwards [hcont.eventually_ne hnz] with z hz
      exact Or.inr hz

private lemma differentiableOn_invZeta : DifferentiableOn ℂ invZeta zetaDomain := by
  intro w hw
  rcases eq_or_ne w 1 with rfl | hw1
  · have hne : ∀ᶠ z in 𝓝[≠] (1 : ℂ), riemannZeta z ≠ 0 := by
      filter_upwards [riemannZeta_residue_one.eventually_ne one_ne_zero] with z hz
      exact right_ne_zero_of_mul hz
    have hdiff_punct : ∀ᶠ z in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ invZeta z := by
      filter_upwards [self_mem_nhdsWithin, hne] with z hz1 hznz
      exact ((differentiableAt_riemannZeta hz1).inv hznz).congr_of_eventuallyEq
        (by filter_upwards [eventually_ne_nhds hz1] with u hu using Function.update_of_ne hu ..)
    have hcont : ContinuousAt invZeta 1 := by
      rw [invZeta, continuousAt_update_same]
      have h1 : Tendsto (fun z : ℂ => z - 1) (𝓝[≠] 1) (𝓝 0) := by
        have hc : ContinuousAt (fun z : ℂ => z - 1) 1 :=
          (continuous_id.sub continuous_const).continuousAt
        simpa only [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun z : ℂ => ((z - 1) * riemannZeta z)⁻¹) (𝓝[≠] 1) (𝓝 1) := by
        simpa using riemannZeta_residue_one.inv₀ one_ne_zero
      have hprod := h1.mul h2
      rw [zero_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hsub, one_mul]
    exact (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff_punct hcont
      |>.differentiableAt).differentiableWithinAt
  · have hnz : riemannZeta w ≠ 0 := hw.resolve_left hw1
    have hdiff : DifferentiableAt ℂ invZeta w :=
      ((differentiableAt_riemannZeta hw1).inv hnz).congr_of_eventuallyEq
        (by filter_upwards [eventually_ne_nhds hw1] with u hu using Function.update_of_ne hu ..)
    exact hdiff.differentiableWithinAt

private lemma real_Icc_subset_zetaDomain {x : ℝ} (hx0 : 0 ≤ x) :
    (x : ℂ) ∈ zetaDomain := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · right
    rw [Complex.ofReal_zero, riemannZeta_zero]
    norm_num
  · rcases lt_trichotomy x 1 with hxlt | rfl | hxgt
    · exact Or.inr (riemannZeta_ne_zero_of_real_Ioo hxpos hxlt)
    · exact Or.inl (by simp)
    · exact Or.inr (riemannZeta_ne_zero_of_one_lt_re (by simpa using hxgt))

/-! Part 2: General Landau / Pringsheim theorem for non-negative Mellin integrals -/

private lemma real_exp_eq_tsum (x : ℝ) : Real.exp x = ∑' m : ℕ, x ^ m / (m.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma log_pow_mul_rpow_neg_le {t δ : ℝ} (ht : 1 < t) (hδ : 0 < δ) (m : ℕ) :
    (Real.log t) ^ m * t ^ (-δ) ≤ (m.factorial : ℝ) / δ ^ m := by
  have hu : 0 ≤ δ * Real.log t := mul_nonneg hδ.le (Real.log_nonneg ht.le)
  have hsum := Real.sum_le_exp_of_nonneg hu (m + 1)
  have hterm : (δ * Real.log t) ^ m / (m.factorial : ℝ) ≤ Real.exp (δ * Real.log t) := by
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    exact (Finset.single_le_sum (fun i _ => by positivity) hmem).trans hsum
  have hexp : Real.exp (δ * Real.log t) = t ^ δ := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans ht), mul_comm]
  rw [hexp, mul_pow, mul_div_assoc] at hterm
  have h1 : (Real.log t) ^ m ≤ (m.factorial : ℝ) / δ ^ m * t ^ δ := by
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hδp : (0 : ℝ) < δ ^ m := pow_pos hδ m
    rw [div_mul_eq_mul_div, le_div_iff₀ hδp, mul_comm ((Real.log t) ^ m)]
    have h2 : δ ^ m * (Real.log t) ^ m ≤ t ^ δ * (m.factorial : ℝ) := by
      rwa [← mul_div_assoc, div_le_iff₀ hfac] at hterm
    linarith
  have htpos : 0 < t := zero_lt_one.trans ht
  calc
    (Real.log t) ^ m * t ^ (-δ)
        ≤ ((m.factorial : ℝ) / δ ^ m * t ^ δ) * t ^ (-δ) :=
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg htpos.le _)
    _ = (m.factorial : ℝ) / δ ^ m * (t ^ δ * t ^ (-δ)) := mul_assoc _ _ _
    _ = (m.factorial : ℝ) / δ ^ m := by
      rw [← Real.rpow_add htpos, add_neg_cancel, Real.rpow_zero, mul_one]

private lemma hasDerivAt_ofReal_cpow_neg_add_one {t : ℝ} (ht : 0 < t) (s : ℂ) :
    HasDerivAt (fun z : ℂ => (t : ℂ) ^ (-(z + 1)))
      (-(Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1))) s := by
  have heq : (fun z : ℂ => (t : ℂ) ^ (-(z + 1))) =
      fun z : ℂ => Complex.exp ((Real.log t : ℂ) * (-(z + 1))) := by
    funext z
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.ofReal_log ht.le]
  rw [heq]
  have h1 : HasDerivAt (fun z : ℂ => (Real.log t : ℂ) * (-(z + 1))) (-(Real.log t : ℂ)) s := by
    have hd := (((hasDerivAt_id s).add_const (1 : ℂ)).neg).const_mul (Real.log t : ℂ)
    exact hd.congr_deriv (by ring)
  have h2 := h1.cexp
  have hval : Complex.exp ((Real.log t : ℂ) * (-(s + 1))) = (t : ℂ) ^ (-(s + 1)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.ofReal_log ht.le]
  rw [hval] at h2
  exact h2.congr_deriv (by ring)

private noncomputable def mellinDeriv (B : ℝ → ℝ) (m : ℕ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (1 : ℝ), (B t : ℂ) * (-(Real.log t : ℂ)) ^ m * (t : ℂ) ^ (-(s + 1))

private lemma aestronglyMeasurable_mellin_integrand {B : ℝ → ℝ} (hB_meas : Measurable B)
    (m : ℕ) (s : ℂ) :
    AEStronglyMeasurable
      (fun t : ℝ => (B t : ℂ) * (-(Real.log t : ℂ)) ^ m * (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
  have h1 : Measurable (fun t : ℝ => (B t : ℂ) * (-(Real.log t : ℂ)) ^ m) :=
    (Complex.measurable_ofReal.comp hB_meas).mul
      (((Complex.measurable_ofReal.comp Real.measurable_log).neg).pow_const m)
  have h2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := fun t ht =>
    (Complex.continuousAt_ofReal_cpow_const t (-(s + 1))
      (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt
  exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable measurableSet_Ioi)

private lemma integrableOn_mellin_real {B : ℝ → ℝ} (hB_meas : Measurable B)
    (hB_nn : ∀ t, 1 < t → 0 ≤ B t) {σ : ℝ}
    (hI : IntegrableOn (fun t : ℝ => B t * t ^ (-σ - 1)) (Set.Ioi (1 : ℝ)))
    (m : ℕ) {c : ℝ} (hc : σ < c) :
    IntegrableOn (fun t : ℝ => B t * (Real.log t) ^ m * t ^ (-c - 1)) (Set.Ioi (1 : ℝ)) := by
  have hδ : 0 < c - σ := sub_pos.mpr hc
  have hmeas : AEStronglyMeasurable (fun t : ℝ => B t * (Real.log t) ^ m * t ^ (-c - 1))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    ((hB_meas.mul (Real.measurable_log.pow_const m)).mul
      (measurable_id.pow_const (-c - 1))).aestronglyMeasurable
  refine (hI.const_mul ((m.factorial : ℝ) / (c - σ) ^ m)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := zero_lt_one.trans ht
  have hnn : 0 ≤ B t * (Real.log t) ^ m * t ^ (-c - 1) :=
    mul_nonneg (mul_nonneg (hB_nn t ht) (pow_nonneg (Real.log_nonneg ht.le) m))
      (Real.rpow_nonneg htpos.le _)
  rw [Real.norm_of_nonneg hnn]
  have hpow : t ^ (-c - 1) = t ^ (-σ - 1) * t ^ (-(c - σ)) := by
    rw [← Real.rpow_add htpos]
    congr 1
    ring
  rw [hpow]
  calc
    B t * (Real.log t) ^ m * (t ^ (-σ - 1) * t ^ (-(c - σ)))
        = ((Real.log t) ^ m * t ^ (-(c - σ))) * (B t * t ^ (-σ - 1)) := by ring
    _ ≤ ((m.factorial : ℝ) / (c - σ) ^ m) * (B t * t ^ (-σ - 1)) :=
      mul_le_mul_of_nonneg_right (log_pow_mul_rpow_neg_le ht hδ m)
        (mul_nonneg (hB_nn t ht) (Real.rpow_nonneg htpos.le _))

private lemma hasDerivAt_mellinDeriv {B : ℝ → ℝ} (hB_meas : Measurable B)
    (hB_nn : ∀ t, 1 < t → 0 ≤ B t) {σ : ℝ}
    (hI : IntegrableOn (fun t : ℝ => B t * t ^ (-σ - 1)) (Set.Ioi (1 : ℝ)))
    (m : ℕ) {s₀ : ℂ} (hs₀ : σ < s₀.re) :
    HasDerivAt (mellinDeriv B m) (mellinDeriv B (m + 1) s₀) s₀ := by
  set δ : ℝ := (s₀.re - σ) / 2
  have hδ : 0 < δ := by
    dsimp only [δ]
    linarith
  have hF_int : IntegrableOn
      (fun t : ℝ => (B t : ℂ) * (-(Real.log t : ℂ)) ^ m * (t : ℂ) ^ (-(s₀ + 1)))
      (Set.Ioi (1 : ℝ)) := by
    refine (integrableOn_mellin_real hB_meas hB_nn hI m hs₀).mono'
      (aestronglyMeasurable_mellin_integrand hB_meas m s₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hB_nn t ht),
      norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg ht.le),
      Complex.norm_cpow_eq_rpow_re_of_pos htpos, Complex.neg_re, Complex.add_re, Complex.one_re,
      show -(s₀.re + 1) = -s₀.re - 1 by ring]
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (1 : ℝ)))
    (s := Metric.ball s₀ δ)
    (F := fun z t => (B t : ℂ) * (-(Real.log t : ℂ)) ^ m * (t : ℂ) ^ (-(z + 1)))
    (F' := fun z t => (B t : ℂ) * (-(Real.log t : ℂ)) ^ (m + 1) * (t : ℂ) ^ (-(z + 1)))
    (bound := fun t => ((m + 1).factorial : ℝ) / δ ^ (m + 1) * (B t * t ^ (-σ - 1)))
    (Metric.ball_mem_nhds s₀ hδ)
    (Eventually.of_forall fun z => aestronglyMeasurable_mellin_integrand hB_meas m z)
    hF_int
    (aestronglyMeasurable_mellin_integrand hB_meas (m + 1) s₀)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have htpos : 0 < t := zero_lt_one.trans ht
      have hzre : σ + δ < z.re := by
        have hdist : ‖z - s₀‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
        have hre : |z.re - s₀.re| ≤ ‖z - s₀‖ := by
          rw [← Complex.sub_re]
          exact Complex.abs_re_le_norm (z - s₀)
        have hle := (abs_lt.mp (hre.trans_lt hdist)).1
        dsimp only [δ] at hle ⊢
        linarith
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hB_nn t ht),
        norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg ht.le),
        Complex.norm_cpow_eq_rpow_re_of_pos htpos, Complex.neg_re, Complex.add_re, Complex.one_re]
      have hle_pow : t ^ (-(z.re + 1)) ≤ t ^ (-(σ + δ) - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
      have hsplit : t ^ (-(σ + δ) - 1) = t ^ (-σ - 1) * t ^ (-δ) := by
        rw [← Real.rpow_add htpos]
        congr 1
        ring
      calc
        B t * Real.log t ^ (m + 1) * t ^ (-(z.re + 1))
            ≤ B t * Real.log t ^ (m + 1) * (t ^ (-σ - 1) * t ^ (-δ)) := by
              rw [← hsplit]
              exact mul_le_mul_of_nonneg_left hle_pow
                (mul_nonneg (hB_nn t ht) (pow_nonneg (Real.log_nonneg ht.le) _))
        _ = (Real.log t ^ (m + 1) * t ^ (-δ)) * (B t * t ^ (-σ - 1)) := by ring
        _ ≤ (((m + 1).factorial : ℝ) / δ ^ (m + 1)) * (B t * t ^ (-σ - 1)) :=
          mul_le_mul_of_nonneg_right (log_pow_mul_rpow_neg_le ht hδ (m + 1))
            (mul_nonneg (hB_nn t ht) (Real.rpow_nonneg htpos.le _)))
    (hI.const_mul (((m + 1).factorial : ℝ) / δ ^ (m + 1)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
      have htpos : 0 < t := zero_lt_one.trans ht
      have hd := (hasDerivAt_ofReal_cpow_neg_add_one htpos z).const_mul
        ((B t : ℂ) * (-(Real.log t : ℂ)) ^ m)
      exact hd.congr_deriv (by rw [pow_succ]; ring))
  exact hres.2

private lemma iteratedDeriv_mellinDeriv {B : ℝ → ℝ} (hB_meas : Measurable B)
    (hB_nn : ∀ t, 1 < t → 0 ≤ B t) {σ : ℝ}
    (hI : IntegrableOn (fun t : ℝ => B t * t ^ (-σ - 1)) (Set.Ioi (1 : ℝ)))
    (m : ℕ) :
    ∀ s : ℂ, σ < s.re → iteratedDeriv m (mellinDeriv B 0) s = mellinDeriv B m s := by
  induction m with
  | zero =>
    intro s _
    rw [iteratedDeriv_zero]
  | succ m ih =>
    intro s hs
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv m (mellinDeriv B 0) =ᶠ[𝓝 s] mellinDeriv B m := by
      refine eventuallyEq_of_mem
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs) fun z hz => ih z hz
    rw [heq.deriv_eq]
    exact (hasDerivAt_mellinDeriv hB_meas hB_nn hI m hs).deriv

private lemma mellinDeriv_ofReal {B : ℝ → ℝ} (m : ℕ) (c : ℝ) :
    mellinDeriv B m (c : ℂ) =
      (-1 : ℂ) ^ m * ((∫ t in Set.Ioi (1 : ℝ), B t * (Real.log t) ^ m * t ^ (-c - 1) : ℝ) : ℂ) := by
  have hof : ∫ t in Set.Ioi (1 : ℝ), ((B t * (Real.log t) ^ m * t ^ (-c - 1) : ℝ) : ℂ) =
      ((∫ t in Set.Ioi (1 : ℝ), B t * (Real.log t) ^ m * t ^ (-c - 1) : ℝ) : ℂ) :=
    integral_ofReal
  rw [mellinDeriv, ← hof, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have htpos : 0 < t := zero_lt_one.trans ht
  have hcpow : (t : ℂ) ^ (-((c : ℂ) + 1)) = ((t ^ (-c - 1) : ℝ) : ℂ) := by
    rw [show -((c : ℂ) + 1) = ((-c - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow htpos.le]
  rw [hcpow, show -(Real.log t : ℂ) = (-1 : ℂ) * (Real.log t : ℂ) by ring, mul_pow]
  push_cast
  ring

private lemma landau_step {B : ℝ → ℝ} (hB_meas : Measurable B)
    (hB_nn : ∀ t, 1 < t → 0 ≤ B t) {G : ℂ → ℂ} {σ R : ℝ} (hR : 0 < R)
    (hI : IntegrableOn (fun t : ℝ => B t * t ^ (-σ - 1)) (Set.Ioi (1 : ℝ)))
    (hEq : G =ᶠ[𝓝 ((σ + R / 4 : ℝ) : ℂ)] mellinDeriv B 0)
    (hG_ball : DifferentiableOn ℂ G (Metric.ball ((σ + R / 4 : ℝ) : ℂ) (7 / 4 * R))) :
    IntegrableOn (fun t : ℝ => B t * t ^ (-(σ - R / 2) - 1)) (Set.Ioi (1 : ℝ)) ∧
      G =ᶠ[𝓝 (((σ - R / 2) + R / 4 : ℝ) : ℂ)] mellinDeriv B 0 := by
  set c : ℝ := σ + R / 4
  set σ' : ℝ := σ - R / 2
  set d : ℝ := c - σ'
  have hd_eq : d = 3 / 4 * R := by
    dsimp only [d, c, σ']
    ring
  have hd_pos : 0 < d := by linarith
  have hσc : σ < c := by
    dsimp only [c]
    linarith
  have hσ'_ball : (σ' : ℂ) ∈ Metric.ball (c : ℂ) (7 / 4 * R) := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (by linarith : σ' - c < 0)]
    linarith
  have hTaylor := Complex.hasSum_taylorSeries_on_ball hG_ball hσ'_ball
  let I_m : ℕ → ℝ := fun m => ∫ t in Set.Ioi (1 : ℝ), B t * (Real.log t) ^ m * t ^ (-c - 1)
  have hterm : ∀ m : ℕ,
      (m.factorial : ℂ)⁻¹ • ((σ' : ℂ) - (c : ℂ)) ^ m • iteratedDeriv m G (c : ℂ) =
        (((d ^ m / (m.factorial : ℝ)) * I_m m : ℝ) : ℂ) := by
    intro m
    rw [hEq.iteratedDeriv_eq m, iteratedDeriv_mellinDeriv hB_meas hB_nn hI m (c : ℂ)
      (by simpa using hσc), mellinDeriv_ofReal]
    have hsub : (σ' : ℂ) - (c : ℂ) = (-1 : ℂ) * (d : ℂ) := by
      dsimp only [d]
      push_cast
      ring
    rw [hsub, mul_pow, smul_eq_mul, smul_eq_mul]
    have hneg1 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
      rw [← mul_pow]
      norm_num
    push_cast
    calc
      (m.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ m * (d : ℂ) ^ m * ((-1 : ℂ) ^ m * (I_m m : ℂ)))
          = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((d : ℂ) ^ m / (m.factorial : ℂ) * (I_m m : ℂ)) := by
            rw [div_eq_mul_inv]
            ring
      _ = (d : ℂ) ^ m / (m.factorial : ℂ) * (I_m m : ℂ) := by rw [hneg1, one_mul]
  have hsum_real : Summable (fun m : ℕ => (d ^ m / (m.factorial : ℝ)) * I_m m) := by
    have hsumC : Summable (fun m : ℕ => (((d ^ m / (m.factorial : ℝ)) * I_m m : ℝ) : ℂ)) := by
      refine hTaylor.summable.congr hterm
    exact (Complex.reCLM.summable hsumC).congr fun m => by
      simp only [Complex.reCLM_apply, Complex.ofReal_re]
  have hIm_nn : ∀ m : ℕ, 0 ≤ I_m m := fun m =>
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (mul_nonneg (hB_nn t ht) (pow_nonneg (Real.log_nonneg ht.le) m))
        (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  have hsum_enn_lt :
      (∑' m : ℕ, ENNReal.ofReal ((d ^ m / (m.factorial : ℝ)) * I_m m)) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (by positivity) (hIm_nn m)) hsum_real]
    exact ENNReal.ofReal_lt_top
  have hterm_lintegral : ∀ m : ℕ,
      ENNReal.ofReal ((d ^ m / (m.factorial : ℝ)) * I_m m) =
        ∫⁻ t in Set.Ioi (1 : ℝ),
          ENNReal.ofReal (B t * t ^ (-c - 1) * ((d * Real.log t) ^ m / (m.factorial : ℝ))) := by
    intro m
    have hint : IntegrableOn
        (fun t : ℝ => B t * t ^ (-c - 1) * ((d * Real.log t) ^ m / (m.factorial : ℝ)))
        (Set.Ioi (1 : ℝ)) := by
      have h1 := (integrableOn_mellin_real hB_meas hB_nn hI m hσc).const_mul
        (d ^ m / (m.factorial : ℝ))
      refine h1.congr (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [mul_pow]
      ring
    have heq_int : (d ^ m / (m.factorial : ℝ)) * I_m m =
        ∫ t in Set.Ioi (1 : ℝ),
          B t * t ^ (-c - 1) * ((d * Real.log t) ^ m / (m.factorial : ℝ)) := by
      dsimp only [I_m]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [mul_pow]
      ring
    rw [heq_int]
    refine ofReal_integral_eq_lintegral_ofReal hint ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (mul_nonneg (hB_nn t ht) (Real.rpow_nonneg (zero_lt_one.trans ht).le _))
      (div_nonneg (pow_nonneg (mul_nonneg hd_pos.le (Real.log_nonneg ht.le)) m)
        (Nat.cast_nonneg _))
  have hlint_lt :
      (∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (B t * t ^ (-σ' - 1))) < ⊤ := by
    have hmeas_m : ∀ m : ℕ, AEMeasurable
        (fun t : ℝ =>
          ENNReal.ofReal (B t * t ^ (-c - 1) * ((d * Real.log t) ^ m / (m.factorial : ℝ))))
        (volume.restrict (Set.Ioi (1 : ℝ))) := fun m =>
      (((hB_meas.mul (measurable_id.pow_const (-c - 1))).mul
        (((Real.measurable_log.const_mul d).pow_const m).div_const _)).ennreal_ofReal).aemeasurable
    have hswapped :
        (∫⁻ t in Set.Ioi (1 : ℝ),
          ∑' m : ℕ,
            ENNReal.ofReal (B t * t ^ (-c - 1) * ((d * Real.log t) ^ m / (m.factorial : ℝ)))) <
          ⊤ := by
      rw [lintegral_tsum hmeas_m]
      simpa only [← hterm_lintegral] using hsum_enn_lt
    have hae : (fun t : ℝ =>
        ∑' m : ℕ, ENNReal.ofReal (B t * t ^ (-c - 1) * ((d * Real.log t) ^ m / (m.factorial : ℝ))))
        =ᵐ[volume.restrict (Set.Ioi (1 : ℝ))]
        (fun t : ℝ => ENNReal.ofReal (B t * t ^ (-σ' - 1))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htpos : 0 < t := zero_lt_one.trans ht
      have hsum_t : Summable
          (fun m : ℕ => B t * t ^ (-c - 1) * ((d * Real.log t) ^ m / (m.factorial : ℝ))) :=
        (Real.summable_pow_div_factorial (d * Real.log t)).mul_left (B t * t ^ (-c - 1))
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m =>
          mul_nonneg (mul_nonneg (hB_nn t ht) (Real.rpow_nonneg htpos.le _))
            (div_nonneg (pow_nonneg (mul_nonneg hd_pos.le (Real.log_nonneg ht.le)) m)
              (Nat.cast_nonneg _))) hsum_t,
        tsum_mul_left, ← real_exp_eq_tsum,
        show Real.exp (d * Real.log t) = t ^ d by
          rw [Real.rpow_def_of_pos htpos, mul_comm],
        mul_assoc, ← Real.rpow_add htpos, show -c - 1 + d = -σ' - 1 by dsimp only [d]; ring]
    rwa [← lintegral_congr_ae hae]
  have hI' : IntegrableOn (fun t : ℝ => B t * t ^ (-σ' - 1)) (Set.Ioi (1 : ℝ)) := by
    refine ⟨(hB_meas.mul (measurable_id.pow_const (-σ' - 1))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hae_enorm : (fun t : ℝ => ‖B t * t ^ (-σ' - 1)‖ₑ)
        =ᵐ[volume.restrict (Set.Ioi (1 : ℝ))]
        (fun t : ℝ => ENNReal.ofReal (B t * t ^ (-σ' - 1))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hnn : 0 ≤ B t * t ^ (-σ' - 1) :=
        mul_nonneg (hB_nn t ht) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
      rw [Real.enorm_eq_ofReal hnn]
    rwa [lintegral_congr_ae hae_enorm]
  refine ⟨hI', ?_⟩
  let W : Set ℂ := Metric.ball (c : ℂ) (7 / 4 * R) ∩ {z : ℂ | σ' < z.re}
  have hW_open : IsOpen W :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hW_conv : Convex ℝ W := by
    refine (convex_ball (c : ℂ) (7 / 4 * R)).inter ?_
    intro x hx y hy a b ha hb hab
    have hx' : σ' < x.re := hx
    have hy' : σ' < y.re := hy
    change σ' < (a • x + b • y).re
    simp only [add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : b = 1 := by linarith
      rw [hb']
      nlinarith
    · have h1 : a * σ' < a * x.re := mul_lt_mul_of_pos_left hx' ha'
      have h2 : b * σ' ≤ b * y.re := mul_le_mul_of_nonneg_left hy'.le hb
      have h3 : a * σ' + b * σ' = σ' := by rw [← add_mul, hab, one_mul]
      linarith
  have hF_diffW : DifferentiableOn ℂ (mellinDeriv B 0) W := fun z hz =>
    (hasDerivAt_mellinDeriv hB_meas hB_nn hI' 0 hz.2).differentiableAt.differentiableWithinAt
  have hG_diffW : DifferentiableOn ℂ G W := hG_ball.mono Set.inter_subset_left
  have hcW : (c : ℂ) ∈ W := by
    refine ⟨Metric.mem_ball_self (by linarith), ?_⟩
    change σ' < (c : ℂ).re
    simp only [Complex.ofReal_re]
    dsimp only [c, σ']
    linarith
  have hc'W : ((σ' + R / 4 : ℝ) : ℂ) ∈ W := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (by dsimp only [c, σ']; linarith)]
      dsimp only [c, σ']
      linarith
    · change σ' < ((σ' + R / 4 : ℝ) : ℂ).re
      simp only [Complex.ofReal_re]
      linarith
  have hEqW := (hG_diffW.analyticOnNhd hW_open).eqOn_of_preconnected_of_eventuallyEq
    (hF_diffW.analyticOnNhd hW_open) hW_conv.isPreconnected hcW hEq
  exact eventuallyEq_of_mem (hW_open.mem_nhds hc'W) hEqW

private lemma exists_uniform_ball_of_Icc {a b : ℝ} (hab : a ≤ b) {U : Set ℂ} (hU : IsOpen U)
    (hsub : ∀ σ ∈ Set.Icc a b, (σ : ℂ) ∈ U) :
    ∃ R > 0, ∀ σ ∈ Set.Icc a b, Metric.ball (σ : ℂ) (2 * R) ⊆ U := by
  have hrad : ∀ z ∈ Complex.ofReal '' Set.Icc a b,
      ∃ r > 0, Metric.ball z (2 * r) ⊆ U := by
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU (σ : ℂ) (hsub σ hσ)
    exact ⟨ρ / 2, by linarith, by simpa [show 2 * (ρ / 2) = ρ by ring] using hball⟩
  choose r hr_pos hr_ball using hrad
  let K : Set ℂ := Complex.ofReal '' Set.Icc a b
  have hK_comp : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hcover : K ⊆ ⋃ (z : K), Metric.ball z.1 (r z.1 z.2) := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_pos z hz)⟩
  obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover (fun z : K => Metric.ball z.1 (r z.1 z.2))
    (fun _ => Metric.isOpen_ball) hcover
  have haK : (a : ℂ) ∈ K := ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩
  have hs_ne : s.Nonempty := by
    have ha_mem := hs haK
    simp only [Set.mem_iUnion] at ha_mem
    obtain ⟨z, hz, _⟩ := ha_mem
    exact ⟨z, hz⟩
  let R : ℝ := (s.inf' hs_ne fun z => r z.1 z.2) / 2
  have hR_pos : 0 < R := by
    dsimp only [R]
    have hinf : 0 < s.inf' hs_ne fun z => r z.1 z.2 :=
      (Finset.lt_inf'_iff hs_ne).mpr fun z _ => hr_pos z.1 z.2
    linarith
  refine ⟨R, hR_pos, fun σ hσ w hw => ?_⟩
  have hσK : (σ : ℂ) ∈ K := ⟨σ, hσ, rfl⟩
  have hmem := hs hσK
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨z, hzs, hσz⟩ := hmem
  have hR_le : 2 * R ≤ r z.1 z.2 := by
    dsimp only [R]
    have hle := Finset.inf'_le (f := fun u : K => r u.1 u.2) hzs
    linarith
  have hwz : w ∈ Metric.ball z.1 (2 * r z.1 z.2) := by
    rw [Metric.mem_ball] at hw hσz ⊢
    calc
      dist w z.1 ≤ dist w (σ : ℂ) + dist (σ : ℂ) z.1 := dist_triangle _ _ _
      _ < 2 * R + r z.1 z.2 := add_lt_add hw hσz
      _ ≤ 2 * r z.1 z.2 := by linarith
  exact hr_ball z.1 z.2 hwz

private lemma landau_theorem {B : ℝ → ℝ} (hB_meas : Measurable B)
    (hB_nn : ∀ t, 1 < t → 0 ≤ B t) {G : ℂ → ℂ} {U : Set ℂ} {a b : ℝ} (hab : a ≤ b)
    (hU_open : IsOpen U) (hU_sub : ∀ σ ∈ Set.Icc a b, (σ : ℂ) ∈ U)
    (hG_diff : DifferentiableOn ℂ G U)
    (hIb : IntegrableOn (fun t : ℝ => B t * t ^ (-b - 1)) (Set.Ioi (1 : ℝ)))
    (hEq : ∀ s : ℂ, b < s.re → G s = mellinDeriv B 0 s) :
    IntegrableOn (fun t : ℝ => B t * t ^ (-a - 1)) (Set.Ioi (1 : ℝ)) := by
  obtain ⟨R, hR_pos, hR_ball⟩ := exists_uniform_ball_of_Icc hab hU_open hU_sub
  have hstep_ind : ∀ k : ℕ, (∀ j < k, a ≤ b - (j : ℝ) * (R / 2)) →
      IntegrableOn (fun t : ℝ => B t * t ^ (-(b - (k : ℝ) * (R / 2)) - 1)) (Set.Ioi (1 : ℝ)) ∧
        G =ᶠ[𝓝 (((b - (k : ℝ) * (R / 2)) + R / 4 : ℝ) : ℂ)] mellinDeriv B 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      refine ⟨hIb, ?_⟩
      refine eventuallyEq_of_mem
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by change b < ((b + R / 4 : ℝ) : ℂ).re; simp only [Complex.ofReal_re]; linarith)) hEq
    | succ k ih =>
      intro hk
      obtain ⟨hIk, hEqk⟩ := ih fun j hj => hk j (Nat.lt_succ_of_lt hj)
      set σk : ℝ := b - (k : ℝ) * (R / 2)
      have hσk_mem : σk ∈ Set.Icc a b := by
        refine ⟨hk k (Nat.lt_succ_self k), ?_⟩
        dsimp only [σk]
        have : 0 ≤ (k : ℝ) * (R / 2) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
        linarith
      have hball_sub : Metric.ball ((σk + R / 4 : ℝ) : ℂ) (7 / 4 * R) ⊆ U := by
        intro z hz
        refine hR_ball σk hσk_mem ?_
        rw [Metric.mem_ball] at hz ⊢
        have hdist : dist ((σk + R / 4 : ℝ) : ℂ) (σk : ℂ) = R / 4 := by
          rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            show σk + R / 4 - σk = R / 4 by ring, abs_of_pos (by linarith)]
        calc
          dist z (σk : ℂ) ≤ dist z ((σk + R / 4 : ℝ) : ℂ) + dist ((σk + R / 4 : ℝ) : ℂ) (σk : ℂ) :=
            dist_triangle _ _ _
          _ < 7 / 4 * R + R / 4 := by rw [hdist]; linarith
          _ = 2 * R := by ring
      have hnext := landau_step hB_meas hB_nn hR_pos hIk hEqk (hG_diff.mono hball_sub)
      have heq_next : b - ((k + 1 : ℕ) : ℝ) * (R / 2) = σk - R / 2 := by
        dsimp only [σk]
        push_cast
        ring
      rw [heq_next]
      exact hnext
  set K : ℕ := ⌊(b - a) / (R / 2)⌋₊ + 1
  have hK_pre : ∀ j < K, a ≤ b - (j : ℝ) * (R / 2) := by
    intro j hj
    have hj_le : j ≤ ⌊(b - a) / (R / 2)⌋₊ := Nat.lt_succ_iff.mp hj
    have hj_real : (j : ℝ) ≤ (b - a) / (R / 2) :=
      (Nat.cast_le.mpr hj_le).trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) (by linarith)))
    have hmul : (j : ℝ) * (R / 2) ≤ b - a := (le_div_iff₀ (by linarith)).mp hj_real
    linarith
  have hIK := (hstep_ind K hK_pre).1
  have hK_lt : b - (K : ℝ) * (R / 2) < a := by
    have hlt : (b - a) / (R / 2) < (K : ℝ) := by
      dsimp only [K]
      exact_mod_cast Nat.lt_floor_add_one ((b - a) / (R / 2))
    have hmul : b - a < (K : ℝ) * (R / 2) := (div_lt_iff₀ (by linarith)).mp hlt
    linarith
  refine hIK.mono' ((hB_meas.mul (measurable_id.pow_const (-a - 1))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := zero_lt_one.trans ht
  have hnn : 0 ≤ B t * t ^ (-a - 1) := mul_nonneg (hB_nn t ht) (Real.rpow_nonneg htpos.le _)
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) (hB_nn t ht)


open Set Asymptotics
open scoped Topology

private noncomputable def muR (n : ℕ) : ℝ := ArithmeticFunction.moebius n

private lemma muR_norm (n : ℕ) : ‖muR n‖ ≤ 1 := by
  rw [Real.norm_eq_abs, muR]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

private lemma geo_term {x : ℝ} (n : ℕ) :
    Real.exp (-((n : ℝ) + 1) / x) = (Real.exp (-x⁻¹)) ^ (n + 1) := by
  rw [← Real.exp_nat_mul]
  push_cast
  congr 1
  ring

private lemma summable_norm_terms {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ => ‖muR (n + 1) * Real.exp (-((n : ℝ) + 1) / x)‖ := by
  let r := Real.exp (-x⁻¹)
  have hrp : 0 < r := Real.exp_pos _
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr hx))
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((summable_geometric_of_lt_one hrp.le hr).mul_right r)
  intro n
  rw [norm_mul, geo_term, norm_pow, Real.norm_of_nonneg hrp.le, pow_succ]
  exact mul_le_of_le_one_left (by positivity) (muR_norm _)

private lemma F_norm_le_exp {x : ℝ} (hx : 0 < x) :
    ‖OMA.S_mo_347741.F x‖ ≤ (Real.exp x⁻¹ - 1)⁻¹ := by
  let r := Real.exp (-x⁻¹)
  have hrp : 0 < r := Real.exp_pos _
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr hx))
  have hn := summable_norm_terms hx
  change ‖∑' n : ℕ, muR (n + 1) * Real.exp (-((n : ℝ) + 1) / x)‖ ≤ _
  have hsum : (∑' n : ℕ, r ^ n * r) = (Real.exp x⁻¹ - 1)⁻¹ := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hrp.le hr]
    dsimp [r]
    rw [Real.exp_neg]
    have hp : 1 < Real.exp x⁻¹ := Real.one_lt_exp_iff.mpr (inv_pos.mpr hx)
    field_simp [hp.ne', (Real.exp_pos x⁻¹).ne']
  rw [← hsum]
  refine (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun n => ?_)
    ((summable_geometric_of_lt_one hrp.le hr).mul_right r))
  rw [norm_mul, geo_term, norm_pow, Real.norm_of_nonneg hrp.le, pow_succ]
  exact mul_le_of_le_one_left (by positivity) (muR_norm _)

private lemma F_norm_le_pow {x : ℝ} (hx : 0 < x) (n : ℕ) (hn : 0 < n) :
    ‖OMA.S_mo_347741.F x‖ ≤ (n.factorial : ℝ) * x ^ n := by
  have ht : 0 < x⁻¹ := inv_pos.mpr hx
  have hpair : ({0, n} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
    omega
  have hb := (Finset.sum_le_sum_of_subset_of_nonneg hpair
      (fun i _ _ => by positivity : ∀ i ∈ Finset.range (n + 1), i ∉ ({0, n} : Finset ℕ) →
        0 ≤ x⁻¹ ^ i / (i.factorial : ℝ))).trans (Real.sum_le_exp_of_nonneg ht.le (n + 1))
  rw [Finset.sum_pair hn.ne'.symm] at hb
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hb
  refine (F_norm_le_exp hx).trans ?_
  have hlow : x⁻¹ ^ n / (n.factorial : ℝ) ≤ Real.exp x⁻¹ - 1 := by linarith
  have hlop : 0 < x⁻¹ ^ n / (n.factorial : ℝ) := by positivity
  calc
    (Real.exp x⁻¹ - 1)⁻¹ ≤ (x⁻¹ ^ n / (n.factorial : ℝ))⁻¹ := inv_le_inv₀ (hlop.trans_le hlow) hlop |>.mpr (by exact hlow)
    _ = _ := by rw [inv_pow, inv_div, div_inv_eq_mul]

private lemma F_norm_le {x : ℝ} (hx : 0 < x) : ‖OMA.S_mo_347741.F x‖ ≤ x := by
  simpa using F_norm_le_pow hx 1 (by decide)

private lemma F_meas : Measurable OMA.S_mo_347741.F := by
  unfold OMA.S_mo_347741.F
  exact Measurable.tsum fun n => (Real.continuous_exp.measurable.comp
    (measurable_const.div measurable_id)).const_mul _

private noncomputable def plusF := (Ioi (0 : ℝ)).indicator OMA.S_mo_347741.F

private lemma plusF_meas : Measurable plusF := F_meas.indicator measurableSet_Ioi

private lemma plusF_norm_le (x : ℝ) : ‖plusF x‖ ≤ ‖x‖ := by
  by_cases h : x ∈ Ioi (0 : ℝ)
  · change 0 < x at h
    simpa [plusF, h, Real.norm_of_nonneg h.le] using F_norm_le h
  · simp [plusF, h]

private lemma loc_integrable_real_complex {f : ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ x, ‖f x‖ ≤ ‖x‖) :
    LocallyIntegrableOn (fun x => (f x : ℂ)) (Ioi (0 : ℝ)) := by
  apply (continuous_id.locallyIntegrable.locallyIntegrableOn (s := Ioi (0 : ℝ))).mono
    (Complex.measurable_ofReal.comp hf).aestronglyMeasurable
  exact Eventually.of_forall (fun x => by simpa only [Function.comp_apply, id_eq, Complex.norm_real] using hbound x)

private lemma mellin_moebius {s : ℂ} (hs : 1 < s.re) :
    mellin (fun x => (plusF x : ℂ)) (-s) = Complex.Gamma s * (riemannZeta s)⁻¹ := by
  let c (n : ℕ) : ℂ := (muR (n + 1) : ℂ)
  let p (n : ℕ) : ℝ := (n : ℝ) + 1
  have hsum : Summable fun n => ‖c n‖ / p n ^ s.re := by
    apply Summable.of_nonneg_of_le (f := fun n => (p n ^ s.re)⁻¹) (fun _ => by positivity) _ ?_
    · intro n
      rw [show c n = (muR (n + 1) : ℂ) from rfl, Complex.norm_real]
      simpa only [one_div] using div_le_div_of_nonneg_right (muR_norm _) (by dsimp [p]; positivity)
    · simpa [p, one_div] using (summable_nat_add_iff 1).mpr
        (Real.summable_nat_rpow_inv.mpr hs)
  have hhas (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasSum (fun n => c n * Real.exp (-p n * t)) (plusF t⁻¹ : ℂ) := by
    have ht' : 0 < t⁻¹ := inv_pos.mpr ht
    have h := Complex.hasSum_ofReal.mpr (summable_norm_terms ht').of_norm.hasSum
    change HasSum (fun n : ℕ => ((muR (n + 1) * Real.exp (-((n : ℝ) + 1) / t⁻¹) : ℝ) : ℂ))
      (OMA.S_mo_347741.F t⁻¹ : ℂ) at h
    simp only [plusF, Set.indicator_of_mem (show t⁻¹ ∈ Ioi (0 : ℝ) from ht'), c, p]
    simpa only [div_inv_eq_mul, Complex.ofReal_mul] using h
  have h := hasSum_mellin (a := c) (p := p) (fun n => Or.inr (by dsimp [p]; positivity))
    (zero_lt_one.trans hs) hhas hsum
  rw [mellin_comp_inv (fun x => (plusF x : ℂ))] at h
  have hl := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at hl
  have hls : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = (riemannZeta s)⁻¹ :=
    eq_inv_of_mul_eq_one_right hl
  have hlsum := (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hsumm : Summable (LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) s) := hlsum
  have href : ∑' n, c n / (p n : ℂ) ^ s = (riemannZeta s)⁻¹ := by
    rw [← hls]
    unfold LSeries
    rw [hsumm.tsum_eq_zero_add]
    simp only [LSeries.term, ↓reduceIte, zero_add]
    apply tsum_congr
    intro n
    simp [c, p, muR]
  calc
    mellin (fun x => (plusF x : ℂ)) (-s) =
        ∑' n, Complex.Gamma s * c n / (p n : ℂ) ^ s := h.tsum_eq.symm
    _ = Complex.Gamma s * (riemannZeta s)⁻¹ := by simp_rw [mul_div_assoc, tsum_mul_left, href]

private noncomputable def sqrtTail := (Ioi (1 : ℝ)).indicator Real.sqrt

private noncomputable def positiveTail (c e : ℝ) :=
  (Ioi (1 : ℝ)).indicator (fun x => max 0 (c * Real.sqrt x + e * OMA.S_mo_347741.F x))

private noncomputable def correction (c e : ℝ) (x : ℝ) :=
  positiveTail c e x - c * sqrtTail x - e * plusF x

private lemma positiveTail_meas (c e : ℝ) : Measurable (positiveTail c e) :=
  (measurable_const.max ((Real.continuous_sqrt.measurable.const_mul _).add
    (F_meas.const_mul _))).indicator measurableSet_Ioi

private lemma positiveTail_nonneg (c e : ℝ) (x : ℝ) : 0 ≤ positiveTail c e x := by
  by_cases h : x ∈ Ioi (1 : ℝ)
  · exact (Set.indicator_of_mem h _).ge.trans' (le_max_left _ _)
  · simp [positiveTail, h]

private lemma correction_meas (c e : ℝ) : Measurable (correction c e) :=
  ((positiveTail_meas c e).sub ((Real.continuous_sqrt.measurable.indicator measurableSet_Ioi).const_mul _)).sub
    (plusF_meas.const_mul _)

private lemma correction_norm_le {c e : ℝ} (hc : 0 ≤ c) (he : ‖e‖ = 1) (x : ℝ) :
    ‖correction c e x‖ ≤ ‖x‖ := by
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · have hx0 : x ∈ Ioi (0 : ℝ) := zero_lt_one.trans (show 1 < x from hx)
    have hsum : 0 ≤ c * Real.sqrt x := mul_nonneg hc (Real.sqrt_nonneg _)
    simp only [correction, positiveTail, sqrtTail, plusF, Set.indicator_of_mem hx,
      Set.indicator_of_mem hx0]
    by_cases hv : 0 ≤ c * Real.sqrt x + e * OMA.S_mo_347741.F x
    · rw [max_eq_right hv]
      have hz : c * Real.sqrt x + e * OMA.S_mo_347741.F x -
          c * Real.sqrt x - e * OMA.S_mo_347741.F x = 0 := by ring
      rw [hz, norm_zero]
      exact norm_nonneg _
    · rw [max_eq_left (le_of_not_ge hv), zero_sub,
        show -(c * Real.sqrt x) - e * OMA.S_mo_347741.F x =
          -(c * Real.sqrt x + e * OMA.S_mo_347741.F x) by ring,
        norm_neg, Real.norm_of_nonpos (le_of_not_ge hv)]
      calc
        -(c * Real.sqrt x + e * OMA.S_mo_347741.F x) ≤ -(e * OMA.S_mo_347741.F x) := by linarith
        _ ≤ ‖e * OMA.S_mo_347741.F x‖ := neg_le_abs _
        _ = ‖OMA.S_mo_347741.F x‖ := by rw [norm_mul, he, one_mul]
        _ ≤ ‖x‖ := (F_norm_le hx0).trans (le_abs_self x)
  · simpa [correction, positiveTail, sqrtTail, hx, norm_mul, he] using plusF_norm_le x

private lemma correction_top {c e : ℝ}
    (hsign : ∀ᶠ x : ℝ in atTop, 0 ≤ c * Real.sqrt x + e * OMA.S_mo_347741.F x) :
    ∀ᶠ x : ℝ in atTop, correction c e x = 0 := by
  filter_upwards [hsign, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hx0 : x ∈ Ioi (0 : ℝ) := zero_lt_one.trans hx1
  simp only [correction, positiveTail, sqrtTail, plusF,
    Set.indicator_of_mem (show x ∈ Ioi (1 : ℝ) from hx1), Set.indicator_of_mem hx0, max_eq_right hx]
  ring

private lemma plusF_bot (n : ℕ) (hn : 0 < n) :
    (fun x => (plusF x : ℂ)) =O[𝓝[>] 0] (fun x : ℝ => x ^ (n : ℝ)) := by
  apply IsBigO.of_bound (n.factorial : ℝ)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : 0 < x := hx
  simpa only [Complex.norm_real, plusF, Set.indicator_of_mem hx, Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg hx0.le n)] using F_norm_le_pow hx0 n hn

private lemma mellin_plusF_convergent {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (fun x => (plusF x : ℂ)) (-s) := by
  obtain ⟨n, hn⟩ := exists_nat_gt s.re
  have hn0 : 0 < n := by exact_mod_cast ((zero_lt_one.trans hs).trans hn)
  apply mellinConvergent_of_isBigO_rpow (a := -1) (b := -(n : ℝ))
    (loc_integrable_real_complex plusF_meas plusF_norm_le)
  · exact IsBigO.of_bound 1 (Eventually.of_forall fun x => by
      simpa only [Complex.norm_real, neg_neg, Real.rpow_one, one_mul] using plusF_norm_le x)
  · rwa [Complex.neg_re, neg_lt_neg_iff]
  · simpa using plusF_bot n hn0
  · rwa [Complex.neg_re, neg_lt_neg_iff]

private lemma correction_ready {c e : ℝ} (hc : 0 ≤ c) (he : ‖e‖ = 1)
    (hsign : ∀ᶠ x : ℝ in atTop, 0 ≤ c * Real.sqrt x + e * OMA.S_mo_347741.F x)
    (s : ℂ) : MellinConvergent (fun x => (correction c e x : ℂ)) (-s) ∧
      DifferentiableAt ℂ (fun z => mellin (fun x => (correction c e x : ℂ)) (-z)) s := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (s.re) 0)
  have hn0 : 0 < n := by exact_mod_cast ((le_max_right s.re 0).trans_lt hn)
  have hl := loc_integrable_real_complex (correction_meas c e) (correction_norm_le hc he)
  have htop : (fun x => (correction c e x : ℂ)) =O[atTop]
      (fun x : ℝ => x ^ (-((-s).re + 1))) := by
    apply IsBigO.of_bound 0
    filter_upwards [correction_top hsign] with x hx
    simp [hx]
  have hbot : (fun x => (correction c e x : ℂ)) =O[𝓝[>] 0] (fun x : ℝ => x ^ (-(-(n : ℝ)))) := by
    apply IsBigO.of_bound (n.factorial : ℝ)
    filter_upwards [self_mem_nhdsWithin, eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num) |>.filter_mono
      nhdsWithin_le_nhds] with x hx hx1
    have h1 : x ∉ Ioi (1 : ℝ) := fun h => (not_lt_of_ge hx1.le) h
    have hx0 : 0 < x := hx
    simpa only [Complex.norm_real, correction, positiveTail, sqrtTail, plusF,
      Set.indicator_of_notMem h1, Set.indicator_of_mem hx, mul_zero, sub_zero, zero_sub,
      norm_neg, norm_mul, he, one_mul, neg_neg, Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg hx0.le n)] using F_norm_le_pow hx0 n hn0
  have hb : -(n : ℝ) < (-s).re := by rw [Complex.neg_re, neg_lt_neg_iff]; exact (le_max_left _ _).trans_lt hn
  exact ⟨mellinConvergent_of_isBigO_rpow hl htop (lt_add_one _) hbot hb,
    (mellin_differentiableAt_of_isBigO_rpow hl htop (lt_add_one _) hbot hb).comp s
      differentiableAt_id.neg⟩

private lemma squareRootMellin {s : ℂ} (hs : 1 / 2 < s.re) :
    HasMellin (fun x => (sqrtTail x : ℂ)) (-s) (1 / (s - 1 / 2)) := by
  have hpow : (-s - 1 + (1 / 2 : ℂ)).re < -1 := by
    simp [Complex.add_re, Complex.sub_re, Complex.neg_re]
    linarith
  have hc : EqOn (fun x : ℝ => (x : ℂ) ^ (-s - 1) • (sqrtTail x : ℂ))
      ((Ioi (1 : ℝ)).indicator (fun x : ℝ => (x : ℂ) ^ (-s - 1 + (1 / 2 : ℂ)))) (Ioi 0) := by
    intro x hx
    by_cases h : x ∈ Ioi (1 : ℝ)
    · simp only [sqrtTail, Set.indicator_of_mem h, smul_eq_mul]
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_of_lt hx), ← Complex.cpow_add _ _
        (Complex.ofReal_ne_zero.mpr (ne_of_gt hx))]
      norm_num
    · simp [sqrtTail, h]
  unfold HasMellin MellinConvergent mellin
  rw [integrableOn_congr_fun hc measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi hc]
  simp_rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))]
  refine ⟨(integrableOn_Ioi_cpow_of_lt hpow zero_lt_one).mono_measure Measure.restrict_le_self, ?_⟩
  rw [integral_Ioi_cpow_of_lt hpow zero_lt_one, ofReal_one, one_cpow]
  have he : -s - 1 + (1 / 2 : ℂ) + 1 = -(s - 1 / 2) := by ring
  rw [he, div_neg, neg_div]
  ring


open Asymptotics
open scoped Topology

private lemma gamma_diff_of_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gamma s := by
  apply Complex.differentiableAt_Gamma
  intro n hn
  have := congrArg Complex.re hn
  simp at this
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma tail_integral_eq (c e : ℝ) (s : ℂ) :
    mellin (fun x => (positiveTail c e x : ℂ)) (-s) = mellinDeriv (positiveTail c e) 0 s := by
  unfold mellin mellinDeriv
  simp only [pow_zero, mul_one, smul_eq_mul]
  have hfun : EqOn (fun x : ℝ => (x : ℂ) ^ (-s - 1) * (positiveTail c e x : ℂ))
      ((Set.Ioi (1 : ℝ)).indicator (fun x : ℝ =>
        (positiveTail c e x : ℂ) * (x : ℂ) ^ (-(s + 1)))) (Set.Ioi 0) := by
    intro x _
    by_cases hx : x ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem hx, mul_comm, show -s - 1 = -(s + 1) by ring]
    · simp [positiveTail, hx]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))]

private lemma tail_real_integrable {c e : ℝ} {s : ℝ}
    (h : MellinConvergent (fun x => (positiveTail c e x : ℂ)) (-(s : ℂ))) :
    IntegrableOn (fun x : ℝ => positiveTail c e x * x ^ (-s - 1)) (Set.Ioi 1) := by
  have h' := h.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  have hi : IntegrableOn (fun x : ℝ =>
      ‖(x : ℂ) ^ (-(s : ℂ) - 1) • (positiveTail c e x : ℂ)‖) (Set.Ioi 1) := h'.norm
  refine hi.congr_fun ?_ measurableSet_Ioi
  intro x hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  change ‖(x : ℂ) ^ (-(s : ℂ) - 1) * (positiveTail c e x : ℂ)‖ = _
  rw [norm_mul, Complex.norm_real, norm_cpow_eq_rpow_re_of_pos hx0,
    Real.norm_of_nonneg (positiveTail_nonneg _ _ _), mul_comm]
  simp

private lemma tail_numerical_identity {c e : ℝ} (hc : 0 ≤ c) (he : ‖e‖ = 1)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 ≤ c * Real.sqrt x + e * OMA.S_mo_347741.F x)
    {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (fun x => (positiveTail c e x : ℂ)) (-s) ∧
      mellinDeriv (positiveTail c e) 0 s =
        (c : ℂ) / (s - 1 / 2) + (e : ℂ) * (Complex.Gamma s * invZeta s) +
          mellin (fun x => (correction c e x : ℂ)) (-s) := by
  have hW := squareRootMellin (by linarith : 1 / 2 < s.re)
  have hF := mellin_plusF_convergent hs
  have hD := (correction_ready hc he hpos s).1
  have hCW := hasMellin_const_smul hW.1 (c : ℂ)
  have hEF := hasMellin_const_smul hF (e : ℂ)
  have hX := hasMellin_add hCW.1 hEF.1
  have hB := hasMellin_add hX.1 hD
  have hfun : (fun x : ℝ => (c : ℂ) • (sqrtTail x : ℂ) + (e : ℂ) • (plusF x : ℂ) +
      (correction c e x : ℂ)) = fun x => (positiveTail c e x : ℂ) := by
    funext x
    simp only [correction, smul_eq_mul, ofReal_sub, ofReal_mul]
    ring
  rw [hfun] at hB
  refine ⟨hB.1, ?_⟩
  rw [← tail_integral_eq, hB.2, hX.2, hCW.2, hEF.2, hW.2, mellin_moebius hs,
    smul_eq_mul, smul_eq_mul, mul_one_div]
  have hs1 : s ≠ 1 := by
    intro h
    simp [h] at hs
  rw [invZeta, Function.update_of_ne hs1]

private lemma tail_norm_le_real {c e : ℝ} (s : ℂ) :
    ‖mellinDeriv (positiveTail c e) 0 s‖ ≤
      (mellinDeriv (positiveTail c e) 0 (s.re : ℂ)).re := by
  rw [mellinDeriv_ofReal]
  simp only [pow_zero, one_mul, ofReal_re]
  unfold mellinDeriv
  simp only [pow_zero, mul_one]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change ‖(positiveTail c e x : ℂ) * (x : ℂ) ^ (-(s + 1))‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (positiveTail_nonneg _ _ _),
    norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hx)]
  simp [Complex.neg_re, Complex.add_re, sub_eq_add_neg, add_comm]

private lemma gamma_lower_bound_for_tail (ρ : ℂ) (hρr : ρ.re = 1 / 2) (hρi : ρ.im ≠ 0)
    (L : ℝ) (hL : 0 < L)
    (hζ : ∀ᶠ u : ℝ in 𝓝[>] 0, ‖riemannZeta (ρ + u)‖ ≤ L * u)
    {c e : ℝ} (hc : 0 < c) (he : ‖e‖ = 1)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 ≤ c * Real.sqrt x + e * OMA.S_mo_347741.F x) :
    ‖Complex.Gamma ρ‖ ≤ L * c := by
  let M := mellinDeriv (positiveTail c e) 0
  let R (s : ℂ) := mellin (fun x => (correction c e x : ℂ)) (-s)
  let P (s : ℂ) := (c : ℂ) / (s - 1 / 2)
  let G (s : ℂ) := P s + (e : ℂ) * (Complex.Gamma s * invZeta s) + R s
  let U := zetaDomain ∩ {s : ℂ | 1 / 2 < s.re}
  have hU : IsOpen U := isOpen_zetaDomain.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hR (s : ℂ) : DifferentiableAt ℂ R s := (correction_ready hc.le he hpos s).2
  have hP (s : ℂ) (hs : s ≠ 1 / 2) : DifferentiableAt ℂ P s :=
    (differentiableAt_const (c : ℂ)).div (differentiableAt_id.sub_const _) (sub_ne_zero.mpr hs)
  have hnehalf (s : ℂ) (hs : 1 / 2 < s.re) : s ≠ 1 / 2 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have hG : DifferentiableOn ℂ G U := by
    intro s hs
    have hsre : 1 / 2 < s.re := hs.2
    have hid := differentiableOn_invZeta.differentiableAt (isOpen_zetaDomain.mem_nhds hs.1)
    exact (((hP s (hnehalf s hs.2)).add
      (((gamma_diff_of_pos (by linarith only [hsre])).mul hid).const_mul (e : ℂ))).add
      (hR s)).differentiableWithinAt
  have hGrel (s : ℂ) (hs : 1 < s.re) : G s = M s :=
    (tail_numerical_identity hc.le he hpos hs).2.symm
  have hb : IntegrableOn (fun t : ℝ => positiveTail c e t * t ^ (-(2 : ℝ) - 1)) (Set.Ioi 1) :=
    tail_real_integrable (tail_numerical_identity hc.le he hpos (s := (2 : ℂ)) (by norm_num)).1
  have hI (a : ℝ) (ha : 1 / 2 < a) :
      IntegrableOn (fun t : ℝ => positiveTail c e t * t ^ (-a - 1)) (Set.Ioi 1) := by
    by_cases ha2 : a ≤ 2
    · exact landau_theorem (positiveTail_meas c e) (fun t _ => positiveTail_nonneg c e t) ha2 hU
        (fun σ hσ => ⟨real_Icc_subset_zetaDomain (by linarith [hσ.1]),
          by simpa using ha.trans_le hσ.1⟩) hG hb
        (fun s hs => hGrel s (by linarith))
    · exact tail_real_integrable
        (tail_numerical_identity hc.le he hpos (s := (a : ℂ)) (by simp; linarith)).1
  have hMdiff : DifferentiableOn ℂ M {s | 1 / 2 < s.re} := by
    intro s hs
    change 1 / 2 < s.re at hs
    obtain ⟨a, ha, has⟩ := exists_between hs
    exact (hasDerivAt_mellinDeriv (positiveTail_meas c e)
      (fun t _ => positiveTail_nonneg c e t) (hI a ha) 0 has).differentiableAt.differentiableWithinAt
  have hMan (s : ℂ) (hs : 1 / 2 < s.re) : AnalyticAt ℂ M s :=
    hMdiff.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
  let q (u : ℝ) : ℂ := 1 / 2 + (u : ℂ)
  let p (u : ℝ) : ℂ := ρ + (u : ℂ)
  have hqre (u : ℝ) : (q u).re = 1 / 2 + u := by simp [q, add_re]
  have hpre (u : ℝ) : (p u).re = 1 / 2 + u := by simp [p, add_re, hρr]
  have hpi (u : ℝ) : (p u).im = ρ.im := by simp [p]
  have hpne (u : ℝ) : p u ≠ 1 := by
    intro h
    exact hρi (by rw [← hpi u, h, one_im])
  have hqU (u : ℝ) (hu : 0 < u) : q u ∈ U := by
    have hqu : q u = ((1 / 2 + u : ℝ) : ℂ) := by push_cast; rfl
    exact ⟨hqu ▸ real_Icc_subset_zetaDomain (by linarith), by change 1 / 2 < (q u).re; rw [hqre]; linarith⟩
  have hqa (u : ℝ) : AnalyticAt ℝ q u := analyticAt_const.add (ofRealCLM.analyticAt u)
  have hpa (u : ℝ) : AnalyticAt ℝ p u := analyticAt_const.add (ofRealCLM.analyticAt u)
  have hMq : EqOn (M ∘ q) (G ∘ q) (Set.Ioi (0 : ℝ)) := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℝ) (z₀ := (2 : ℝ))
      (fun u hu => (hMan _ (hqU u hu).2).restrictScalars.comp (hqa u))
      (fun u hu => (hG.analyticAt (hU.mem_nhds (hqU u hu))).restrictScalars.comp (hqa u))
      isPreconnected_Ioi (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
    filter_upwards [lt_mem_nhds (by norm_num : (1 : ℝ) < 2)] with u hu
    exact (hGrel (q u) (by rw [hqre]; linarith)).symm
  let E (s : ℂ) := P s + R s
  let J (s : ℂ) := riemannZeta s * (M s - E s)
  have hJp : EqOn (J ∘ p) ((fun s => (e : ℂ) * Complex.Gamma s) ∘ p) (Set.Ioi (0 : ℝ)) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℝ) (z₀ := (2 : ℝ))
      ?_ ?_ isPreconnected_Ioi (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) ?_
    · intro u hu
      have hs : 1 / 2 < (p u).re := by rw [hpre]; exact lt_add_of_pos_right _ hu
      have hZA : AnalyticAt ℂ riemannZeta (p u) :=
        analyticAt_iff_eventually_differentiableAt.mpr
          ((eventually_ne_nhds (hpne u)).mono fun _ => differentiableAt_riemannZeta)
      have hEA : AnalyticAt ℂ E (p u) :=
        analyticAt_iff_eventually_differentiableAt.mpr
          ((eventually_ne_nhds (hnehalf _ hs)).mono fun z hz => (hP z hz).add (hR z))
      exact (hZA.mul ((hMan _ hs).sub hEA)).restrictScalars.comp (hpa u)
    · intro u hu
      have hpu : 0 < (p u).re := by rw [hpre]; linarith only [show 0 < u from hu]
      have hn : ∀ᶠ z in 𝓝 (p u), 0 < z.re :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpu
      have hA : AnalyticAt ℂ (fun s => (e : ℂ) * Complex.Gamma s) (p u) :=
        analyticAt_iff_eventually_differentiableAt.mpr
          (hn.mono fun z hz => (gamma_diff_of_pos hz).const_mul (e : ℂ))
      exact hA.restrictScalars.comp (hpa u)
    · filter_upwards [lt_mem_nhds (by norm_num : (1 : ℝ) < 2)] with u hu
      have hsu : 1 < (p u).re := by rw [hpre]; linarith
      have hz : riemannZeta (p u) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hsu
      change riemannZeta (p u) * (M (p u) - (P (p u) + R (p u))) = _
      rw [← hGrel _ hsu]
      have hx : G (p u) - (P (p u) + R (p u)) =
          (e : ℂ) * (Complex.Gamma (p u) * (riemannZeta (p u))⁻¹) := by
        unfold G invZeta
        rw [Function.update_of_ne (hpne u)]
        ring
      rw [hx]
      field_simp
      rfl
  let Y (u : ℝ) := (e : ℂ) * (Complex.Gamma (q u) * invZeta (q u)) + R (q u)
  let N (u : ℝ) := E (p u)
  have hY : ContinuousAt Y 0 := by
    have hq0 : q 0 = 1 / 2 := by simp [q]
    have hi : DifferentiableAt ℂ invZeta (q 0) := by
      apply differentiableOn_invZeta.differentiableAt (isOpen_zetaDomain.mem_nhds ?_)
      rw [hq0]
      have heq : (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by norm_num
      exact heq ▸ real_Icc_subset_zetaDomain (x := 1 / 2) (by norm_num)
    have hg := gamma_diff_of_pos (s := q 0) (by rw [hqre]; norm_num)
    exact ((((hg.mul hi).const_mul (e : ℂ)).add (hR (q 0))).continuousAt.comp (hqa 0).continuousAt)
  have hN : ContinuousAt N 0 := by
    have hp0 : p 0 = ρ := by simp [p]
    have hn : p 0 ≠ 1 / 2 := by
      intro h
      have := congrArg Complex.im h
      rw [hpi] at this
      norm_num at this
      exact hρi this
    exact (((hP _ hn).add (hR _)).continuousAt.comp (hpa 0).continuousAt)
  let A := ‖Y 0‖ + 1
  let B := ‖N 0‖ + 1
  have hA : ∀ᶠ u in 𝓝[>] 0, ‖Y u‖ < A :=
    hY.norm.eventually_lt continuousAt_const (by dsimp [A]; linarith) |>.filter_mono nhdsWithin_le_nhds
  have hB : ∀ᶠ u in 𝓝[>] 0, ‖N u‖ < B :=
    hN.norm.eventually_lt continuousAt_const (by dsimp [B]; linarith) |>.filter_mono nhdsWithin_le_nhds
  have hLim : Tendsto (fun u => ‖Complex.Gamma (p u)‖) (𝓝[>] 0) (𝓝 ‖Complex.Gamma ρ‖) := by
    have hg := gamma_diff_of_pos (s := p 0) (by rw [hpre]; norm_num)
    simpa [p] using (hg.continuousAt.comp (hpa 0).continuousAt).norm.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hrLim : Tendsto (fun u : ℝ => L * (c + u * (A + B))) (𝓝[>] 0) (𝓝 (L * c)) := by
    have hC : Continuous (fun u : ℝ => L * (c + u * (A + B))) := by fun_prop
    simpa using hC.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  apply le_of_tendsto_of_tendsto hLim hrLim
  filter_upwards [hζ, hA, hB, self_mem_nhdsWithin] with u hzu hau hbu hu
  have hupos : 0 < u := hu
  have hMq' : M (q u) = (c / u : ℝ) + Y u := by
    have hpole : P (q u) = ((c / u : ℝ) : ℂ) := by
      unfold P q
      rw [show (1 / 2 : ℂ) + (u : ℂ) - 1 / 2 = (u : ℂ) by ring, ofReal_div]
    have hh := hMq hu
    change M (q u) = G (q u) at hh
    rw [hh]
    dsimp [G, Y]
    rw [hpole]
    ring
  have hnorm : ‖M (p u)‖ ≤ c / u + A := by
    have hm := tail_norm_le_real (c := c) (e := e) (p u)
    have hh : ((p u).re : ℂ) = q u := by rw [hpre]; unfold q; push_cast; rfl
    change ‖M (p u)‖ ≤ (M ↑(p u).re).re at hm
    rw [hh, hMq', add_re, ofReal_re] at hm
    exact hm.trans (by linarith [Complex.re_le_norm (Y u)])
  have hEq := congrArg norm (hJp hu)
  change ‖riemannZeta (p u) * (M (p u) - E (p u))‖ =
    ‖(e : ℂ) * Complex.Gamma (p u)‖ at hEq
  rw [norm_mul, norm_mul, Complex.norm_real, he, one_mul] at hEq
  rw [← hEq]
  have hsum : ‖M (p u) - E (p u)‖ ≤ c / u + A + B :=
    (norm_sub_le _ _).trans (add_le_add hnorm hbu.le)
  calc
    ‖riemannZeta (p u)‖ * ‖M (p u) - E (p u)‖ ≤
        (L * u) * (c / u + A + B) :=
      mul_le_mul hzu hsum (norm_nonneg _) (mul_nonneg hL.le hupos.le)
    _ = L * (c + u * (A + B)) := by field_simp; ring

private theorem both_signs (e : ℝ) (he : ‖e‖ = 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ x in atTop, c * Real.sqrt x + e * OMA.S_mo_347741.F x < 0 := by
  obtain ⟨t, ht, hz⟩ := HardyFirstZero.first_zero_on_line
  let ρ : ℂ := 1 / 2 + (t : ℂ) * I
  change riemannZeta ρ = 0 at hz
  have hr : ρ.re = 1 / 2 := by simp [ρ, add_re]
  have hi : ρ.im ≠ 0 := by
    have ht' : 0 < t := (by norm_num : (0 : ℝ) < 1413 / 100).trans ht.1
    simpa [ρ, add_im] using ht'.ne'
  have h1 : ρ ≠ 1 := fun h => hi (by rw [h, one_im])
  have hg : 0 < ‖Complex.Gamma ρ‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by rw [hr]; norm_num))
  have htend : Tendsto (fun u : ℝ => ρ + (u : ℂ)) (𝓝[>] 0) (𝓝 ρ) := by
    have hc : Continuous (fun u : ℝ => ρ + (u : ℂ)) := by fun_prop
    simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨L₀, hb⟩ := isBigO_iff.mp ((differentiableAt_riemannZeta h1).isBigO_sub.comp_tendsto htend)
  let L := max 1 L₀
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hζ : ∀ᶠ u : ℝ in 𝓝[>] 0, ‖riemannZeta (ρ + u)‖ ≤ L * u := by
    filter_upwards [hb, self_mem_nhdsWithin] with u hu hpos
    have hp : 0 < u := hpos
    have hu' : ‖riemannZeta (ρ + u)‖ ≤ L₀ * u := by
      simpa [Function.comp_apply, hz, add_sub_cancel_left, Real.norm_of_nonneg hp.le] using hu
    exact hu'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)
  let c := ‖Complex.Gamma ρ‖ / (2 * L)
  have hc : 0 < c := div_pos hg (by positivity)
  refine ⟨c, hc, ?_⟩
  by_contra hn
  have hpos : ∀ᶠ x : ℝ in atTop, 0 ≤ c * Real.sqrt x + e * OMA.S_mo_347741.F x := by
    simpa only [not_lt] using not_frequently.mp hn
  have h := gamma_lower_bound_for_tail ρ hr hi L hL hζ hc he hpos
  have hc' : L * c = ‖Complex.Gamma ρ‖ / 2 := by dsimp [c]; field_simp
  linarith

end OMA.S_mo_347741_Oscillation

open OMA.S_mo_347741 OMA.S_mo_347741_Oscillation

theorem OMA.solution : type_of% @OMA.S_mo_347741.main := by
  constructor
  · obtain ⟨c, hc, h⟩ := both_signs (-1) (by norm_num)
    refine ⟨c, hc, h.mono fun x hx => ?_⟩
    linarith
  · obtain ⟨c, hc, h⟩ := both_signs 1 (by norm_num)
    refine ⟨c, hc, h.mono fun x hx => ?_⟩
    linarith
