import Mathlib

/-!
# Negativity of the real part of f'' in the saddle-point strips

Source: https://arxiv.org/abs/2407.03464 (Jonatan Lenells, Julien Roussillon, Semiclassical limit
of a non-polynomial q-Askey scheme; Lemma 4.4 and Lemma 5.3)

> The first and second derivatives of $f$ are given by [...]
> $f''(t) = \frac{\pi i \cosh (\pi \zeta ) }{\sinh(\pi t) \cosh(\pi (t-\zeta ))}$.
>
> Lemma 4.4. We have $\re f''(t) < 0$ for all $t$ in the strip $-1/2 < \im t < 0$.
> In particular, $\arg\big(-f''(t_0)\big) \in (-\pi/2, \pi/2)$.
>
> The first and second derivatives of $f$ are given by [...]
> $f''(t) = -2 i \pi \left(\frac{\sinh (2 \pi t)}{\cosh (2 \pi \sigma_s)+\cosh (2 \pi t)}+1\right)$.
>
> Lemma 5.3. We have $\re f''(t) < 0$ for all $t$ in the strip $-\frac{1}{2} < \im t < -\frac{1}{4}$.
> In particular, $\arg\big(-f''(t_0)\big) \in (-\pi/2, \pi/2)$.

What is stated: both lemmas, for the paper's closed forms of the second derivative f'' (Section 4,
parameter ζ ∈ ℝ; Section 5, parameter σ_s ∈ ℝ; neither closed form depends on ω or μ). For every
t in the respective strip, Re f''(t) < 0 and arg(−f''(t)) ∈ (−π/2, π/2). The paper's t_0 lies in
the strip (Lemmas 4.3 and 5.2), so the arg statement for every t in the strip contains the
in-particular clause at t_0. The derivation of these closed forms from the dilogarithm
expressions for f is not restated here.

Conventions: `Complex.sinh`, `Complex.cosh`, `Complex.arg` (values in (−π, π]), `Real.pi`;
`t.im` is Im t; ζ and σ_s are real numbers cast to ℂ.
-/

namespace OMA.S_arxiv_2407_03464

/-- The closed form of `f''(t)` in Section 4 (the case of `M`), with `ζ` real. -/
noncomputable def fppM (ζ : ℝ) (t : ℂ) : ℂ :=
  (Real.pi : ℂ) * Complex.I * Complex.cosh ((Real.pi : ℂ) * ζ) /
    (Complex.sinh ((Real.pi : ℂ) * t) * Complex.cosh ((Real.pi : ℂ) * (t - ζ)))

/-- The closed form of `f''(t)` in Section 5 (the case of `Q`), with `σ_s` real. -/
noncomputable def fppQ (σ : ℝ) (t : ℂ) : ℂ :=
  -2 * Complex.I * (Real.pi : ℂ) *
    (Complex.sinh (2 * (Real.pi : ℂ) * t) /
      (Complex.cosh (2 * (Real.pi : ℂ) * σ) + Complex.cosh (2 * (Real.pi : ℂ) * t)) + 1)

theorem main :
    (∀ (ζ : ℝ) (t : ℂ), -1 / 2 < t.im → t.im < 0 →
      (fppM ζ t).re < 0 ∧ Complex.arg (-fppM ζ t) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
    (∀ (σ : ℝ) (t : ℂ), -1 / 2 < t.im → t.im < -1 / 4 →
      (fppQ σ t).re < 0 ∧ Complex.arg (-fppQ σ t) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  sorry

end OMA.S_arxiv_2407_03464
