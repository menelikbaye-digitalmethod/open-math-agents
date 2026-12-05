import Mathlib

/-!
# Bromwich integral transformed to an integral on the real axis

Source: https://mathoverflow.net/questions/352769 (Stéphane Laurent, 15 February 2020).

For a real-valued causal function $f : \mathbb{R} \to \mathbb{R}$ ($f(t) = 0$ for $t < 0$) with
Laplace transform $\hat{f}(s) = \int_0^\infty f(\tau) e^{-s \tau}\, d\tau$, the textbook claims
that for any $b$ to the right of the abscissa of convergence and any $t > 0$,
$$f(t) = \frac{2 e^{b t}}{\pi} \int_0^\infty \operatorname{Re}\bigl(\hat{f}(b + i u)\bigr) \cos(u t)\, du.$$
The question checks this numerically on $f(t) = e^{-3 t}$ ($\hat{f}(s) = \frac{1}{s + 3}$,
$b > -3$) and asks whether the textbook formula is actually valid and independent of $b$.

We prove that the textbook formula is exact and independent of $b$:
1. **General Bromwich real-axis cosine & sine inversion:** For any real-valued causal function
   $f : \mathbb{R} \to \mathbb{R}$ and $b \in \mathbb{R}$ such that $e^{-b \cdot} f \in L^1(\mathbb{R})$
   and $u \mapsto \hat{f}(b + i u) \in L^1(\mathbb{R})$, at every $t > 0$ where $f$ is continuous,
   the complex Bromwich integral, the real-axis cosine inversion formula, and the companion
   real-axis sine inversion formula all recover $f(t)$ exactly.
2. **OP's exponential example $f(t) = e^{-a t} \mathbf{1}_{[0,\infty)}(t)$ (and $a = 3$):**
   Even though $\hat{f}(b + i u) = \frac{1}{(b + a) + i u} \notin L^1(\mathbb{R})$, its real part
   $\operatorname{Re}(\hat{f}(b + i u)) = \frac{b + a}{(b + a)^2 + u^2}$ is integrable on $\mathbb{R}$,
   and for every $b > -a$ and every $t > 0$ the textbook cosine integral evaluates to $e^{-a t}$
   independently of $b$ (in particular, for $a = 3$ and every $b > -3$, it equals $e^{-3 t}$).
-/

namespace OMA.S_mo_352769

/-- The Laplace transform $\hat{f}(s) = \int_0^\infty f(\tau) e^{-s \tau}\, d\tau$
of a real-valued function $f : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def laplace (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ τ in Set.Ioi (0 : ℝ), (f τ : ℂ) * Complex.exp (-s * (τ : ℂ))

/-- The causal exponential $f(t) = e^{-a t}$ for $t \ge 0$ and $0$ for $t < 0$. -/
noncomputable def causalExp (a t : ℝ) : ℝ :=
  if 0 ≤ t then Real.exp (-a * t) else 0

/-- Main theorem for MathOverflow 352769:
1. General Bromwich complex, real-axis cosine, and real-axis sine inversion formulas for any
   real-valued causal function $f$ with $e^{-b \cdot} f \in L^1(\mathbb{R})$ and
   $u \mapsto \hat{f}(b + i u) \in L^1(\mathbb{R})$ at every continuity point $t > 0$.
2. Exact $b$-independent evaluation for `causalExp a` (all $b > -a$, $t > 0$), including the
   Laplace transform formula and the OP's specific case $a = 3$, $b > -3$. -/
theorem main :
    (∀ (f : ℝ → ℝ) (b t : ℝ),
      (∀ x < 0, f x = 0) →
      0 < t →
      ContinuousAt f t →
      MeasureTheory.Integrable (fun τ : ℝ => Real.exp (-b * τ) * f τ) MeasureTheory.volume →
      MeasureTheory.Integrable
        (fun u : ℝ => laplace f ((b : ℂ) + (u : ℂ) * Complex.I)) MeasureTheory.volume →
      ((f t : ℂ) =
        ((Real.exp (b * t) : ℂ) / (2 * Real.pi)) *
          ∫ u : ℝ, Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) *
            laplace f ((b : ℂ) + (u : ℂ) * Complex.I)) ∧
      (f t =
        (2 * Real.exp (b * t) / Real.pi) *
          ∫ u in Set.Ioi (0 : ℝ),
            (laplace f ((b : ℂ) + (u : ℂ) * Complex.I)).re * Real.cos (u * t)) ∧
      (f t =
        -(2 * Real.exp (b * t) / Real.pi) *
          ∫ u in Set.Ioi (0 : ℝ),
            (laplace f ((b : ℂ) + (u : ℂ) * Complex.I)).im * Real.sin (u * t))) ∧
    (∀ (a b : ℝ), -a < b →
      (∀ u : ℝ,
        laplace (causalExp a) ((b : ℂ) + (u : ℂ) * Complex.I) =
          1 / (((b + a : ℝ) : ℂ) + (u : ℂ) * Complex.I) ∧
        (laplace (causalExp a) ((b : ℂ) + (u : ℂ) * Complex.I)).re =
          (b + a) / ((b + a) ^ 2 + u ^ 2)) ∧
      (∀ t : ℝ, 0 < t →
        (2 * Real.exp (b * t) / Real.pi) *
          ∫ u in Set.Ioi (0 : ℝ),
            (laplace (causalExp a) ((b : ℂ) + (u : ℂ) * Complex.I)).re * Real.cos (u * t) =
          Real.exp (-a * t))) ∧
    (∀ (b t : ℝ), -3 < b → 0 < t →
      (2 * Real.exp (b * t) / Real.pi) *
        ∫ u in Set.Ioi (0 : ℝ), ((b + 3) / ((b + 3) ^ 2 + u ^ 2)) * Real.cos (u * t) =
        Real.exp (-3 * t)) := by
  sorry

end OMA.S_mo_352769
