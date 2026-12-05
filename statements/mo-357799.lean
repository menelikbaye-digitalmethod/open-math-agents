import Mathlib

/-!
# Inequality about exponential integrals

Source: https://mathoverflow.net/questions/357799
Credit: @xor2k

The question (MathOverflow 357799) reads:
  I am reading about Dirichlet polynomials in the book Analytic Number Theory by
  Iwaniec-Kowalski. During the proof of Theorem 9.1 for any positive real numbers T, N they
  define a piecewise linear and continuous function f(t) which is an upper bound for the
  indicator function of [0,T] and vanishes whenever t>T+N or t<-N. Then they use the following
  bound without comment,
    x > 1 implies | integral over t in R of f(t) x^{it} dt | = O( 1 / (N (log x)^2) ).
  Can anyone justify this inequality?

The page had no answers in the data dump of April 2024 (later answers and edits were not seen).

Reading choices:
* f is the function of the book: the trapezoid that is 0 for t <= -N, rises linearly from 0 to
  1 on [-N, 0], equals 1 on [0, T], falls linearly from 1 to 0 on [T, T + N] and is 0 for
  t >= T + N. It is written as max 0 (min 1 (min ((t + N)/N) ((T + N - t)/N))). (For an arbitrary
  piecewise linear continuous majorant with that support the bound is false, since steep kinks
  inside the support are allowed; the bound is about this specific f.)
* x^{it} is the complex power (x : C) ^ (I * t).
* The O is read with an absolute constant: there is C such that the bound holds for all
  positive reals T, N and all real x > 1.
-/

namespace OMA.S_mo_357799

/-- The trapezoid majorant of the indicator function of `[0, T]`, supported on `[-N, T + N]`. -/
noncomputable def f (T N : ℝ) (t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t + N) / N) ((T + N - t) / N)))

/-- There is an absolute constant `C` with
`|∫ f(t) x^{it} dt| ≤ C / (N (log x)^2)` for all `T, N > 0` and `x > 1`. -/
theorem main :
    ∃ C : ℝ, ∀ T N x : ℝ, 0 < T → 0 < N → 1 < x →
      ‖∫ t : ℝ, (f T N t : ℂ) * (x : ℂ) ^ (Complex.I * t)‖ ≤ C / (N * Real.log x ^ 2) := by
  sorry

end OMA.S_mo_357799
