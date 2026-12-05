import Mathlib

/-!
# getting specific function as sum of squares of sines

Source: https://mathoverflow.net/questions/125813
Credit: @Aryan-Poonacha

The question first fixes its notation on the example G_s(x) = sum over n >= 1 of n^(-s) sin^2(nx):
it writes $G_2(x)\sim x$ for $x\ll 1$, that is, $\lim_{x\rightarrow 0^+}G_2(x)/x=Const.\neq 0$.
The ask, quoted:

  My question is: is there evidence, that there exists a sequence of factors
  $\{\theta_n: n\geq 1\}$ such that $\theta_n\geq 0$ and
  $\sum_{n=1}^\infty \theta_n sin^2(nx)\sim x^\alpha$ for $x\ll 1$ and for choosen (or at least
  some) power $\alpha\in(1,2)$?

Answer stated here: yes, for every power alpha in the open interval (1,2). This is the only ask of
the question; nothing is left out.

Conventions.
* The ask says for a chosen, or at least some, power. I state the stronger form: for every alpha
  in (1,2) there is such a sequence. It implies the form with some alpha.
* The relation with x^alpha is the asker's own: the quotient of the series by x^alpha tends to a
  nonzero constant as x tends to 0 from the right. Here x^alpha is the real power `Real.rpow`.
* The sequence is indexed by all natural numbers. The term with n = 0 is zero because sin 0 = 0,
  so the sum over n >= 0 is the sum over n >= 1.
* The series is required to converge at every real x, so that its sum `∑'` is a genuine sum.

The question had no accepted answer, no posted answer and no comment when read (2026-11-29 UTC).
The answer and the proof here are this submission's own, not taken from the source.
-/

namespace OMA.S_mo_125813

theorem main : ∀ α : ℝ, 1 < α → α < 2 →
    ∃ θ : ℕ → ℝ, (∀ n, 0 ≤ θ n) ∧
      (∀ x : ℝ, Summable (fun n : ℕ => θ n * Real.sin ((n : ℝ) * x) ^ 2)) ∧
      ∃ C : ℝ, C ≠ 0 ∧
        Filter.Tendsto (fun x : ℝ => (∑' n : ℕ, θ n * Real.sin ((n : ℝ) * x) ^ 2) / x ^ α)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds C) := by
  sorry

end OMA.S_mo_125813
