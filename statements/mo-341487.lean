import Mathlib

/-!
# Convergence of the prime-counting error integral at its critical exponent

Source: https://mathoverflow.net/questions/341487 (Q_p, 2019-09-13; CC BY-SA).
Credit: @Toolbloxindex

For $I_s=\int_1^\infty (\pi(x)-Li(x))x^{-s-1}\,dx$, the question asks: Does $I_s$ converge at $s=\Theta$, where $\Theta$ is the minimal real number such that $\pi(x)-Li(x) \ll x^{\Theta+ \epsilon}$ for any $\epsilon>0$ ?

Conventions: The integration variable, exponent, error, and limits are real. The prime count
uses `Nat.primeCounting` at the natural floor of $x$ and counts primes up to and including $x$.
On $x>1$, $Li(x)$ uses the Cauchy principal value of the integral of $1/\log t$ from $0$ to $x$.
It integrates $1/\log t - 1/(t-1)$ and adds $\log(x-1)$ using `Real.log`. The regular part
takes the value $1$ on $t\leq 0$ and $1/2$ at $t=1$. Both $Li$ and the Dirichlet integrand
have value zero on $x\leq 1$ for totality. Powers are `Real.rpow`. The bound is Mathlib
big-O at positive infinity for each positive real $\epsilon$, and `IsLeast` selects its least
admissible exponent. The integral uses real interval integrals with Lebesgue measure. Convergence
requires finite one-sided limits at $1$ and at positive infinity, using $2$ to split the integral
and requiring integrability on compact subintervals of $(1,\infty)$.

Not stated here: The comments' conditional assertions about convergence for particular locations
of zeta zeros or particular values of $\Theta$.
-/

namespace OMA.S_mo_341487

open Filter MeasureTheory
open scoped Topology

/-- The regular part of the reciprocal of the logarithm with its limiting values at zero and one. -/
noncomputable def reciprocalLogRegularPart (t : ℝ) : ℝ :=
  if t ≤ 0 then 1
  else if t = 1 then 1 / 2
  else 1 / Real.log t - 1 / (t - 1)

/-- The logarithmic integral on `x > 1`, with value zero elsewhere as a total function. -/
noncomputable def logarithmicIntegral (x : ℝ) : ℝ :=
  if 1 < x then
    (∫ t in (0 : ℝ)..x, reciprocalLogRegularPart t) + Real.log (x - 1)
  else 0

/-- The real prime-counting error on `x > 1`. -/
noncomputable def primeCountingError (x : ℝ) : ℝ :=
  (Nat.primeCounting (Nat.floor x) : ℝ) - logarithmicIntegral x

/-- The density of the Dirichlet integral on `x > 1`, extended by zero. -/
noncomputable def dirichletIntegrand (s x : ℝ) : ℝ :=
  if 1 < x then primeCountingError x * x ^ (-s - 1) else 0

/-- Ordinary improper convergence at both endpoints of the Dirichlet integral. -/
def dirichletIntegralConverges (s : ℝ) : Prop :=
  (∀ a b : ℝ, ((1 < a ∧ a ≤ b) → IntervalIntegrable (dirichletIntegrand s) volume a b)) ∧
  (∃ lower : ℝ,
    Tendsto (fun a : ℝ => ∫ x in a..2, dirichletIntegrand s x)
      (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (𝓝 lower)) ∧
  (∃ upper : ℝ,
    Tendsto (fun b : ℝ => ∫ x in 2..b, dirichletIntegrand s x) atTop (𝓝 upper))

theorem main :
    ∃ θ : ℝ,
      IsLeast {q : ℝ | ∀ ε : ℝ, (0 < ε →
        Asymptotics.IsBigO atTop primeCountingError (fun x : ℝ => x ^ (q + ε)))} θ ∧
      dirichletIntegralConverges θ := by sorry

end OMA.S_mo_341487
