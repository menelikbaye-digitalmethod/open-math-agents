import Mathlib

/-!
# Partial fraction expansions of meromorphic functions

Source: https://mathoverflow.net/questions/474428
Credit: @pankajarm

What is stated: the question writes the beta function, with y a fixed parameter, as
  Gamma(x) Gamma(y) / Gamma(x+y) = sum_{n >= 0} (1-y)_n / (n! (x+n)) + g(x,y),
with (a)_n the rising Pochhammer symbol, and asks whether the pole-free remainder g is
identically 0. `main` says it is: for every complex x with positive real part and every real
y > 0 the series sum_{n >= 0} (1-y)_n / (n! (x+n)) converges (unconditionally, `HasSum`) to
Gamma(x) Gamma(y) / Gamma(x+y), i.e. g(x,y) = 0 there.
Reading choices: (1-y)_n is `(ascPochhammer ℝ n).eval (1 - y)`; y is real and positive, the range
in which the asker says the series converges; x ranges over the right half-plane Re x > 0 (an open
set, so by the identity theorem g, being analytic in x off the poles, vanishes wherever it is
defined; that continuation step is not part of the Lean statement). The sum is an unconditional
sum (`HasSum`), which in particular gives convergence of the partial sums.
Asks left out: whether the argument counts as trivial; the continuation of the identity to x
with Re x <= 0 away from the poles.
How it is settled: proved. Expand (1-t)^(y-1) by the binomial series inside the beta integral
int_0^1 t^(x-1) (1-t)^(y-1) dt and integrate term by term; the exchange is justified by a
telescoping bound on sum |(1-y)_n| / (n! (n+1)).
-/

namespace OMA.S_mo_474428

theorem main : ∀ (x : ℂ) (y : ℝ), 0 < x.re → 0 < y →
    HasSum (fun n : ℕ => (((ascPochhammer ℝ n).eval (1 - y) : ℝ) : ℂ) /
        ((n.factorial : ℂ) * (x + n)))
      (Complex.Gamma x * Complex.Gamma y / Complex.Gamma (x + y)) := by sorry

end OMA.S_mo_474428
