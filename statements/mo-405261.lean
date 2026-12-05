import Mathlib

/-!
# MathOverflow 405261: averages of f(k/n) over k coprime to n (case f(x) = x)

Source: https://mathoverflow.net/questions/405261
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question conjectures that for every Riemann integrable f on [0,1],
lim_{n -> infinity} (1/phi(n)) sum_{1 <= k <= n, gcd(k,n) = 1} f(k/n) = int_0^1 f(x) dx.
This file formalizes the special case f(x) = x (a Riemann integrable function): the averages
(1/phi(n)) sum_{1 <= k <= n, gcd(k,n) = 1} k/n converge to the integral of x over [0,1], which is 1/2.
-/

namespace OMA.S_mo_405261

theorem main : Filter.Tendsto
    (fun n : ℕ => (1 / (Nat.totient n : ℝ)) *
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n), (fun x : ℝ => x) ((k : ℝ) / n))
    Filter.atTop (nhds (∫ x in (0 : ℝ)..1, (fun x : ℝ => x) x)) := by sorry

end OMA.S_mo_405261
