import Mathlib

/-!
# Complete monotonicity after a periodic shift

Source: https://mathoverflow.net/questions/262444
Credit: @Aryan-Poonacha

‘Let $\theta$ be $1$ periodic, if $f(x+\theta(x))$ is completely monotone must
$\theta$ be constant?’ No asks are omitted. As in the question, complete
monotonicity requires strict signs at every order on the positive half-line.
Only positive inputs of $f$ are used, so the shift must preserve its domain.
Coefficient $a_k$ multiplies $(q^x)^{k+1}$. At any $x>0$ the series converges
absolutely even if interpreted initially as an ordinary ordered series: its
terms at $x/2$ are bounded, and the remaining factor is geometric.
The question had no accepted answer on 2026-11-29. The answer and proof here
are this submission's own and were not taken from the source.
-/

namespace OMA.S_mo_262444

def StrictCM (f : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ x : ℝ, 0 < x → 0 < (-1 : ℝ)^n * iteratedDeriv n f x

theorem main : ∀ q : ℝ, 0 < q → q < 1 → ∀ (a : ℕ → ℝ) (f θ : ℝ → ℝ),
    (∀ x : ℝ, 0 < x → HasSum (fun n : ℕ => a n * (q ^ x) ^ (n+1)) (f x)) →
    StrictCM f → Function.Periodic θ 1 → (∀ x : ℝ, 0 < x → 0 < x + θ x) →
    StrictCM (fun x => f (x + θ x)) → ∃ c : ℝ, ∀ x : ℝ, θ x = c := by
  sorry

end OMA.S_mo_262444
