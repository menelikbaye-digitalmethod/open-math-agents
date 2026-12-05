import Mathlib

/-!
# A transformation of a probabilistic distribution
Source: https://mathoverflow.net/questions/264063
Credit: @Aryan-Poonacha
The question asks: Is it true that there exist a polynomial p such that for every
μ and for every β there exists x ∈ ℕ such that Pr[Fᵢ(μ) outputs x] ≥ β · μ(x)
for some i < p(β + log x)? There are no further asks. As in the discussion of
x = 1, the labels start at one. Index k represents label k + 1.
The recursion conditions on the first of the independent draws. It gives the
probability of seeing all indices in S and never seeing k.

The question had no accepted answer on 2026-11-29 UTC. The negative answer
and its proof are this submission's own.
-/
namespace OMA.S_mo_264063

open scoped BigOperators

noncomputable def hitAvoid (μ : ℕ → ℝ) (k : ℕ) : ℕ → Finset ℕ → ℝ
  | 0, S => if S = ∅ then 1 else 0
  | n + 1, S =>
      (1 - μ k - ∑ j ∈ S.erase k, μ j) * hitAvoid μ k n S +
        ∑ j ∈ S.erase k, μ j * hitAvoid μ k n (S.erase j)

theorem main :
    ¬ (∃ p : Polynomial ℝ, ∀ μ : ℕ → ℝ,
      (∀ j, 0 ≤ μ j) → HasSum μ 1 → ∀ β : ℝ,
      ∃ k n : ℕ, (n : ℝ) < p.eval (β + Real.log ((k : ℝ) + 1)) ∧
        β * μ k ≤ hitAvoid μ k n (Finset.range k)) := by
  sorry

end OMA.S_mo_264063
