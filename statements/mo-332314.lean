import Mathlib

/-!
# Upper bound for number of primes close to the next prime

Source: https://mathoverflow.net/questions/332314

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The question observes that an upper bound for the sum of reciprocal prime
gaps gives a bound for the number of gaps at most y after multiplication
by y. This is that finite-sum deduction for arbitrary positive gaps.
The cited analytic estimate itself is not formalized.
-/
namespace OMA.S_mo_332314

theorem main : ∀ (ι : Type*) [DecidableEq ι] (s : Finset ι)
    (g : ι → ℝ) (y : ℝ), 0 ≤ y → (∀ i ∈ s, 0 < g i) →
    ((s.filter fun i => g i ≤ y).card : ℝ) ≤ y * ∑ i ∈ s, (g i)⁻¹ := by
  sorry
end OMA.S_mo_332314