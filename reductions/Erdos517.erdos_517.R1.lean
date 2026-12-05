import FormalConjectures.ErdosProblems.«517»

-- Reduction Erdos517.erdos_517.R1 of Erdős Problem 517
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős Problem 517: Fejér gaps are known, the rest of the Fabry range is open

Let `f(z) = ∑ aₖ z ^ nₖ` be entire with every `aₖ ≠ 0`.

* `H1` is the theorem for Fejér gaps (`∑ 1 / nₖ < ∞`, Biernacki 1928): `f` takes every value
  infinitely often. It is the sibling row `Erdos517.erdos_517.variants.fejer` word for word and
  has a merged proof (`proofs/Erdos517.erdos_517.variants.fejer.lean`, PR 8342 by
  @connoranderson).
* `H2` is the conjecture for Fabry gaps (`nₖ / k → ∞`) with `∑ 1 / nₖ = ∞`, for example
  `nₖ` about `k log k`. This is the open part of the problem.
-/

namespace OMA.R_Erdos517_erdos_517_R1

open Filter

/-- Biernacki: the conclusion for Fejér gaps. -/
def H1 : Prop :=
  ∀ {f : ℂ → ℂ} {n : ℕ → ℕ} (_ : HasFejerGaps n) {a : ℕ → ℂ} (_ : ∀ k, a k ≠ 0)
    (_ : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (z : ℂ),
    {x : ℂ | f x = z}.Infinite

/-- The open part: Fabry gaps with a divergent sum of reciprocals. -/
def H2 : Prop :=
  ∀ {f : ℂ → ℂ} {n : ℕ → ℕ} (_ : HasFabryGaps n) (_ : ¬ Summable (fun k => (n k : ℝ)⁻¹))
    {a : ℕ → ℂ} (_ : ∀ k, a k ≠ 0) (_ : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (z : ℂ),
    {x : ℂ | f x = z}.Infinite

theorem main : H1 → H2 → type_of% @Erdos517.erdos_517 := by
  intro h1 h2 f n hn a ha hf z
  by_cases hs : Summable (fun k => (n k : ℝ)⁻¹)
  · exact h1 ⟨hn.1, hs⟩ ha hf z
  · exact h2 hn hs ha hf z

end OMA.R_Erdos517_erdos_517_R1
