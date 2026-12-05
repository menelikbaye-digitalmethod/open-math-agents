import Mathlib
/-!
# Set of subsequences with the same ultrafilter limit of the original sequence
Source: https://mathoverflow.net/questions/297929
Is it possible that S:={ω∈(0,1]: (x↾ω) is 𝒰-convergent to 0} is not a meager set?
There are no further asks. Meagreness of a subset of (0,1] agrees with ambient meagreness, since (0,1) is open and the endpoint is nowhere dense.
No answer had been accepted on 2026-11-29 UTC. The answer and proof here are my own.
Credit: @Aryan-Poonacha
Positive integers are encoded by ℕ via m ↦ m - 1 (for positions, subsequence indices, 𝒰 and U); oneSet ω is the set of
positions of 1 in the non-terminating binary expansion of ω, x = indicator of Uᶜ, free means 𝒰 contains every cofinite
set, and is it possible is read as: for some such 𝒰 and U.
-/
namespace OMA.S_mo_297929

/-- Positions (shifted to start at 0) of the digit 1 in the non-terminating binary expansion of ω:
digit n + 1 equals ⌈2 ^ (n + 1) * ω⌉ - 2 * ⌈2 ^ n * ω⌉ + 1. -/
def oneSet (ω : ℝ) : Set ℕ :=
  {n | ⌈(2 : ℝ) ^ (n + 1) * ω⌉ = 2 * ⌈(2 : ℝ) ^ n * ω⌉}

theorem main :
    ∃ (𝒰 : Ultrafilter ℕ) (U : Set ℕ),
      (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧ U ∈ 𝒰 ∧ Uᶜ.Infinite ∧
      ¬ IsMeagre {ω : ℝ | ω ∈ Set.Ioc (0 : ℝ) 1 ∧
          Filter.Tendsto
            (fun k : ℕ => Set.indicator Uᶜ (fun _ => (1 : ℝ)) (Nat.nth (fun n => n ∈ oneSet ω) k))
            (𝒰 : Filter ℕ) (nhds 0)} := by
  sorry

end OMA.S_mo_297929

