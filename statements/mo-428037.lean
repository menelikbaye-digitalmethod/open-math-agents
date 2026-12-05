import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Set.Card

/-!
# Entropy of a sequence

Source: https://mathoverflow.net/questions/428037
Credit: @yhay81

The question asks what "the entropy of the sequence of signs of `λ_f(n)`" means. A comment
(Mathworker21) proposes: for a sequence `(σ_n)` of signs `±1`, let `f(k)` be the number of
words `(ε₁, ..., ε_k) ∈ {±1}^k` with `ε_i = σ_{n+i}` for all `1 ≤ i ≤ k`, for some `n`; "then
maybe they mean `lim_{k→∞} (1/k) log₂ f(k)`". A second comment agrees that this is probably the
intended definition.

Stated here: this definition makes sense for every sign sequence, that is, the limit of
`(1/k) log₂ f(k)` exists. Signs are coded by `Bool`, the sequence is indexed by `ℕ` from `0`,
and the words of length `k` occurring in it are the `w : Fin k → Bool` with `w i = σ (n + i)`
for all `i`, for some `n` (`Set.ncard` counts them).

Not stated here: anything about Hecke eigenvalues `λ_f(n)` or their entropy, and the remarks on
nilsystems.
-/

namespace OMA.S_mo_428037

open Filter Topology

/-- The number of words of length `k` occurring in `σ`. -/
noncomputable def f (σ : ℕ → Bool) (k : ℕ) : ℕ :=
  {w : Fin k → Bool | ∃ n : ℕ, ∀ i : Fin k, w i = σ (n + i)}.ncard

/-- The limit `lim_{k→∞} (1/k) log₂ f(k)` exists for every sign sequence. -/
theorem main :
    ∀ σ : ℕ → Bool, ∃ L : ℝ,
      Tendsto (fun k : ℕ => Real.logb 2 (f σ k) / k) atTop (𝓝 L) := by
  sorry

end OMA.S_mo_428037
