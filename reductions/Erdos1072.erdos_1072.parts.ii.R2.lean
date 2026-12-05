import FormalConjectures.ErdosProblems.«1072»

/-!
# Erdős Problem 1072 (ii): an integer core for `f(p)/p → 0` on a density-one set of primes

`f(p)` is the least `n` with `p ∣ n! + 1`. The target asks for a set `P` of primes of relative
density one along which `f(p)/p → 0`. `H2` is the integer core: such a `P` on which, for every
natural `M`, eventually `M · f(p) ≤ p`. `H1` is the bridge: the real ratio is nonnegative and at
most `1/(M+1)` eventually, with `M` chosen so that `1/(M+1) < ε`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1072_erdos_1072_parts_ii_R2

open Nat Filter Finset Set
open scoped Topology

/-- Bridge: `M f(p) ≤ p` eventually on `P` for every `M` gives `f(p)/p → 0` along `P`. -/
def H1 : Prop :=
  (∃ (P : Set ℕ), P ⊆ {p | p.Prime} ∧ P.HasDensity 1 {p | p.Prime} ∧
      ∀ M : ℕ, ∀ᶠ p in atTop ⊓ principal P, M * Erdos1072.f p ≤ p) →
    ∃ (P : Set ℕ), P ⊆ {p | p.Prime} ∧ P.HasDensity 1 {p | p.Prime} ∧
      Tendsto (fun p => (Erdos1072.f p / p : ℝ)) (atTop ⊓ principal P) (𝓝 0)

/-- Integer core: a density-one set of primes on which `M f(p) ≤ p` eventually, for every `M`. -/
def H2 : Prop :=
  ∃ (P : Set ℕ), P ⊆ {p | p.Prime} ∧ P.HasDensity 1 {p | p.Prime} ∧
    ∀ M : ℕ, ∀ᶠ p in atTop ⊓ principal P, M * Erdos1072.f p ≤ p

theorem main : H1 → H2 → type_of% @Erdos1072.erdos_1072.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1072_erdos_1072_parts_ii_R2
