import FormalConjectures.ErdosProblems.«359»

/-!
# Erdős 359 (ii) from the conjectured asymptotic

The target says `A(k) / k^(1+c) → 0` for every `c > 0`, for the sequence `A` that is good for `1`.
`H2` is the conjectured asymptotic `A(k) ~ k log k / log log k` (the problem's
`isGoodFor_1_asymptotic` variant). `H1` is the bridge: dividing by `k^(1+c)` gives
`A(k)/k^(1+c) ~ (log k / k^c) / log log k`, and once `log log k ≥ 1` this is between `0` and
`log k / k^c`, which tends to `0` because `log = o(x^c)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos359_erdos_359_parts_ii_R2

open Asymptotics

/-- Bridge: the asymptotic `A(k) ~ k log k / log log k` forces `A(k)/k^(1+c) → 0`. -/
def H1 : Prop :=
  (∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
      (fun k ↦ (A k : ℝ)) ~[Filter.atTop] (fun k ↦ k * (k : ℝ).log / (k : ℝ).log.log)) →
    ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∀ c : ℝ, 0 < c →
      Filter.atTop.Tendsto (fun k ↦ A k / (k : ℝ) ^ (1 + c)) (nhds 0)

/-- The conjectured asymptotic `A(k) ~ k log k / log log k`. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    (fun k ↦ (A k : ℝ)) ~[Filter.atTop] (fun k ↦ k * (k : ℝ).log / (k : ℝ).log.log)

theorem main : H1 → H2 → type_of% @Erdos359.erdos_359.parts.ii := fun h1 h2 => h1 h2

end OMA.R_Erdos359_erdos_359_parts_ii_R2
