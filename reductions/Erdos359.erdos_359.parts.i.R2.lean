import FormalConjectures.ErdosProblems.«359»

/-!
# Erdős 359 (i) from the conjectured asymptotic

The target says `A(k)/k → ∞` for the sequence `A` that is good for `1`. `H2` is the conjectured
asymptotic `A(k) ~ k log k / log log k` (the problem's `isGoodFor_1_asymptotic` variant). `H1` is
the bridge: dividing by `k` gives `A(k)/k ~ log k / log log k`, and `u / log u → ∞` (because
`log = o(id)`) composed with `log k → ∞` shows the right side tends to infinity.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos359_erdos_359_parts_i_R2

open Asymptotics

/-- Bridge: the asymptotic `A(k) ~ k log k / log log k` forces `A(k)/k → ∞`. -/
def H1 : Prop :=
  (∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
      (fun k ↦ (A k : ℝ)) ~[Filter.atTop] (fun k ↦ k * (k : ℝ).log / (k : ℝ).log.log)) →
    ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
      Filter.atTop.Tendsto (fun k ↦ (A k : ℝ) / k) Filter.atTop

/-- The conjectured asymptotic `A(k) ~ k log k / log log k`. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    (fun k ↦ (A k : ℝ)) ~[Filter.atTop] (fun k ↦ k * (k : ℝ).log / (k : ℝ).log.log)

theorem main : H1 → H2 → type_of% @Erdos359.erdos_359.parts.i := fun h1 h2 => h1 h2

end OMA.R_Erdos359_erdos_359_parts_i_R2
