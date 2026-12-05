import FormalConjectures.ErdosProblems.«385»

/-!
# Erdős 385(ii): a witness core for `F(n) - n → ∞`

The target asks that `F(n) - n → ∞`, where `F(n) = sup {m + p(m) : m < n composite}`. `H2` is the witness
core: for every `M`, eventually there is a composite `m < n` with `n + M ≤ m + p(m)`. `H1` is the bridge: the set
defining `F(n)` is bounded by `2n + 2`, so `F(n) ≥ m + p(m) ≥ n + M` and `F(n) - n ≥ M`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos385_erdos_385_parts_ii_R2

open Filter Asymptotics

/-- Bridge: an eventual composite witness `m < n` with `n + M ≤ m + p(m)` gives `F(n) - n ≥ M` eventually. -/
def H1 : Prop :=
  (∀ M : ℕ, ∀ᶠ n in Filter.atTop, ∃ m : ℕ, m.Composite ∧ m < n ∧ n + M ≤ m + m.minFac) →
    Filter.atTop.Tendsto (fun n ↦ Erdos385.F n - n) Filter.atTop

/-- Witness core: for every `M`, eventually some composite `m < n` has `n + M ≤ m + p(m)`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∀ᶠ n in Filter.atTop, ∃ m : ℕ, m.Composite ∧ m < n ∧ n + M ≤ m + m.minFac

theorem main : H1 → H2 → type_of% @Erdos385.erdos_385.parts.ii := fun h1 h2 => h1 h2

end OMA.R_Erdos385_erdos_385_parts_ii_R2
