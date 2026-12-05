import FormalConjectures.ErdosProblems.«642»

/-!
# Erdős Problem 642: an integer core for `f(n) ≪ n`

The target asks that `f(n) = O(n)` over the reals. `H2` is the integer core: a natural constant `C`
with `f(n) ≤ C n` for every `n`. `H1` is the bridge: that bound is a `IsBigO` bound with constant
`C`, after identifying the norms of the natural casts.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos642_erdos_642_R2

open Filter Asymptotics

/-- Bridge: a uniform integer bound `f(n) ≤ C n` gives `f(n) = O(n)`. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ n : ℕ, Erdos642.maxEdges n ≤ C * n) →
    (fun n : ℕ => (Erdos642.maxEdges n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ))

/-- Integer core: some natural `C` has `f(n) ≤ C n` for every `n`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos642.maxEdges n ≤ C * n

theorem main : H1 → H2 → type_of% @Erdos642.erdos_642 := fun h1 h2 => h1 h2

end OMA.R_Erdos642_erdos_642_R2
