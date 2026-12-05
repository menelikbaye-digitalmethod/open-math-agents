import FormalConjectures.Wikipedia.RudinsConjecture

/-!
# Rudin's conjecture: an integer core for `Q(N) = O(√N)`

The target asks that `Q(N) = O(√N)` over the reals. `H2` is the integer core: a natural `C` with
`Q(N)² ≤ C N` for every `N`. `H1` is the bridge: taking square roots, `Q(N) ≤ √(C N) = √C · √N`.
-/

-- Credit: @dogaozden

namespace OMA.R_RudinsConjecture_rudins_conjecture_R1

open Filter Asymptotics

/-- Bridge: an integer bound `Q(N)² ≤ C N` gives `Q(N) = O(√N)`. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ N : ℕ, RudinsConjecture.Qmax N ^ 2 ≤ C * N) →
    (fun N : ℕ => (RudinsConjecture.Qmax N : ℝ)) =O[atTop] fun N : ℕ => Real.sqrt N

/-- Integer core: some natural `C` has `Q(N)² ≤ C N` for every `N`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, RudinsConjecture.Qmax N ^ 2 ≤ C * N

theorem main : H1 → H2 → type_of% @RudinsConjecture.rudins_conjecture := fun h1 h2 => h1 h2

end OMA.R_RudinsConjecture_rudins_conjecture_R1
