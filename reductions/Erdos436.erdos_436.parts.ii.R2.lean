import FormalConjectures.ErdosProblems.«436»

/-!
# Erdős 436(ii): a uniform bound core for `Λ(k,3) < ∞`

The target asks that `Λ(k,3) = limsup_p r(k,3,p)` is finite for odd `k ≥ 3`. `H2` is the uniform-bound core: there
is a natural `N` with `r(k,3,p) ≤ N` for all sufficiently large primes `p`. `H1` is the bridge: the limsup along
the large primes is then at most `N < ∞`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos436_erdos_436_parts_ii_R2

open Filter Asymptotics

/-- Bridge: an eventual uniform bound `r(k,3,p) ≤ N` over primes gives `Λ(k,3) ≤ N < ∞`. -/
def H1 : Prop :=
  (∀ k ≥ 3, Odd k → ∃ N : ℕ, ∀ᶠ p in Filter.atTop, p.Prime → Erdos436.r k 3 p ≤ (N : ℕ∞)) →
    ∀ k ≥ 3, Odd k → Erdos436.runLimsup k 3 < ⊤

/-- Uniform-bound core: for odd `k ≥ 3`, `r(k,3,p) ≤ N` for all sufficiently large primes `p`. -/
def H2 : Prop :=
  ∀ k ≥ 3, Odd k → ∃ N : ℕ, ∀ᶠ p in Filter.atTop, p.Prime → Erdos436.r k 3 p ≤ (N : ℕ∞)

theorem main : H1 → H2 → type_of% @Erdos436.erdos_436.parts.ii := fun h1 h2 => h1 h2

end OMA.R_Erdos436_erdos_436_parts_ii_R2
