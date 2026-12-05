import FormalConjectures.Wikipedia.WieferichPrime

/-!
# Wieferich primes: a counting core for infinitude

The target asks that the set `S` is infinite. `H2` is the counting core: for every natural `m` there is `N`
such that at least `m` elements of `S` lie below `N`. `H1` is the bridge: a finite `S` has
`#(S ∩ [0,N)) ≤ #S` for every `N`, which fails at `m = #S + 1`.
-/

-- Credit: @dogaozden

namespace OMA.R_WieferichPrime_infinite_isWieferichPrime_R1

open Filter Asymptotics WieferichPrime

/-- Bridge: unbounded counts `#(S ∩ [0,N))` force `S` to be infinite. -/
def H1 : Prop :=
  (∀ m : ℕ, ∃ N : ℕ, m ≤ (({p : ℕ | IsWieferichPrime p}) ∩ Set.Iio N).ncard) →
    Set.Infinite ({p : ℕ | IsWieferichPrime p})

/-- Counting core: for every `m`, some `N` with at least `m` elements of `S` below `N`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, m ≤ (({p : ℕ | IsWieferichPrime p}) ∩ Set.Iio N).ncard

theorem main : H1 → H2 → type_of% @WieferichPrime.infinite_isWieferichPrime := fun h1 h2 => h1 h2

end OMA.R_WieferichPrime_infinite_isWieferichPrime_R1
