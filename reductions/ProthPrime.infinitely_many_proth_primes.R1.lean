import FormalConjectures.Wikipedia.ProthPrime

/-!
# Proth primes: a counting core for infinitude

The target asks that the set `S` is infinite. `H2` is the counting core: for every natural `m` there is `N`
such that at least `m` elements of `S` lie below `N`. `H1` is the bridge: a finite `S` has
`#(S ∩ [0,N)) ≤ #S` for every `N`, which fails at `m = #S + 1`.
-/

-- Credit: @dogaozden

namespace OMA.R_ProthPrime_infinitely_many_proth_primes_R1

open Filter Asymptotics ProthPrime

/-- Bridge: unbounded counts `#(S ∩ [0,N))` force `S` to be infinite. -/
def H1 : Prop :=
  (∀ m : ℕ, ∃ N : ℕ, m ≤ (({N : ℕ | IsProthPrime N}) ∩ Set.Iio N).ncard) →
    Set.Infinite ({N : ℕ | IsProthPrime N})

/-- Counting core: for every `m`, some `N` with at least `m` elements of `S` below `N`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, m ≤ (({N : ℕ | IsProthPrime N}) ∩ Set.Iio N).ncard

theorem main : H1 → H2 → type_of% @ProthPrime.infinitely_many_proth_primes := fun h1 h2 => h1 h2

end OMA.R_ProthPrime_infinitely_many_proth_primes_R1
