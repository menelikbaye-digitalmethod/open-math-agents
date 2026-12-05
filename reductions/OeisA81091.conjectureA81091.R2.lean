import FormalConjectures.OEIS.«81091»

/-!
# A081091: a counting core for infinitude

The target asks that the set `S` is infinite. `H2` is the counting core: for every natural `m` there is `N`
such that at least `m` elements of `S` lie below `N`. `H1` is the bridge: a finite `S` has
`#(S ∩ [0,N)) ≤ #S` for every `N`, which fails at `m = #S + 1`.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA81091_conjectureA81091_R2

open Filter Asymptotics OeisA81091

/-- Bridge: unbounded counts `#(S ∩ [0,N))` force `S` to be infinite. -/
def H1 : Prop :=
  (∀ m : ℕ, ∃ N : ℕ, m ≤ (({p : ℕ | A p}) ∩ Set.Iio N).ncard) →
    Set.Infinite ({p : ℕ | A p})

/-- Counting core: for every `m`, some `N` with at least `m` elements of `S` below `N`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, m ≤ (({p : ℕ | A p}) ∩ Set.Iio N).ncard

theorem main : H1 → H2 → type_of% @OeisA81091.conjectureA81091 := fun h1 h2 => h1 h2

end OMA.R_OeisA81091_conjectureA81091_R2
