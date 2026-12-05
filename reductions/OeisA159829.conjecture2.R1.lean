import FormalConjectures.OEIS.«159829»

/-!
# A159829 (ii): a counting core for infinitude

The target asks that the set `S` is infinite. `H2` is the counting core: for every natural `m` there is `N`
such that at least `m` elements of `S` lie below `N`. `H1` is the bridge: a finite `S` has
`#(S ∩ [0,N)) ≤ #S` for every `N`, which fails at `m = #S + 1`.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA159829_conjecture2_R1

open Filter Asymptotics OeisA159829

/-- Bridge: unbounded counts `#(S ∩ [0,N))` force `S` to be infinite. -/
def H1 : Prop :=
  (∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, ∃ N : ℕ, m ≤ (({p : ℕ | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ p.Prime ∧ p = n ^ k + m ^ k + 1}) ∩ Set.Iio N).ncard) →
    ∀ k : ℕ, 3 ≤ k → Set.Infinite ({p : ℕ | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ p.Prime ∧ p = n ^ k + m ^ k + 1})

/-- Counting core: for every `m`, some `N` with at least `m` elements of `S` below `N`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, ∃ N : ℕ, m ≤ (({p : ℕ | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ p.Prime ∧ p = n ^ k + m ^ k + 1}) ∩ Set.Iio N).ncard

theorem main : H1 → H2 → type_of% @OeisA159829.conjecture2 := fun h1 h2 => h1 h2

end OMA.R_OeisA159829_conjecture2_R1
