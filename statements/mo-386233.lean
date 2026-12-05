import Mathlib

/-!
# Many non-isomorphic products of two simple groups with the same order

Source: https://mathoverflow.net/questions/386233
Credit: @petepp2

Call a finite group 2-simple if it is isomorphic to `S × T` with `S, T` simple. Are there
arbitrarily many pairwise non-isomorphic 2-simple groups of the same order? (An answer gives four:
`A₇ × PSp(6,2)`, `PSU(3,3) × J₂`, `A₈ × A₉`, `PSL(3,4) × A₉` have equal order.)

Simple groups are taken in Mathlib's sense (`IsSimpleGroup`, which includes cyclic groups of prime
order). We state the positive answer.
-/

namespace OMA.S_mo_386233

/-- `G` is isomorphic to a product of two finite simple groups. -/
def IsTwoSimple (G : Type) [Group G] : Prop :=
  ∃ (S T : Type) (_ : Group S) (_ : Group T) (_ : Finite S) (_ : Finite T),
    IsSimpleGroup S ∧ IsSimpleGroup T ∧ Nonempty (G ≃* S × T)

/-- MathOverflow 386233: for every `k` there are `k` pairwise non-isomorphic 2-simple groups of the
same order. -/
theorem main : ∀ k : ℕ, ∃ (N : ℕ) (G : Fin k → Type) (_ : ∀ i, Group (G i)),
    (∀ i, Nat.card (G i) = N ∧ IsTwoSimple (G i)) ∧
    ∀ i j, i ≠ j → IsEmpty (G i ≃* G j) := by
  sorry

end OMA.S_mo_386233
