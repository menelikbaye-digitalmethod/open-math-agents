import Mathlib

/-!
# The product of Lindelöf spaces

Source: https://mathoverflow.net/questions/333080 (user1, CC BY-SA 4.0).
Credit: @jeremyfo

The source: let `X = ∏ X_n ⊆ ∏ ℵ_n` (products over `n ∈ ω`), where `X_n ⊆ ℵ_n` (where `ℵ_n` is
the space with the order topology) is Lindelöf for each `n ∈ ω`. Must `X` be Lindelöf?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* `ℵ_n` is the initial ordinal `ω_n`, that is the set of ordinals below `ω_n`, with its order
  topology. A subset `X_n` of it is a set of ordinals below `ω_n`, with the subspace topology.
  This is the same as the topology induced by the order topology of all ordinals, because the
  ordinals below `ω_n` form an initial segment.
* The product carries the product topology, and Lindelöf is Mathlib's `IsLindelof`.
-/

namespace OMA.S_mo_333080

theorem main :
    ∀ X : ℕ → Set Ordinal.{0},
      (∀ n : ℕ, X n ⊆ Set.Iio (Ordinal.omega (n : Ordinal.{0}))) →
      (∀ n : ℕ, IsLindelof (X n)) →
      IsLindelof (Set.pi Set.univ X) := by
  sorry

end OMA.S_mo_333080
