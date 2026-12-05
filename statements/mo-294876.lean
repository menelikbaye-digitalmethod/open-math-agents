import Mathlib

/-!
# Do sufficiently large Banach spaces admit non-compact operators with not too large range?

Source: https://mathoverflow.net/questions/294876 (Tomasz Kania, CC BY-SA 3.0).
Credit: @jeremyfo

The source: does there exist a cardinal number `λ` such that for every Banach space `X` of
density/cardinality at least `λ` there exists a non-compact bounded linear operator
`T : X → X` such that the range `T[X]` has smaller density than `X`? By density is meant the
minimal cardinality of a dense set.

`main` states that such a cardinal exists, as the question is asked. A negative answer is a
proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* The source writes density/cardinality. `main` uses the density. The two readings give the
  same question: the cardinality of an infinite-dimensional Banach space is `d ^ ℵ₀`, where
  `d` is its density, so a lower bound on one yields a lower bound on the other.
* The scalar field is not named in the source. `main` asks for one cardinal which works for
  real and for complex Banach spaces.
* The density of the range `T[X]` is its density as a subspace of `X`.
* `main` is stated for the Banach spaces of one universe `u`, with `λ` a cardinal of that
  universe.
-/

namespace OMA.S_mo_294876

universe u

/-- The density of a topological space: the least cardinality of a dense subset. -/
noncomputable def dens (Y : Type u) [TopologicalSpace Y] : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ S : Set Y, Dense S ∧ Cardinal.mk S = κ}

theorem main :
    ∃ κ : Cardinal.{u},
      ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
        [CompleteSpace X],
        κ ≤ dens X →
        ∃ T : X →L[𝕜] X, ¬ IsCompactOperator T ∧ dens (Set.range T) < dens X := by
  sorry

end OMA.S_mo_294876
