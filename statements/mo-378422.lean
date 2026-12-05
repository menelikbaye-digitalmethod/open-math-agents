import Mathlib

/-!
# C*-algebras whose nontrivial projections form a nonempty compact connected set

Source: https://mathoverflow.net/questions/378422

The first ask of the question, quoted: Apart from `M_2(ℂ)`, what is an example of a `C^*` algebra
`A` whose set of non trivial projections form a non empty compact connected set?

The answer stated here: such an example exists. The theorem says there is a C*-algebra, not
isomorphic to `M_2(ℂ)`, whose non trivial projections form a non empty compact connected set.

Left out: the two further asks, whether there is such an example with trivial center, and
whether there is one that is a simple C*-algebra.

Reading. A C*-algebra is a complex C*-algebra and need not have a unit; this is Mathlib's
`NonUnitalCStarAlgebra`, which includes the unital ones. A projection is a self-adjoint
idempotent. It is non trivial when it is not zero and not a unit of the algebra; in an algebra
without unit this only excludes zero. Compact and connected are meant in the norm topology, as
the asker confirms in a comment. Apart from `M_2(ℂ)` is read as: not isomorphic to `M_2(ℂ)` as a
star algebra.

Note on the example. The algebra used in the proof has no unit: it is `ℂ × C₀`, with `C₀` the
continuous complex functions on `[0, 1]` that vanish at `0`. Its only non trivial projection is
`(1, 0)`, so the set is a single point. A unital algebra cannot have exactly one non trivial
projection, since `1 - p` is another; whether a unital example other than `M_2(ℂ)` exists is not
settled here.

The question had no accepted answer when read (2026-11-29 UTC); it had no answer post. The
answer and the proof here are this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_378422

theorem main :
    ∃ (A : Type) (alg : NonUnitalCStarAlgebra A),
      letI : NonUnitalCStarAlgebra A := alg
      let P : Set A := {p | IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧
        ¬ (∀ a : A, p * a = a ∧ a * p = a)}
      (¬ ∃ f : NonUnitalStarAlgHom ℂ A (Matrix (Fin 2) (Fin 2) ℂ), Function.Bijective f) ∧
        P.Nonempty ∧ IsCompact P ∧ IsConnected P := by
  sorry

end OMA.S_mo_378422
