import Mathlib

/-!
# Formally étale algebras over fields of characteristic zero are ind-étale

Source: https://mathoverflow.net/questions/368849

The question asks for an example of a formally étale algebra over a field of characteristic
`0` which is not ind-étale (a union of étale extensions), or for a reason why no such example
can exist. In characteristic `p` such examples are given by perfections, e.g.
`𝔽_p[t^{1/p^∞}]`.

We formalize the assertion that no such example exists: for every field `k` of characteristic
zero and every commutative `k`-algebra `A` (not assumed noetherian) which is formally étale
over `k` (`Algebra.FormallyEtale k A`), the algebra `A` is ind-étale over `k`. If this
assertion is false, a counterexample (the example asked for) is filed as a disproof.

Conventions. Ind-étale means a filtered colimit of étale `k`-algebras. Over a field, a
quotient of an étale algebra (a finite product of finite separable field extensions) is again
étale, so the images of the étale algebras in the colimit are étale subalgebras, and
`A` is ind-étale exactly when it is the directed union of its étale `k`-subalgebras, i.e. when
every finite subset of `A` is contained in a `k`-subalgebra which is étale over `k`
(`Algebra.Etale`, formally étale and of finite presentation). This is the definition
`IsIndEtale` used below, matching the phrase union of étale extensions in the question.
-/

namespace OMA.S_mo_368849

universe u v

/-- `A` is ind-étale over the field `k`: it is the directed union of its étale
`k`-subalgebras, i.e. every finite subset of `A` lies in a `k`-subalgebra that is étale
over `k`. -/
def IsIndEtale (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A] : Prop :=
  ∀ s : Finset A, ∃ B : Subalgebra k A, (s : Set A) ⊆ B ∧ Algebra.Etale k B

theorem main : ∀ (k : Type u) (A : Type v) [Field k] [CharZero k] [CommRing A] [Algebra k A],
    Algebra.FormallyEtale k A → IsIndEtale k A := by
  sorry

end OMA.S_mo_368849
