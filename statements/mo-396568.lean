import Mathlib

/-!
# A basic question regarding classical algebraic deformation theory

Source: https://mathoverflow.net/questions/396568 (Bikram Banerjee, 1 July 2021)
Credit: @sobrien032

> Now if $A$ is not finite dimensional then I think $A[[t]] \cong A \mathbin{\hat{\otimes}} k[[t]]$, i.e. $A[[t]]$ is isomorphic to the completed tensor product of $A$ with $k[[t]]$ as a $k[[t]]$-module. Am I correct or not? If not then what is the argument?

`main` states the affirmative answer as the existence of a `k[[t]]`-linear equivalence.

Here `k` is a field of characteristic zero and `A` is an associative unital
`k`-algebra, possibly noncommutative. The hypothesis `¬ Module.Finite k A`
means that `A` is infinite-dimensional as a `k`-vector space.
The variable `t` is Mathlib's `PowerSeries.X`. On `A[[t]]` the scalar action
is left multiplication after applying `algebraMap k A` coefficientwise.
The algebraic tensor product is written with `k[[t]]` first, using the
tensor symmetry to put the scalar action on the first factor.
The completed tensor product means the `(t)`-adic completion of this
`k[[t]]`-module, following the interpretation in Severin Barmeier's answer
(https://mathoverflow.net/a/422544).

The finite-dimensional observation and the literature's uncompleted display
are context for the infinite-dimensional question. The request for an argument
is addressed by the proof.
-/

namespace OMA.S_mo_396568

open scoped TensorProduct PowerSeries

/-- The scalar power series act through the coefficientwise ring homomorphism. -/
noncomputable abbrev seriesModule (k A : Type*) [CommRing k] [Ring A] [Algebra k A] :
    Module (PowerSeries k) (PowerSeries A) :=
  (PowerSeries.map (algebraMap k A)).toModule

theorem main :
    ∀ (k A : Type*) [Field k] [CharZero k] [Ring A] [Algebra k A],
      ¬ Module.Finite k A →
        letI := seriesModule k A
        Nonempty (A⟦X⟧ ≃ₗ[k⟦X⟧]
          AdicCompletion (Ideal.span {(PowerSeries.X : k⟦X⟧)}) (k⟦X⟧ ⊗[k] A)) := by
  sorry

end OMA.S_mo_396568
