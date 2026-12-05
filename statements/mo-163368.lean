import Mathlib

/-!
# Nontrivial coidempotents on the polynomial coalgebra `ℂ[x]`

Source: https://mathoverflow.net/questions/163368

The question defines a *coidempotent* on a coalgebra `(C, Δ, ε)` as a linear map `T : C → C`
with

* `(T ⊗ Id) ∘ Δ = Δ ∘ T`,
* `T ^ 2 = T`,

and calls it *nontrivial* when it is neither `Id` nor `0`.  Question 1 of the post asks:
is there a nontrivial coidempotent for the standard comatrix coalgebra or for `ℂ[x]`, with
their natural coalgebra structures, respectively?

Part formalized: the `ℂ[x]` half of Question 1, stated in the affirmative as asked
(`main` says that a nontrivial coidempotent on `ℂ[x]` exists).  This half is the one that is a
single precise claim: the comatrix half depends on an unspecified size `n`, and Questions 2
and 3 of the post are open-ended (`is there a natural ...`, `is ... equivalent to ...`).

Conventions and reading choices.

* The ground field is `ℂ` and `ℂ[x]` is `Polynomial ℂ`.
* The natural coalgebra structure on `ℂ[x]` is read as the one of the polynomial Hopf algebra
  (the coordinate ring of the additive group): `Δ` is the unique `ℂ`-algebra homomorphism
  `ℂ[x] → ℂ[x] ⊗ ℂ[x]` with `Δ x = x ⊗ 1 + 1 ⊗ x`, that is
  `Δ (x ^ n) = ∑ k, (n choose k) • (x ^ k ⊗ x ^ (n - k))`.  Mathlib has no coalgebra instance
  on `Polynomial`, so `Δ` is defined here as `comul`.  Over `ℂ` the divided power coalgebra
  (`Δ d_n = ∑ k, d_k ⊗ d_(n - k)`) is isomorphic to it through `d_n ↦ x ^ n / n!`, so that
  reading gives the same answer.  The monoid coalgebra reading (every `x ^ n` grouplike) is a
  different coalgebra and is NOT the one stated here.
* The counit does not occur in the definition of a coidempotent given in the question, so it
  does not occur here.
* `T ⊗ Id` is `TensorProduct.map T LinearMap.id`, `T ^ 2 = T` is `T ∘ₗ T = T`, and the
  tensor product is over `ℂ`.
-/

open Polynomial TensorProduct

namespace OMA.S_mo_163368

/-- The comultiplication of the polynomial Hopf algebra `ℂ[x]`: the `ℂ`-algebra homomorphism
`ℂ[x] → ℂ[x] ⊗ ℂ[x]` sending `x` to `x ⊗ 1 + 1 ⊗ x`, seen as a `ℂ`-linear map. -/
noncomputable def comul : ℂ[X] →ₗ[ℂ] ℂ[X] ⊗[ℂ] ℂ[X] :=
  (Polynomial.aeval
    ((X : ℂ[X]) ⊗ₜ[ℂ] (1 : ℂ[X]) + (1 : ℂ[X]) ⊗ₜ[ℂ] (X : ℂ[X]))).toLinearMap

/-- A coidempotent on the coalgebra `ℂ[x]` in the sense of the question: a linear map `T`
with `(T ⊗ Id) ∘ Δ = Δ ∘ T` and `T ∘ T = T`. -/
def IsCoidempotent (T : ℂ[X] →ₗ[ℂ] ℂ[X]) : Prop :=
  (TensorProduct.map T LinearMap.id) ∘ₗ comul = comul ∘ₗ T ∧ T ∘ₗ T = T

/-- Question 1 (the `ℂ[x]` half), in the affirmative as asked: there is a nontrivial
coidempotent on `ℂ[x]`, that is one which is neither `0` nor `Id`. -/
theorem main :
    ∃ T : ℂ[X] →ₗ[ℂ] ℂ[X], IsCoidempotent T ∧ T ≠ 0 ∧ T ≠ LinearMap.id := by sorry

end OMA.S_mo_163368
