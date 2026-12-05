import Mathlib

/-!
# Hilbert C*-modules, dense submodules

Source: https://mathoverflow.net/questions/76969
Credit: @xor2k

The question (MathOverflow 76969) reads:
  I read a paper in which the author uses the propetry that if $A$ is a submodule of a
  Hilbert $C^\ast$ module ($C$ is a $C^*$ algebra) such that
  $A^\bot=0$ then $A$ is dense. I don't know how to prove it since in a gneral Hilbert module
  over a $C^*$ algebra $(A^\bot)^\bot$ is greater than $Closure(A)$ and the standard Hilbert
  space proof does not work.
  The paper in question is:
  UNBOUNDED OPERATORS ON HILBERT C∗-MODULES OVER C∗-ALGEBRAS OF COMPACT OPERATORS by Guljas

What is stated: the property in the generality in which the question formulates it, for every
(unital) C*-algebra `C` and every Hilbert C*-module `E` over `C`: a submodule `A` of `E` with
`A^⊥ = 0` is dense in `E`.

Conventions and reading choices:
* Hilbert C*-modules are Mathlib's `CStarModule C E`. Mathlib's convention is that `E` carries
  a left action of `C` and the `C`-valued inner product `⟪x, y⟫_C` is `C`-linear in the second
  argument (`⟪x, c • y⟫_C = c * ⟪x, y⟫_C`); this is the mirror image of the right-module
  convention of the literature and changes nothing.
* A submodule is a complex linear subspace `A` of `E` that is closed under the action of `C`.
* `A^⊥ = 0` means: the only `y` with `⟪x, y⟫_C = 0` for all `x ∈ A` is `y = 0`.
* Dense refers to the norm topology of `E` (the norm of the Hilbert C*-module).
* `C` is taken unital (`CStarAlgebra`); this only restricts the class of algebras, so a
  counterexample with a unital algebra also refutes the claim for all C*-algebras.
* The paper cited in the question works over C*-algebras of compact operators; that special
  setting is not stated. The question states the property for a general C*-algebra, and that
  general property is what `main` asserts.
-/

namespace OMA.S_mo_76969

open scoped InnerProductSpace ComplexOrder

theorem main : ∀ (C E : Type) [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C E] [CStarModule C E]
    (A : Submodule ℂ E), (∀ (c : C) (x : E), x ∈ A → c • x ∈ A) →
    (∀ y : E, (∀ x ∈ A, ⟪x, y⟫_C = 0) → y = 0) → Dense (A : Set E) := by
  sorry

end OMA.S_mo_76969
