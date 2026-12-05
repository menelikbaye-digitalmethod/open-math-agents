import Mathlib

/-!
# Fixed point subalgebra

Source: https://mathoverflow.net/questions/404059
Credit: @isaiahadams7

The post asks:
'Suppose that $M$ is a von Neuman algebra and we have an action of a finite group $G$ on $M$. Denote by $M^{G}$ the fixed point subalgebra and suppose that $M^{G}=\mathbb{C}$ (i.e., we have an ergodic action of $G$ on $M$). Is there an elementary way to see why $M$ is finite dimensional?'

`main` states the mathematical fact behind the question: a von Neumann algebra carrying an ergodic
action of a finite group is finite dimensional over the complex numbers. The word 'elementary' is
a request about the style of proof and is not part of the formal statement.

Reading choices:
* A von Neumann algebra is an abstract W-star algebra: a (unital, complex) `CStarAlgebra M` with
  `WStarAlgebra M`, Mathlib's version of Sakai's definition (a C-star algebra with a Banach space
  predual). This is equivalent to the concrete definition and avoids fixing a Hilbert space.
* An action of `G` on `M` is an action by star-algebra automorphisms, i.e. a group homomorphism
  `σ : G →* (M ≃⋆ₐ[ℂ] M)`, the standard meaning for operator algebras. No continuity in the group
  variable is needed since `G` is finite, and star-automorphisms of a W-star algebra are
  automatically normal.
* `G` is a finite group: `[Group G] [Finite G]`.
* The hypothesis that the fixed point subalgebra equals the scalars is: every `x` fixed by all
  `σ g` is of the form `algebraMap ℂ M c`. (The reverse inclusion holds automatically.)
* Finite dimensional means `FiniteDimensional ℂ M`.
* The zero algebra is not excluded; it is finite dimensional, so this does not affect the claim.
* The answer is read as yes: `main` is the claim that `M` is finite dimensional.

Disclosure: there are no answers on the page as of the dump. A comment by Narutaka Ozawa notes that
the conditional expectation `E = |G|^{-1} ∑ σ_g` onto the fixed points satisfies
`E(x) ≥ |G|^{-1} x` for `x ≥ 0`, so `M` has at most `|G|` mutually orthogonal nonzero projections;
the asker replies asking why this gives finite dimension, and that is not answered on the page.
-/

namespace OMA.S_mo_404059

/-- A von Neumann algebra `M` (a W-star algebra) with an action `σ` of a finite group `G` by
star-algebra automorphisms whose only fixed points are the scalars is finite dimensional. -/
theorem main : ∀ (M : Type*) [CStarAlgebra M] [WStarAlgebra M] (G : Type*) [Group G] [Finite G]
    (σ : G →* (M ≃⋆ₐ[ℂ] M)),
    (∀ x : M, (∀ g : G, σ g x = x) → ∃ c : ℂ, x = algebraMap ℂ M c) →
    FiniteDimensional ℂ M := by
  sorry

end OMA.S_mo_404059
