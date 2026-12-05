import Mathlib

/-!
# Are all linear functionals on `R^ℕ` finite combinations of point evaluations?

Source: https://mathoverflow.net/questions/501696

Let `R` be a commutative unital ring with `0 ≠ 1`. The set `R^ℕ` of all functions `ℕ → R` is an
`R`-module (pointwise operations). Let `H = Hom_R(R^ℕ, R)`. Every point evaluation
`π_k : R^ℕ → R` is in `H`, hence so is every finite linear combination `∑_{k=1}^n α_k π_k`.
The question asks: is it true that every `φ ∈ H` is a finite linear combination of point
evaluations?

`main` states that the answer is no in general: it is not the case that for every nontrivial
commutative ring `R` every `R`-linear map `φ : (ℕ → R) → R` is a finite linear combination of
point evaluations. A disproof of `main` would show that the answer is yes for every such ring.

Formalization notes:
* `R^ℕ` is `ℕ → R` with Mathlib's pointwise module structure; `H` is `(ℕ → R) →ₗ[R] R`.
* The ring `R` is arbitrary (commutative, `Nontrivial` encodes `0 ≠ 1`), as in the question,
  which fixes an arbitrary such ring; the general question is false as soon as one ring fails.
  The axiom of choice is available, as the question assumes.
* A finite linear combination of point evaluations is given by a finite set `s` of indices and
  coefficients `α`, acting as `x ↦ ∑_{k ∈ s} α k * x k`. Indexing over an arbitrary finite set
  instead of `1, …, n` is equivalent, since coefficients may vanish.
* The finer classification of the rings for which the answer is yes (asked about as a follow-up
  in the source, e.g. for `K[X]`) is not formalized here.
-/

namespace OMA.S_mo_501696

theorem main : ¬ ∀ (R : Type) [CommRing R] [Nontrivial R] (φ : (ℕ → R) →ₗ[R] R),
    ∃ (s : Finset ℕ) (α : ℕ → R), ∀ x : ℕ → R, φ x = ∑ k ∈ s, α k * x k := by
  sorry

end OMA.S_mo_501696
