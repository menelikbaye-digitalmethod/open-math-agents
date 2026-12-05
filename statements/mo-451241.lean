import Mathlib

/-!
# $\sigma$-product of the Hilbert cube

Source: https://mathoverflow.net/questions/451241 (D.S. Lipham, 21 July 2023)
Credit: @sobrien032

> Question. Is $\sigma X$ homeomorphic to $\mathbb Q\times X$ for $X=[0,1]^\omega$ or $X=\mathbb R ^\omega$?

`main` states that at least one of the two spaces is an example: for some basepoint, `σX` is
homeomorphic to `ℚ × X`. The asker is looking for infinite-dimensional examples, and these are
the two candidates the question names, so a negative answer must rule out both, for every basepoint.

* The two choices of `X` are `ℕ → unitInterval` and `ℕ → ℝ`, each with the countable product
  topology. `unitInterval` denotes the closed real interval `[0,1]` with its subspace topology.
* The basepoint `p` may be any point of `X` (the question's spaces are homogeneous). It is a point of the whole inner product.
  `SigmaProd p` is the subtype of the outer sequence space `ℕ → X` whose terms equal `p`
  at every index `n` from some `N : ℕ` onward. It has the subspace topology of the outer product.
* `ℚ × X` uses the usual rational topology and the product topology. `Nonempty` of the
  homeomorphism type `≃ₜ` expresses existence of a homeomorphism.
* The dimension discussion and other examples motivate the two concrete cases. Homogeneity
  introduces the construction in the source, and the concrete statements use the specified
  spaces and an arbitrary basepoint directly.
-/

namespace OMA.S_mo_451241

/-- The sigma-product at `p`, with the subspace topology from the sequence space. -/
abbrev SigmaProd {X : Type*} (p : X) :=
  {x : ℕ → X // ∃ N : ℕ, ∀ n ≥ N, x n = p}

theorem main :
    (∃ p : ℕ → unitInterval, Nonempty (SigmaProd p ≃ₜ ℚ × (ℕ → unitInterval))) ∨
    (∃ p : ℕ → ℝ, Nonempty (SigmaProd p ≃ₜ ℚ × (ℕ → ℝ))) := by
  sorry

end OMA.S_mo_451241
