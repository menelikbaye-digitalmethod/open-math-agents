import Mathlib

/-!
Source: https://mathoverflow.net/questions/297267
Credit: @joaonevess

Question: if $p:\mathbb C\to\mathbb C$ is a degree-$n$ polynomial such that the
segment $[-1,1]$ contains no critical value of $p$ then $p^{-1}([-1,1])$ has $n$
connected components and each is homeomorphic to $[-1,1]$. The asker wants a proof
of this assertion.

Use $p$ with complex coefficients, $n$ its natural degree, and the segment given by
the complex image of the closed real interval. The critical-value condition says
that $p'$ is nonzero at every point mapping to the segment. Each preimage and each
connected component has the subspace topology. An equivalence to Fin n specifies
the exact component count, including the case of an empty preimage.

The posted answer settles this by lifting inverse branches of the covering over
the interval. The proof builds the covering using the inverse function theorem,
counts its sheets using the distinct complex roots of $p-w$, and constructs the
product homeomorphism from the lifted branches. There is no numerical data.
-/

open Set Polynomial Function

namespace OMA.S_mo_297267

def realSegment : Set ℝ := Icc (-1) 1

def complexSegment : Set ℂ := Complex.ofReal '' realSegment

def preimageSegment (p : ℂ[X]) : Set ℂ := p.eval ⁻¹' complexSegment

theorem main : ∀ p : ℂ[X],
    (∀ z, p.eval z ∈ complexSegment → p.derivative.eval z ≠ 0) →
    Nonempty (ConnectedComponents (preimageSegment p) ≃ Fin p.natDegree) ∧
      ∀ z : preimageSegment p, Nonempty (connectedComponent z ≃ₜ realSegment) := by
  sorry

end OMA.S_mo_297267
