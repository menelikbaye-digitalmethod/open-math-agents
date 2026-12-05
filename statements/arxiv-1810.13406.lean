import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Basic

namespace OMA.S_arxiv_1810_13406

open scoped BigOperators

-- Alishahi and Dowlin, Lemma 3.8. Cut the disc into directed edge
-- segments and number its interior vertices in braid order. Boundary
-- endpoints are numbered 0 and n + 1. Segments on the same original
-- edge carry the same polynomial variable.
noncomputable def edgeProduct {E V : Type} (label : E → V) (edges : Finset E) :
    MvPolynomial V ℚ :=
  ∏ e ∈ edges, MvPolynomial.X (label e)

def incoming {E : Type} (edges : Finset E) (dst : E → ℕ) (v : ℕ) : Finset E :=
  edges.filter (fun e => dst e = v)

def outgoing {E : Type} (edges : Finset E) (src : E → ℕ) (v : ℕ) : Finset E :=
  edges.filter (fun e => src e = v)

-- Only the local vertex relations used by the lemma are imposed.
-- The equality therefore also holds after imposing the other relations in R_Z.
noncomputable def vertexIdeal {E V : Type} (edges : Finset E) (src dst : E → ℕ)
    (label : E → V) (n : ℕ) : Ideal (MvPolynomial V ℚ) :=
  Ideal.span {p | ∃ v, 0 < v ∧ v ≤ n ∧
    p = edgeProduct label (incoming edges dst v) -
      edgeProduct label (outgoing edges src v)}

theorem main :
    ∀ {E V : Type} (edges : Finset E) (src dst : E → ℕ) (label : E → V) (n : ℕ),
    (∀ e ∈ edges, src e < dst e ∧ dst e ≤ n + 1) →
    Ideal.Quotient.mk (vertexIdeal edges src dst label n)
        (edgeProduct label (outgoing edges src 0)) =
      Ideal.Quotient.mk (vertexIdeal edges src dst label n)
        (edgeProduct label (incoming edges dst (n + 1))) := by
  sorry

end OMA.S_arxiv_1810_13406
