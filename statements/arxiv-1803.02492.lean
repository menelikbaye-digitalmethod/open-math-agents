import Mathlib

/-!
# Counting quadrilaterals of the `(2n+2)`-gon lying in a closed half-disk (Corollary 4.12)

Source: arXiv:1803.02492, Melissa Sherman-Bennett, "Combinatorics of X-variables in finite type
cluster algebras", Corollary 4.12 (with Definition 4.10 and Proposition 4.11).

This file formalizes a PROVEN result of the paper (Corollary 4.12), not the catalogue's open
question. The catalogue sentence is: "We conjecture that similar results hold for cluster algebras
from arbitrary marked surfaces, and obtain corollaries regarding the structure of finite type
cluster algebras of geometric type."

Setting (Section 4, type `C_n`, verbatim): "We now consider P = P_{2n+2}. For i ∈ {1, ..., 2n+2},
let i' := i + n + 1 (considered mod 2n + 2)."
"Definition 4.10. A diameter of P_{2n+2} is an arc from vertex i to vertex i', denoted by δ_i. The
(closures of) half-disks resulting from removing δ_i from P_{2n+2} are (closed) δ_i-half-disks."
"Proposition 4.11. Let Q be the set of quadrilaterals of P_{2n+2}, Q_1 be the set of quadrilaterals
contained in a closed δ_i-half-disk some i, ..."
"Corollary 4.12. |Q_1| = 1/2 ( binom(2n+2, 4) − binom(n+1, 2) )."
Quadrilaterals of a polygon are determined by their four vertices (Section 4: "quadrilaterals in a
polygon are uniquely [determined by their vertices]", giving q(P_{n+3}) = binom(n+3, 4)).

Translation choices:
* The vertices `1, ..., 2n+2` (clockwise) are `ZMod (2n+2)`; a quadrilateral is a 4-element
  set of vertices.
* The two closed half-disks of the diameter `δ_i` contain the vertices `i, i+1, ..., i+n+1 = i'`
  and `i', i'+1, ..., i'+n+1 = i` respectively (both endpoints of the diameter included, since
  the half-disks are closed). Letting `i` range over all vertices, the closed half-disks are
  exactly the vertex arcs `{x | (x - i).val ≤ n + 1}`.
* Boundary cases: because the half-disks are closed, a quadrilateral containing an antipodal pair
  `{i, i'}` together with two vertices on the same side of `δ_i` lies in `Q₁`; a quadrilateral
  `{i, j, i', j'}` made of two antipodal pairs lies in no closed half-disk (each arc from a vertex
  to its antipode contains exactly one of the other pair), so it is not in `Q₁`. These are the
  `binom(n+1, 2)` quadrilaterals subtracted in the corollary.
* The paper's surface `P_{2n+2}` encodes type `C_n`, so `n` is a positive integer; we state the
  corollary for all `n ≥ 1`.
-/

namespace OMA.S_arxiv_1803_02492

instance instNeZero (n : ℕ) : NeZero (2 * n + 2) := ⟨by omega⟩

/-- The vertices of the closed half-disk of `P_{2n+2}` running clockwise from `i` to `i' = i+n+1`. -/
def halfDisk (n : ℕ) (i : ZMod (2 * n + 2)) : Finset (ZMod (2 * n + 2)) :=
  Finset.univ.filter fun x => (x - i).val ≤ n + 1

/-- `Q₁`: the quadrilaterals (4-sets of vertices) of `P_{2n+2}` contained in some closed
half-disk. -/
def Q₁ (n : ℕ) : Finset (Finset (ZMod (2 * n + 2))) :=
  (Finset.univ.powersetCard 4).filter fun S => ∃ i, S ⊆ halfDisk n i

/-- Corollary 4.12 of arXiv:1803.02492: `|Q₁| = ½ (binom(2n+2,4) − binom(n+1,2))`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ((Q₁ n).card : ℚ) = (((2 * n + 2).choose 4 : ℕ) - ((n + 1).choose 2 : ℕ) : ℚ) / 2 := by
  sorry

end OMA.S_arxiv_1803_02492
