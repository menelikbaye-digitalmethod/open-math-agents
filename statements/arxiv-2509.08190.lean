import Mathlib

/-!
# A lower bound on the Nieuwland constant of the tetrahedron (Theorem 3.1)

Source: arXiv:2509.08190, Raj Gosain and Benjamin Grimmer, "Some New Insights from Highly Optimized
Polyhedral Passages", Theorem 3.1 (Section 3, "New Numerically Identified Improved Passages").

This file formalizes a PROVEN result of the paper (the explicit lower bound of Theorem 3.1), not
the catalogue's open question. The catalogue sentence is: "It remains open whether every
polyhedron in three dimensions is Rupert." That question (Conjecture 1.1 of the paper, due to
Jerrad et al.) remains open, and so does the paper's Conjecture 3.1 that the bound below is the
exact value of the tetrahedron's Nieuwland constant.

Theorem 3.1 (verbatim). "The Nieuwland constant for the tetrahedron is at least √6/(1+√2)."
Its proof uses the tetrahedron (verbatim) "T_1 = convexHull{(0, 1, −√(1/8)),
(√(3/4), −1/2, −√(1/8)), (−√(3/4), −1/2, −√(1/8)), (0, 0, √(9/8))}" (all edge lengths √3).

Definitions (Section 2, verbatim). "M_{θ,φ}, denoting a rotation in ℝ³ followed by projection into
ℝ² defined as M_{θ,φ} = [[sin φ, sin θ cos φ, cos θ cos φ], [0, cos θ, −sin θ]], R_α, denoting a
rotation in ℝ², defined as R_α = [[cos α, −sin α], [sin α, cos α]], and T_{u,v}, denoting a
translation in ℝ², defined as T_{u,v}(x, y) = (x + u, y + v)." "For notational ease, we collect the
above seven parameters defining a passage as a single vector x = (u, v, θ_p, φ_p, α, θ_q, φ_q) ∈ ℝ⁷.
Given a proposed passage x, one can define the largest rescaling such that the above necessary
condition holds as μ(x) = sup{μ ≥ 0 | μ·(T_{u,v} ∘ R_α ∘ M_{θ_p,φ_p})(P) ⊂ M_{θ_q,φ_q}(P)}. Then the
Nieuwland constant for P is given by μ_P = max_{x ∈ ℝ⁷} μ(x)."

Translation choices:
* Points of ℝ³ and ℝ² are `Fin 3 → ℝ` and `Fin 2 → ℝ`; the matrices act by `Matrix.mulVec`.
* `x : Fin 7 → ℝ` is `(u, v, θ_p, φ_p, α, θ_q, φ_q)` in this order. The containment in `μ(x)` is
  the closed one (`⊆`), as in the paper's definition of `μ(x)`.
* `μ(x)` and `μ_P` are real suprema (`sSup`); the paper's `max` is replaced by `sSup`, which agrees
  with it whenever the maximum exists. The lower bound below is a statement about this supremum.
* "The tetrahedron" is the paper's tetrahedron `T_1`, the convex hull of the four listed vertices.
-/

namespace OMA.S_arxiv_2509_08190

open Real Matrix

/-- `M_{θ,φ}`: rotation in `ℝ³` followed by projection to `ℝ²`. -/
noncomputable def Mproj (θ φ : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  !![sin φ, sin θ * cos φ, cos θ * cos φ; 0, cos θ, -sin θ]

/-- `R_α`: rotation in `ℝ²`. -/
noncomputable def Rot (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cos α, -sin α; sin α, cos α]

/-- `T_{u,v}`: translation in `ℝ²`. -/
def Trans (u v : ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  w + ![u, v]

/-- `μ(x)` for the passage `x = (u, v, θ_p, φ_p, α, θ_q, φ_q)`. -/
noncomputable def mu (P : Set (Fin 3 → ℝ)) (x : Fin 7 → ℝ) : ℝ :=
  sSup {μ : ℝ | 0 ≤ μ ∧
    (fun p => μ • Trans (x 0) (x 1) (Rot (x 4) *ᵥ (Mproj (x 2) (x 3) *ᵥ p))) '' P ⊆
      (fun p => Mproj (x 5) (x 6) *ᵥ p) '' P}

/-- The Nieuwland constant `μ_P = max_{x ∈ ℝ⁷} μ(x)` (as a supremum). -/
noncomputable def nieuwland (P : Set (Fin 3 → ℝ)) : ℝ :=
  sSup (Set.range (mu P))

/-- The paper's tetrahedron `T_1` (edge length `√3`). -/
noncomputable def tetrahedron : Set (Fin 3 → ℝ) :=
  convexHull ℝ {![0, 1, -√(1 / 8)], ![√(3 / 4), -1 / 2, -√(1 / 8)],
    ![-√(3 / 4), -1 / 2, -√(1 / 8)], ![0, 0, √(9 / 8)]}

theorem main : √6 / (1 + √2) ≤ nieuwland tetrahedron := by
  sorry

end OMA.S_arxiv_2509_08190
