import Mathlib

/-!
# Limits of complex projective varieties in the Hausdorff topology

Source: https://mathoverflow.net/questions/211574
-- Credit: @max-otc

Claim refuted in the comments (the approach in the answer by category_student): fix `d`.
If subspaces `M_k` of degree `d` homogeneous polynomials converge to a subspace `M`
(in the Grassmannian), then the common vanishing loci `V(M_k)` converge to `V(M)` in the
Hausdorff topology on closed subsets of `CP^n`. The comment gives the counterexample
`M = <x^2 y, x y^2>`, `M_k = <x^2 y, x y^2 + (x+y)^3 / k>`.

Conventions:
* `CP^n` is `Projectivization ℂ (Fin (n+1) → ℂ)`, with the Fubini-Study distance
  `arccos (|<x,y>| / (|x| |y|))`, which does not depend on the chosen representatives.
  Any Riemannian metric on `CP^n` gives the same Hausdorff topology.
* `V(f)` is the common zero set of the homogeneous polynomials `f i`.
* `M_k → M` is expressed by `M = span (p i)` with `p` linearly independent and
  `M_k = span (q k i)`, where `q k i → p i` coefficientwise. This is convergence in the
  Grassmannian `Gr(r, homogeneous polys of degree d)`.
* Hausdorff convergence `V_k → V`: for every `ε > 0` there is `K` such that for `k > K`,
  `V ⊆ N_ε(V_k)` and `V_k ⊆ N_ε(V)`, where `N_ε` is the open `ε`-neighborhood.
-/

namespace OMA.S_mo_211574

/-- Fubini-Study distance on `CP^n`. -/
noncomputable def fsDist {n : ℕ}
    (P Q : Projectivization ℂ (Fin (n + 1) → ℂ)) : ℝ :=
  Real.arccos
    (‖∑ i, (starRingEnd ℂ) (P.rep i) * Q.rep i‖ /
      (Real.sqrt (∑ i, ‖P.rep i‖ ^ 2) * Real.sqrt (∑ i, ‖Q.rep i‖ ^ 2)))

/-- Common zero set in `CP^n` of a finite family of homogeneous polynomials. -/
def zeroSet {n r : ℕ} (f : Fin r → MvPolynomial (Fin (n + 1)) ℂ) :
    Set (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
  {P | ∀ i, MvPolynomial.eval P.rep (f i) = 0}

theorem main :
    ∀ (n d r : ℕ) (p : Fin r → MvPolynomial (Fin (n + 1)) ℂ)
      (q : ℕ → Fin r → MvPolynomial (Fin (n + 1)) ℂ),
      (∀ i, (p i).IsHomogeneous d) →
      (∀ k i, (q k i).IsHomogeneous d) →
      LinearIndependent ℂ p →
      (∀ i m, Filter.Tendsto (fun k => (q k i).coeff m) Filter.atTop
        (nhds ((p i).coeff m))) →
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k, K < k →
        (∀ P ∈ zeroSet p, ∃ Q ∈ zeroSet (q k), fsDist P Q < ε) ∧
        (∀ Q ∈ zeroSet (q k), ∃ P ∈ zeroSet p, fsDist Q P < ε) := by
  sorry

end OMA.S_mo_211574
