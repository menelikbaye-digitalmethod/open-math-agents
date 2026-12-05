import Mathlib

/-!
# More than g - 1 automorphisms with pairwise disjoint graphs

Source: https://mathoverflow.net/questions/498169
Credit: @t1c1

The question asks for a smooth complex projective curve of genus g with more than g - 1
automorphisms whose graphs are pairwise disjoint (any two of them differ at every point).
main states that such a curve exists among smooth plane curves: a nonempty smooth curve V(F) in
P^2 of degree d at least 4, of genus g = (d - 1)(d - 2)/2 by the degree-genus formula, with more
than g - 1 such automorphisms, each induced by an invertible linear map preserving F.
Conventions: points of P^2 are nonzero vectors of C^3 up to scalars; smooth is the Jacobian
criterion.
-/

namespace OMA.S_mo_498169

open MvPolynomial

/-- The plane curve `V(F)` in `P^2` is smooth: the partial derivatives of `F` have no common
nonzero zero (the Jacobian criterion). -/
def IsSmoothPlaneCurve (F : MvPolynomial (Fin 3) ℂ) : Prop :=
  ∀ v : Fin 3 → ℂ, v ≠ 0 → ∃ i, eval v (pderiv i F) ≠ 0

/-- The matrices `σ k` are invertible and preserve `F`, so they act on the curve `V(F)`, and
any two of these automorphisms have disjoint graphs: for `k ≠ l` and every point `[v]` of the
curve, the points `[σ k v]` and `[σ l v]` of `P^2` differ. -/
def HasDisjointGraphs (F : MvPolynomial (Fin 3) ℂ) {n : ℕ}
    (σ : Fin n → Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (∀ k, IsUnit (σ k).det ∧ ∀ v, eval ((σ k).mulVec v) F = eval v F) ∧
  ∀ k l, k ≠ l → ∀ v : Fin 3 → ℂ, v ≠ 0 → eval v F = 0 →
    ∀ c : ℂ, (σ k).mulVec v ≠ c • (σ l).mulVec v

theorem main : ∃ (d : ℕ) (F : MvPolynomial (Fin 3) ℂ), 4 ≤ d ∧ F.IsHomogeneous d ∧
    IsSmoothPlaneCurve F ∧ (∃ v : Fin 3 → ℂ, v ≠ 0 ∧ eval v F = 0) ∧
    ∃ (n : ℕ) (σ : Fin n → Matrix (Fin 3) (Fin 3) ℂ),
      (d - 1) * (d - 2) / 2 - 1 < n ∧ HasDisjointGraphs F σ := by
  sorry

end OMA.S_mo_498169
