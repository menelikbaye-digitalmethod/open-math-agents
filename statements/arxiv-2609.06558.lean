import Mathlib

namespace OMA.S_arxiv_2609_06558

open scoped Pointwise

/-!
# Non-separable families of homothetic triangles

arXiv:2609.06558 (Y. Lian, F. Xue, Q. Yuan), Non-Separable Homothetic Triangles, Part I:
Constructions and Lower Bounds. Main result of the abstract:

there exist finite non-separable families of positive homothetic triangles with covering factors
strictly exceeding the sharp three-member bound mu = 2/3 + 2/(3 sqrt 3) of Bezdek and Langi.
This answers their question negatively.

Conventions, following Section 1 of the paper. A finite family of planar convex bodies is
non-separable if no line disjoint from its union has at least one member in each open
half-plane. For a convex body K and a family (xi_i + tau_i K), tau_i > 0, the covering factor is

  min {s > 0 : the union of the members lies in eta + s K for some eta} / (sum of the tau_i).

Non-separability and the covering factor are invariant under nonsingular affine maps, so the
triangle may be fixed to be the planar triangle conv{(0,0), (1,0), (0,1)}, as in the paper.
A line is the set of points p with a.1 * p.1 + a.2 * p.2 = b for some a ≠ 0, and its open
half-planes are given by the strict inequalities.
-/

/-- The planar triangle `conv {(0,0), (1,0), (0,1)}`. -/
def triangle : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- A finite family of planar sets is non-separable if no line disjoint from its union has at
least one member in each open half-plane. -/
def IsNonSeparable {n : ℕ} (A : Fin n → Set (ℝ × ℝ)) : Prop :=
  ¬ ∃ (a : ℝ × ℝ) (b : ℝ), a ≠ 0 ∧
    (∀ i, ∀ p ∈ A i, a.1 * p.1 + a.2 * p.2 ≠ b) ∧
    (∃ i, ∀ p ∈ A i, a.1 * p.1 + a.2 * p.2 < b) ∧
    (∃ j, ∀ p ∈ A j, b < a.1 * p.1 + a.2 * p.2)

/-- The covering factor of the family of positive homothets `xi i + tau i • K`: the least
ratio `s > 0` of a homothet `eta + s • K` containing the union, divided by the sum of the
ratios `tau i`. -/
noncomputable def coveringFactor {n : ℕ} (K : Set (ℝ × ℝ)) (ξ : Fin n → ℝ × ℝ)
    (τ : Fin n → ℝ) : ℝ :=
  sInf {s : ℝ | 0 < s ∧ ∃ η : ℝ × ℝ, (⋃ i, ξ i +ᵥ τ i • K) ⊆ η +ᵥ s • K} / ∑ i, τ i

/-- The sharp three-member bound of Bezdek and Langi, `2/3 + 2/(3 sqrt 3)`. -/
noncomputable def threeMemberBound : ℝ := 2 / 3 + 2 / (3 * Real.sqrt 3)

/-- There is a finite non-separable family of positive homothets of a triangle whose covering
factor strictly exceeds `2/3 + 2/(3 sqrt 3)`. -/
theorem main :
    ∃ (n : ℕ) (ξ : Fin n → ℝ × ℝ) (τ : Fin n → ℝ), (∀ i, 0 < τ i) ∧
      IsNonSeparable (fun i => ξ i +ᵥ τ i • triangle) ∧
      threeMemberBound < coveringFactor triangle ξ τ := by
  sorry

end OMA.S_arxiv_2609_06558
