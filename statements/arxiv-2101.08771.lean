import Mathlib

/-!
# Unimodular simplices are unimodularly equivalent

Source: https://arxiv.org/abs/2101.08771, Proposition 2.6 (Fiona Abney-McPeek, Sanket Biswas,
Senjuti Dutta, Yongyuan Huang, Deyuan Li and Nancy Xu, Ehrhart-Equivalence, Equidecomposability,
and Unimodular Equivalence of Integral Polytopes)

An integral n-simplex in ℝ^n is the convex hull of n + 1 affinely independent points of ℤ^n; it is
unimodular when its normalized volume is 1, that is, its Euclidean volume is 1 / n!. An
affine-unimodular transformation is a map x ↦ A x + b with A in GL_n(ℤ) and b in ℤ^n, and two
polytopes P, Q in ℝ^n are unimodularly equivalent when some such map sends P onto Q.
Proposition 2.6: any two unimodular n-simplices in ℝ^n are unimodularly equivalent.

Modelling notes. A simplex is given by its vertices s 0, ..., s n in ℤ^n. Its volume is
|det E| / n!, where the columns of the integer matrix E are the edge vectors s i - s 0
(1 ≤ i ≤ n), so the simplex is unimodular (in particular nondegenerate) exactly when
det E = ±1, i.e. det E is a unit of ℤ. GL_n(ℤ) is the set of integer matrices whose determinant is
a unit. The conclusion is the paper's: the affine-unimodular map carries the polytope S onto the
polytope T as subsets of ℝ^n. Only this proposition is formalized, not the paper's open questions
on Ehrhart-equivalence and equidecomposability.
-/

namespace OMA.S_arxiv_2101_08771

open Matrix

/-- The integer matrix whose columns are the edge vectors `s i - s 0`, `1 ≤ i ≤ n`, of the
simplex with vertices `s 0, ..., s n`. -/
def edgeMatrix {n : ℕ} (s : Fin (n + 1) → Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun r j => s j.succ r - s 0 r

/-- The integral simplex with vertices `s` is unimodular: normalized volume `|det E| = 1`. -/
def IsUnimodularSimplex {n : ℕ} (s : Fin (n + 1) → Fin n → ℤ) : Prop :=
  IsUnit (edgeMatrix s).det

/-- The polytope in `ℝ^n` spanned by the integer points `s 0, ..., s n`. -/
def polytope {n : ℕ} (s : Fin (n + 1) → Fin n → ℤ) : Set (Fin n → ℝ) :=
  convexHull ℝ (Set.range fun i => fun r => (s i r : ℝ))

/-- Unimodular equivalence of two subsets of `ℝ^n`: some map `x ↦ A x + b` with `A ∈ GL_n(ℤ)`
and `b ∈ ℤ^n` sends `P` onto `Q`. -/
def UnimodularlyEquivalent {n : ℕ} (P Q : Set (Fin n → ℝ)) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℤ, ∃ b : Fin n → ℤ, IsUnit A.det ∧
    (fun x : Fin n → ℝ => (A.map (Int.cast : ℤ → ℝ)) *ᵥ x + fun r => (b r : ℝ)) '' P = Q

theorem main : ∀ (n : ℕ) (s t : Fin (n + 1) → Fin n → ℤ),
    IsUnimodularSimplex s → IsUnimodularSimplex t →
    UnimodularlyEquivalent (polytope s) (polytope t) := by
  sorry

end OMA.S_arxiv_2101_08771
