import Mathlib

/-!
# Counting integral points in a rank-2 lattice

Source: https://mathoverflow.net/questions/370259
Credit: @xor2k

The question (MathOverflow 370259) reads:
  Let Lambda in Z^n, n >= 2 be a lattice of rank 2. It is well-known [...] that
  #{x in Lambda : x is primitive, ||x|| <= R} <<_n R^2/det(Lambda) + O(1).
  Recall that x in Z^n is primitive if it is not of the form r * y for y in Z^n and r in N, r >= 2.
  My question is a refinement where one bounds the components of x individually. Suppose that
  (with respect to the standard basis of R^n) the components of x = (x_1, ..., x_n)^T are bounded
  by |x_i| <= R_i. Can we expect a bound of the shape
  O_n((R_1 ... R_n)^{2/n}/det(Lambda) + O(1))?
  Interestingly enough, such a result is possible for ternary quadratic forms. I would be
  interested if the above holds for n = 3 for lattices.

What is stated: the proposed bound for n = 3, the case the asker singles out (it is weaker than
the bound for all n, so its failure refutes the general shape as well).

Reading choices:
* A rank-2 lattice Lambda in Z^3 is given by a basis: Lambda = span over Z of two Z-linearly
  independent vectors u, v of Z^3 (every rank-2 subgroup of Z^3 has such a basis).
* det(Lambda) is the covolume of Lambda in its real span, i.e. the square root of the Gram
  determinant |u|^2 |v|^2 - (u.v)^2.
* Primitive is taken literally from the post: x is not of the form r * y with y in Z^3 and r a
  natural number >= 2.
* The R_i are real numbers with R_i >= 1 (this only weakens the claim and excludes boxes that
  force a coordinate to vanish).
* O_3(X + O(1)) is read as: there is one constant C (independent of Lambda and of the R_i) such
  that the count is at most C * (X + 1).
-/

namespace OMA.S_mo_370259

/-- Primitive in the sense of the post: not of the form `r • y` with `r ≥ 2` a natural number. -/
def IsPrimitive (x : Fin 3 → ℤ) : Prop :=
  ¬ ∃ r : ℕ, 2 ≤ r ∧ ∃ y : Fin 3 → ℤ, x = (r : ℤ) • y

/-- The standard inner product on `ℤ^3`, as a real number. -/
def dot (u v : Fin 3 → ℤ) : ℝ := ∑ i, (u i : ℝ) * (v i : ℝ)

/-- The determinant (covolume) of the lattice spanned by `u` and `v`. -/
noncomputable def latDet (u v : Fin 3 → ℤ) : ℝ :=
  Real.sqrt (dot u u * dot v v - dot u v ^ 2)

/-- The number of primitive vectors of `span ℤ {u, v}` in the box `|x_i| ≤ R_i`. -/
noncomputable def count (u v : Fin 3 → ℤ) (R : Fin 3 → ℝ) : ℕ :=
  Set.ncard {x : Fin 3 → ℤ | x ∈ Submodule.span ℤ ({u, v} : Set (Fin 3 → ℤ)) ∧
    IsPrimitive x ∧ ∀ i, |(x i : ℝ)| ≤ R i}

theorem main : ∃ C : ℝ, ∀ u v : Fin 3 → ℤ, LinearIndependent ℤ ![u, v] →
    ∀ R : Fin 3 → ℝ, (∀ i, 1 ≤ R i) →
      (count u v R : ℝ) ≤ C * ((R 0 * R 1 * R 2) ^ ((2 : ℝ) / 3) / latDet u v + 1) := by
  sorry

end OMA.S_mo_370259
