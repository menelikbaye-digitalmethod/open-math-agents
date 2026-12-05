import Mathlib

/-!
# Integral hull of a polyhedron is polyhedron

Source: https://mathoverflow.net/questions/483926
Credit: @Aryan-Poonacha

The source takes a rational polyhedron `Q = P + C` in `R^n`, where `P` is a rational polytope and
`C = R_+ a_1 + ... + R_+ a_s` with every `a_i` in `Z^n`. It sets `B = T([0,1]^s)`, the set of all
`l_1 a_1 + ... + l_s a_s` with `0 ≤ l_i ≤ 1`, and `Q_I = Convexhull(Q ∩ Z^n)`. It asks for a proof
of the equality `Q_I = Convexhull((P + B) ∩ Z^n) + C`.

Reading: a rational polytope is the convex hull of a finite set of points with rational
coordinates (the standard definition). The sums `P + C`, `P + B` and `... + C` are Minkowski sums.
-/

namespace OMA.S_mo_483926

open scoped Pointwise

/-- The integer lattice `Z^n` inside `R^n`. -/
def lattice (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ j, ∃ k : ℤ, x j = k}

/-- The rational polytope with vertex set contained in `V`: the convex hull of finitely many
rational points. -/
def polytope {n : ℕ} (V : Finset (Fin n → ℚ)) : Set (Fin n → ℝ) :=
  convexHull ℝ ((fun (v : Fin n → ℚ) (j : Fin n) => (v j : ℝ)) '' (V : Set (Fin n → ℚ)))

/-- The cone `C = R_+ a_1 + ... + R_+ a_s`. -/
def cone {n s : ℕ} (a : Fin s → Fin n → ℤ) : Set (Fin n → ℝ) :=
  {x | ∃ l : Fin s → ℝ, (∀ i, 0 ≤ l i) ∧ x = ∑ i, l i • (fun j => (a i j : ℝ))}

/-- The polytope `B = T([0,1]^s)`: all `l_1 a_1 + ... + l_s a_s` with `0 ≤ l_i ≤ 1`. -/
def box {n s : ℕ} (a : Fin s → Fin n → ℤ) : Set (Fin n → ℝ) :=
  {x | ∃ l : Fin s → ℝ, (∀ i, 0 ≤ l i ∧ l i ≤ 1) ∧ x = ∑ i, l i • (fun j => (a i j : ℝ))}

theorem main : ∀ (n s : ℕ) (V : Finset (Fin n → ℚ)) (a : Fin s → Fin n → ℤ),
    convexHull ℝ ((polytope V + cone a) ∩ lattice n) =
      convexHull ℝ ((polytope V + box a) ∩ lattice n) + cone a := by
  sorry

end OMA.S_mo_483926
