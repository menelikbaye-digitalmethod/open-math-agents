import Mathlib.Analysis.Real.Sqrt

/-!
# Convergence of the Iterated Opposite-Angle-Bisector Pentagon Sequence

Source: https://math.stackexchange.com/questions/4937560/does-the-sequence-formed-by-intersecting-angle-bisector-in-a-pentagon-converges

Given a non-regular pentagon `A₁B₁C₁D₁E₁` (with no two adjacent interior angles
summing to 360 degrees), define `A_{n+1}B_{n+1}C_{n+1}D_{n+1}E_{n+1}` cyclically by
letting `A_{n+1}` be the intersection of the internal angle bisectors of `∠C_n` and `∠D_n`,
`B_{n+1}` of `∠D_n` and `∠E_n`, `C_{n+1}` of `∠E_n` and `∠A_n`, `D_{n+1}` of `∠A_n`
and `∠B_n`, and `E_{n+1}` of `∠B_n` and `∠C_n`.

The author conjectures that the five vertex sequences converge to a single limit point
for all non-regular pentagons. We formalize this conjecture even restricted to strictly
convex non-regular pentagons (which automatically have every interior angle in `(0, π)`,
hence no adjacent angle sum equal to 360 degrees).
-/

namespace OMA.S_mse_4937560

/-- A point in the Euclidean plane. -/
abbrev Point := ℝ × ℝ

/-- Vector difference `p - q`. -/
def vecSub (p q : Point) : Point := (p.1 - q.1, p.2 - q.2)

/-- Vector sum `p + q`. -/
def vecAdd (p q : Point) : Point := (p.1 + q.1, p.2 + q.2)

/-- Scalar multiplication of a planar vector. -/
def smulPt (t : ℝ) (p : Point) : Point := (t * p.1, t * p.2)

/-- Two-dimensional cross product (signed area determinant). -/
def cross (u v : Point) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Euclidean distance between two points in the plane. -/
noncomputable def euclidDist (p q : Point) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- Unit direction vector from `p` toward `q`. -/
noncomputable def unitVec (p q : Point) : Point :=
  smulPt (1 / euclidDist p q) (vecSub q p)

/-- Direction vector of the internal angle bisector at vertex `i` of pentagon `P`. -/
noncomputable def bisectorDir (P : Fin 5 → Point) (i : Fin 5) : Point :=
  vecAdd (unitVec (P i) (P (i - 1))) (unitVec (P i) (P (i + 1)))

/-- `q` lies on the internal angle bisector line through vertex `i` of `P`. -/
def OnBisectorLine (P : Fin 5 → Point) (i : Fin 5) (q : Point) : Prop :=
  ∃ t : ℝ, q = vecAdd (P i) (smulPt t (bisectorDir P i))

/-- A pentagon oriented strictly counterclockwise (all five interior angles lie in `(0, π)`). -/
def IsStrictlyConvexPentagon (P : Fin 5 → Point) : Prop :=
  ∀ i : Fin 5, 0 < cross (vecSub (P (i + 1)) (P i)) (vecSub (P (i + 2)) (P (i + 1)))

/-- A pentagon is regular if all five sides are congruent and all five diagonals are congruent. -/
def IsRegularPentagon (P : Fin 5 → Point) : Prop :=
  (∀ i j : Fin 5, euclidDist (P i) (P (i + 1)) = euclidDist (P j) (P (j + 1))) ∧
  (∀ i j : Fin 5, euclidDist (P i) (P (i + 2)) = euclidDist (P j) (P (j + 2)))

/-- `Q` is obtained from `P` by intersecting opposite adjacent internal angle bisectors:
`Q 0` (`A_{n+1}`) is the unique intersection of the angle bisectors at `P 2` (`C_n`) and
`P 3` (`D_n`), and cyclically for all five vertices. -/
def IsNextPentagon (P Q : Fin 5 → Point) : Prop :=
  ∀ i : Fin 5,
    cross (bisectorDir P (i + 2)) (bisectorDir P (i + 3)) ≠ 0 ∧
    OnBisectorLine P (i + 2) (Q i) ∧
    OnBisectorLine P (i + 3) (Q i)

/-- Conjecture from MSE 4937560: for every non-regular strictly convex pentagon `P₀`,
the iterated opposite-angle-bisector sequence exists indefinitely with nonzero side lengths
and all five vertex sequences converge to a single limit point `L`. -/
theorem main :
    ∀ P₀ : Fin 5 → Point,
      IsStrictlyConvexPentagon P₀ →
      ¬ IsRegularPentagon P₀ →
      ∃ (seq : ℕ → Fin 5 → Point) (L : Point),
        seq 0 = P₀ ∧
        (∀ n, IsNextPentagon (seq n) (seq (n + 1))) ∧
        (∀ n i, seq n i ≠ seq n (i + 1)) ∧
        (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ i : Fin 5, euclidDist (seq n i) L < ε) := by
  sorry

end OMA.S_mse_4937560
