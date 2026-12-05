import Mathlib

/-!
# Seven collinear points on a circumconic construction

MathOverflow 234514, https://mathoverflow.net/questions/234514.

Use affine barycentric coordinates in the triangle ABC. Its vertices are
the coordinate unit vectors, and a nondegenerate circumconic has equation
u yz + v zx + w xy = 0 with all three coefficients nonzero. Each side construction
encodes the second intersection A', the transversal intersection A₀
and the directed-ratio construction of D'ₐ. The nonzero and ray
conditions express that the specified intersections and ratios exist.
For example, take u = v = w = 1, P = (1/3, 1/3, 1/3), and
D = (-2/7, 3/7, 6/7). The three second-intersection parameters are all 2.
-/

namespace OMA.S_mo_234514

abbrev Point := Fin 3 → ℝ

def vertex (i : Fin 3) : Point := fun j ↦ if i = j then 1 else 0

def second (P : Point) (i : Fin 3) (a : ℝ) : Point :=
  fun j ↦ vertex i j + a * (P j - vertex i j)

def sideIntersection (D X : Point) (t : ℝ) : Point :=
  fun j ↦ (1 - t) * D j + t * X j

/-- The parameters locate A', A₀, Pₐ, Dₐ, and D'ₐ, respectively. -/
structure SideConstruction (P D : Point) (i : Fin 3) where
  a : ℝ
  t : ℝ
  l : ℝ
  d : ℝ
  e : ℝ
  a_ne : a ≠ 0
  a_ne_one : a ≠ 1
  slope_ne : P i - 1 ≠ 0
  l_ne : l ≠ 0
  ray : 0 < d * e
  pa : second P i a i + l * (P i - 1) = 0
  da : D i + d * (P i - 1) = 0
  a0 : sideIntersection D (second P i a) t i = 0
  transversal : D i ≠ second P i a i
  ratio : d * (1 - a) = e * l

def SideConstruction.shifted {P D : Point} {i : Fin 3} (W : SideConstruction P D i) : Point :=
  fun j ↦ D j + W.e * (P j - vertex i j)

def det (i j k : Fin 3) (P M N : Point) : ℝ :=
  P i * (M j * N k - M k * N j) -
    P j * (M i * N k - M k * N i) + P k * (M i * N j - M j * N i)

def quad (i j k : Fin 3) (u v w : ℝ) (X : Point) : ℝ :=
  u * X j * X k + v * X i * X k + w * X i * X j

theorem main :
    ∀ (P D : Point) (u v w : ℝ),
      P 0 + P 1 + P 2 = 1 → D 0 + D 1 + D 2 = 1 →
      u ≠ 0 → v ≠ 0 → w ≠ 0 → quad 0 1 2 u v w D = 0 →
      ∀ (W : ∀ i, SideConstruction P D i),
        (∀ i, quad 0 1 2 u v w (second P i (W i).a) = 0) →
        let constructed := fun X : Point ↦ X = P ∨
          ∃ i, X = sideIntersection D (second P i (W i).a) (W i).t ∨ X = (W i).shifted
        ∀ M N, constructed M → constructed N → det 0 1 2 P M N = 0 := by
  sorry

end OMA.S_mo_234514
