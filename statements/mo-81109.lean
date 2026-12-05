import Mathlib

/-!
# Non-coherent triangulations of a lattice polygon

Source: https://mathoverflow.net/questions/81109
Credit: @romechenko

A coherent triangulation comes from lower affine supports of lifted
points. Equivalently, the cones over its triangles admit a strictly
convex piecewise linear support function, as used in the toric
projectivity criterion. The six-point example gives a triangulation
without such a support function. Its three cyclic affine dependencies
force strict inequalities on the heights whose sum is zero.
-/

open scoped BigOperators

namespace OMA.S_mo_81109

abbrev Point := ℝ × ℝ
abbrev HomogeneousPoint := Fin 3 → ℝ

def face {n : ℕ} (A : Fin n → Point) (S : Finset (Fin n)) : Set Point :=
  convexHull ℝ (A '' (S : Set (Fin n)))

def Triangulates {n : ℕ} (A : Fin n → Point) (T : Finset (Finset (Fin n))) : Prop :=
  Function.Injective A ∧ (∀ i, ∃ S ∈ T, i ∈ S) ∧
  (∀ S ∈ T, S.card = 3 ∧ AffineIndependent ℝ (fun i : S => A i)) ∧
  (⋃ S ∈ T, face A S) = convexHull ℝ (Set.range A) ∧
  ∀ S ∈ T, ∀ U ∈ T, face A S ∩ face A U = face A (S ∩ U)

def ray (a : Point) : HomogeneousPoint := ![a.1, a.2, 1]

def Coherent {n : ℕ} (A : Fin n → Point) (T : Finset (Finset (Fin n))) : Prop :=
  ∃ h : Fin n → ℝ, ∀ S ∈ T, ∃ l : HomogeneousPoint →ₗ[ℝ] ℝ,
    (∀ i ∈ S, l (ray (A i)) = h i) ∧
    (∀ i ∉ S, l (ray (A i)) < h i)

def cone {n : ℕ} (A : Fin n → Point) (S : Finset (Fin n)) : Set HomogeneousPoint :=
  {v | ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ v = ∑ i ∈ S, c i • ray (A i)}

def HasConvexSupport {n : ℕ} (A : Fin n → Point) (T : Finset (Finset (Fin n))) : Prop :=
  ∃ h : HomogeneousPoint → ℝ, ConvexOn ℝ (cone A Finset.univ) h ∧
    ∀ S ∈ T, ∃ l : HomogeneousPoint →ₗ[ℝ] ℝ,
      (∀ v ∈ cone A S, h v = l v) ∧
      ∀ i ∉ S, l (ray (A i)) < h (ray (A i))

def points : Fin 6 → Point :=
  ![(4, 0), (0, 4), (0, 0), (2, 1), (1, 2), (1, 1)]

def triangles : Finset (Finset (Fin 6)) :=
  {{0, 1, 4}, {0, 2, 3}, {0, 3, 4}, {1, 2, 5}, {1, 4, 5}, {2, 3, 5}, {3, 4, 5}}

theorem main :
    (∀ (n : ℕ) (A : Fin n → Point) (T : Finset (Finset (Fin n))),
      Triangulates A T → (Coherent A T ↔ HasConvexSupport A T)) ∧
    Triangulates points triangles ∧ ¬ Coherent points triangles := by
  sorry

end OMA.S_mo_81109
