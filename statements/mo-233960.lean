import Mathlib

/-!
# Volume, mean, and second moments of a polytope

Source: https://mathoverflow.net/questions/233960
Credit: @romechenko

The region uses the box bounds from the opening inequalities. A finite
triangulation gives exact formulas for its volume and the moments of its
uniform measure. The formulas include mixed second moments, with the
coordinate squares given by the diagonal. Unit-box order polytopes also
encode the number of linear extensions in their exact volume.
-/

open MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_233960

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Vertices (d : ℕ) := Fin (d + 1) → Point d

def region {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (K : Fin m → ℝ) (a b : Point d) : Set (Point d) :=
  {x | (∀ j, a j ≤ x j ∧ x j ≤ b j) ∧
    ∀ i, (∑ j, A i j * x j) ≤ K i}

def simplex {d : ℕ} (v : Vertices d) : Set (Point d) :=
  convexHull ℝ (Set.range v)

noncomputable def simplexVolume {d : ℕ} (v : Vertices d) : ℝ :=
  |Matrix.det (fun i j : Fin d => v i.succ j - v 0 j)| / (d.factorial : ℝ)

def IsTriangulation {d n : ℕ} (P : Set (Point d)) (v : Fin n → Vertices d) : Prop :=
  P = (⋃ i, simplex (v i)) ∧
    ∀ i j, i ≠ j → volume (simplex (v i) ∩ simplex (v j)) = 0

noncomputable def coordinateSum {d : ℕ} (v : Vertices d) (j : Fin d) : ℝ :=
  ∑ i, v i j

noncomputable def linearExtensions {d : ℕ} (r : Fin d → Fin d → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : Equiv.Perm (Fin d) =>
    ∀ i j, r i j → e i ≤ e j).card

def orderRegion {d : ℕ} (r : Fin d → Fin d → Prop) : Set (Point d) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ i j, r i j → x i ≤ x j}

theorem main :
    (∀ (d m : ℕ) (hd : 0 < d) (hd : 0 < d)
      (A : Matrix (Fin m) (Fin d) ℝ) (K : Fin m → ℝ) (a b : Point d)
      (hP : (interior (region A K a b)).Nonempty),
      let P := region A K a b
      (∃ (n : ℕ) (v : Fin n → Vertices d), IsTriangulation P v) ∧
      ∀ (n : ℕ) (v : Fin n → Vertices d), IsTriangulation P v →
        let V := ∑ i, simplexVolume (v i)
        0 < V ∧ (volume P).toReal = V ∧
        (∀ j : Fin d,
          (∫ x in P, x j) / V =
            (∑ i, simplexVolume (v i) * coordinateSum (v i) j) /
              (V * ((d : ℝ) + 1))) ∧
        (∀ j k : Fin d,
          (∫ x in P, x j * x k) / V =
            (∑ i, simplexVolume (v i) *
              (coordinateSum (v i) j * coordinateSum (v i) k +
                ∑ l, v i l j * v i l k)) /
              (V * ((d : ℝ) + 1) * ((d : ℝ) + 2)))) ∧
    (∀ (d : ℕ) (r : Fin d → Fin d → Prop),
      (∀ i, r i i) →
      (∀ i j k, r i j → r j k → r i k) →
      (∀ i j, r i j → r j i → i = j) →
      (volume (orderRegion r)).toReal * (d.factorial : ℝ) =
        (linearExtensions r : ℝ)) := by
  sorry

end OMA.S_mo_233960
