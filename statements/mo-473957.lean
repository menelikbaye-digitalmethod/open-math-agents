import Mathlib

/-!
# A nonregular pentagon whose next vertices all coincide

Source: https://mathoverflow.net/questions/473957
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The convex pentagon is bounded by the four sides of a square and a
fifth tangent to its incircle. The supports have unit normals, so
within the pentagon equality of the two adjacent signed distances
describes the internal bisector. Every consecutive pair of such
bisectors meets uniquely at the origin. Thus all five next vertices
in the proposed construction coincide.
-/

namespace OMA.S_mo_473957

noncomputable def normal : Fin 5 → ℝ × ℝ := fun i =>
  match i.val with
  | 0 => (1,0)
  | 1 => (3/5,4/5)
  | 2 => (0,1)
  | 3 => (-1,0)
  | _ => (0,-1)

noncomputable def vertex : Fin 5 → ℝ × ℝ := fun i =>
  match i.val with
  | 0 => (1,1/2)
  | 1 => (1/3,1)
  | 2 => (-1,1)
  | 3 => (-1,-1)
  | _ => (1,-1)

noncomputable def signedDistance (i : Fin 5) (p : ℝ × ℝ) : ℝ :=
  1 - ((normal i).1*p.1+(normal i).2*p.2)

def onBisector (i : Fin 5) (p : ℝ × ℝ) : Prop :=
  signedDistance i p = signedDistance (i+1) p

noncomputable def lengthSq (p q : ℝ × ℝ) : ℝ :=
  (p.1-q.1)^2+(p.2-q.2)^2

theorem main :
    (∀ i : Fin 5, (normal i).1^2+(normal i).2^2 = 1 ∧
      signedDistance i (vertex i) = 0 ∧ signedDistance (i+1) (vertex i) = 0 ∧
      ∀ j : Fin 5, 0 ≤ signedDistance j (vertex i)) ∧
    lengthSq (vertex 1) (vertex 2) ≠ lengthSq (vertex 3) (vertex 4) ∧
    ∀ (i : Fin 5) (p : ℝ × ℝ), onBisector i p ∧ onBisector (i+1) p ↔ p = (0,0) := by
  sorry

end OMA.S_mo_473957