import Mathlib

/-!
# Approximate versions of Segre's Theorem

Source: https://mathoverflow.net/questions/439233
Credit: @zarnab222-dev

In the projective plane over a finite field of odd prime characteristic p, a set of points is
an arc if any line meets it in at most two points; the source remarks: it isn't hard to see an
arc has size at most p+1. This states the case p = 3: every arc of PG(2,3) has at most 4 points.
Conventions: a point (and likewise a line) of PG(2,3) is represented by its unique normalized
coordinate vector in (ZMod 3)^3, the nonzero vector whose first nonzero coordinate is 1; the
point v lies on the line w when v 0 * w 0 + v 1 * w 1 + v 2 * w 2 = 0.
-/

namespace OMA.S_mo_439233

/-- Normalized nonzero vectors: the first nonzero coordinate equals 1. -/
def Normalized (v : Fin 3 → ZMod 3) : Prop :=
  v 0 = 1 ∨ (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1)

instance (v : Fin 3 → ZMod 3) : Decidable (Normalized v) := by
  unfold Normalized; infer_instance

/-- The 13 points of PG(2,3), as normalized vectors. -/
def points : Finset (Fin 3 → ZMod 3) := Finset.univ.filter Normalized

/-- Incidence of the point `v` and the line `w`. -/
def OnLine (v w : Fin 3 → ZMod 3) : Prop := v 0 * w 0 + v 1 * w 1 + v 2 * w 2 = 0

instance (v w : Fin 3 → ZMod 3) : Decidable (OnLine v w) := by
  unfold OnLine; infer_instance

/-- An arc: a set of points meeting every line in at most two points. -/
def IsArc (A : Finset (Fin 3 → ZMod 3)) : Prop :=
  A ⊆ points ∧ ∀ w ∈ points, (A.filter (fun v => OnLine v w)).card ≤ 2

theorem main : ∀ A : Finset (Fin 3 → ZMod 3), IsArc A → A.card ≤ 4 := by
  sorry

end OMA.S_mo_439233
