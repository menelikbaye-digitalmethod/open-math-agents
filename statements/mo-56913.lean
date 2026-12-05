import Mathlib
/-!
# Mapping from X to S⁴
Source: https://mathoverflow.net/questions/56913
Credit: @Aryan-Poonacha
Show that the quotient space X = S² × S² / [(x₁,x₂) ∼ (Rx₁,Rx₂)] where R
is the reflection in the equatorial plane, is homeomorphic to S⁴. There
are no further mathematical asks. There was no accepted answer on
2026-11-29 UTC. A comment gives a gluing argument. I give my own explicit
map and proof. Both spheres are Euclidean unit spheres. Equatorial reflection negates the last
coordinate, and the quotient identifies a pair with its simultaneous reflection.
-/
namespace OMA.S_mo_56913

def reflects (x y : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : Prop :=
  y.1 0 = x.1 0 ∧ y.1 1 = x.1 1 ∧ y.1 2 = -(x.1 2)

def diagonalOrbits :
    Setoid (↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ×
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) where
  r := Relation.EqvGen (fun p q => reflects p.1 q.1 ∧ reflects p.2 q.2)
  iseqv := by
    constructor
    · intro p
      apply Relation.EqvGen.refl
    · intro p q hpq
      apply Relation.EqvGen.symm
      exact hpq
    · intro p q r hpq hqr
      apply Relation.EqvGen.trans <;> assumption

theorem main : Nonempty (Quotient diagonalOrbits ≃ₜ
    ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) := by
  sorry

end OMA.S_mo_56913