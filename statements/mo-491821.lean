import Mathlib

/-! # Levi-connection of special orthogonal as a symmetric space
https://mathoverflow.net/questions/491821 -/
namespace OMA.S_mo_491821
open Matrix
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def skew {n : ℕ} (A : Mat n) : Prop := A.transpose = -A
noncomputable def metric {n : ℕ} (A B : Mat n) : ℝ := (1/2) * (A * B.transpose).trace
def comm {n : ℕ} (A B : Mat n) : Mat n := A * B - B * A
def field {n : ℕ} (P : Mat n × Mat n) (Q : Mat n) : Mat n := P.1 * Q - Q * P.2
def anti {n : ℕ} (A : Mat n) : Mat n × Mat n := (A,-A)
def pairBracket {n : ℕ} (P Q : Mat n × Mat n) : Mat n × Mat n :=
  (comm P.1 Q.1, comm P.2 Q.2)
noncomputable def project {n : ℕ} (P : Mat n × Mat n) : Mat n × Mat n :=
  anti ((1/2 : ℝ) • (P.1 - P.2))
noncomputable def tangentProj {n : ℕ} (X : Mat n) : Mat n := (1/2 : ℝ) • (X - X.transpose)
/-- At the quotient origin the anti-diagonal generator has velocity `2A`.
The homogeneous connection coefficient vanishes; equivalently the ambient
velocity derivative of the anti-diagonal field has zero tangent projection.
On left-invariant fields the same Levi-Civita connection is specified by
Koszul's identity and has coefficient `½[A,B]`. -/
theorem main : ∀ (n : ℕ) (A B : Mat n), skew A → skew B →
    field (anti A) 1 = (2 : ℝ) • A ∧
    project (pairBracket (anti A) (anti B)) = 0 ∧
    tangentProj (field (anti B) (field (anti A) 1)) = 0 ∧
    ∀ D : Mat n, (skew D ∧
      (∀ C : Mat n, skew C → 2 * metric D C =
        metric (comm A B) C - metric (comm B C) A + metric (comm C A) B)) ↔
      D = (1/2 : ℝ) • comm A B := by sorry
end OMA.S_mo_491821
