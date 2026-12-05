import Mathlib

/-!
# Counting fractals modulo shared complements

Source: https://mathoverflow.net/questions/447391

The two covering-dimension tests are stated in their equivalent planar form.
A subset of the plane has covering dimension two precisely when its interior is nonempty
(Engelking, *Dimension Theory*, 1978, Theorems 1.7.7 and 1.8.10).
-/

namespace OMA.S_mo_447391

open Set
open scoped NNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Family := Set (Plane → Plane)

/-- One step of an iterated function system. -/
def stage (F : Family) (A : Set Plane) : Set Plane :=
  {y | ∃ f ∈ F, ∃ x ∈ A, f x = y}

def FiniteIFS (F : Family) : Prop :=
  F.Finite ∧ ∀ f ∈ F, ∃ K : ℝ≥0, ContractingWith K f

/-- A non-singleton compact invariant set for a finite family of strict contractions.
The invariant set of a nonempty finite IFS is unique among nonempty compact sets. -/
def Attractor (A : Set Plane) : Prop :=
  IsCompact A ∧ A.Nontrivial ∧ ∃ F : Family, FiniteIFS F ∧ stage F A = A

/-- Stagewise complementarity in the Euclidean plane. -/
def Complement (A B : Set Plane) : Prop :=
  ∃ F G : Family, FiniteIFS F ∧ FiniteIFS G ∧ stage F A = A ∧ stage G B = B ∧
    ∃ X : Set Plane, IsCompact X ∧ (interior X).Nonempty ∧
      stage F X ∪ stage G X = X ∧ interior (stage F X ∩ stage G X) = ∅

abbrev Fractal := {A : Set Plane // Attractor A}

/-- A chain with a specified number of complement edges. -/
inductive Chain (A : Fractal) : ℕ → Fractal → Prop
  | start : Chain A 0 A
  | step {n : ℕ} {B C : Fractal} :
    Chain A n B → Complement B.val C.val → Chain A (n+1) C

/-- Evenly many vertices, as in the displayed definition in the question. -/
def Plementary (A B : Fractal) : Prop := ∃ k : ℕ, Chain A (2*k+1) B

/-- Every equivalence class is the whole space. Every pair has chains with either
of the two parities that the original wording can suggest. -/
theorem main :
    range (fun A : Fractal => {B : Fractal | Plementary A B}) = {univ} ∧
      ∀ A B : Fractal, Chain A 2 B ∧ Chain A 3 B := by
  sorry

end OMA.S_mo_447391
