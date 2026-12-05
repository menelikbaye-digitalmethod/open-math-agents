import Mathlib

/-! Source: https://mathoverflow.net/questions/368779 -/

namespace OMA.S_mo_368779

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

def Path {n : ℕ} (E : Edges n) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (fun a b => (a, b) ∈ E)

def Feasible {n : ℕ} (A B : Finset (Fin n)) (N : ℕ) (E : Edges n) : Prop :=
  E.card = N ∧ (∀ a ∈ A, ∃ b ∈ B, Path E a b) ∧
    ∀ b ∈ B, ∀ a ∈ A, ¬ Path E b a

noncomputable def interactions {n : ℕ} (E : Edges n) : ℕ :=
  {p : Fin n × Fin n | Path E p.1 p.2}.ncard

/-- Enumerate the subsets of the available vertices and test all
successor-closed subsets that contain the starting vertex. -/
def reach {n : ℕ} (E : Edges n) (a b : Fin n) : Bool :=
  ((List.finRange n).sublists.map List.toFinset).all fun S =>
    decide ((a ∈ S ∧ ∀ x y : Fin n, x ∈ S → (x, y) ∈ E → y ∈ S) → b ∈ S)

def candidates {n : ℕ} (A B : Finset (Fin n)) (N : ℕ) : List (Edges n) :=
  (((List.finRange n).product (List.finRange n)).sublists.map List.toFinset).filter fun E =>
    decide (E.card = N ∧ (∀ a ∈ A, ∃ b ∈ B, reach E a b = true) ∧
      ∀ b ∈ B, ∀ a ∈ A, reach E b a = false)

def score {n : ℕ} (E : Edges n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => reach E p.1 p.2 = true).card

def best {n : ℕ} (A B : Finset (Fin n)) (N : ℕ) : Option (Edges n) :=
  (candidates A B N).argmax score

/-- With all allowed extra vertices included in Fin n, the search returns
an optimal graph when the constraints are feasible and reports when they
are infeasible. Paths of length zero count toward reachability. -/
theorem main : ∀ (n N : ℕ) (A B : Finset (Fin n)), A.Nonempty → B.Nonempty →
    A.card = B.card → n ≤ N →
    ((best A B N = none ↔ ¬ ∃ E, Feasible A B N E) ∧
      ∀ E ∈ best A B N, Feasible A B N E ∧
        ∀ F, Feasible A B N F → interactions F ≤ interactions E) := by sorry

end OMA.S_mo_368779
