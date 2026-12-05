import Mathlib

/-! Uniform edge recognition for perfect matchings, asked by David Feldman
on MathOverflow 78411 (CC BY-SA). Positive common degree expresses the
intended promise that a perfect matching exists. Formalization by @ihor-sokoliuk. -/

namespace OMA.S_mo_78411

abbrev Vertex (i : ℕ) := Fin i → Bool

abbrev Query := (i : ℕ) × Vertex i × Vertex i

/-- Concatenating two equal-length strings encodes the ordered pair uniquely.
The input to the single uniform machine has length 2i. -/
def encode (q : Query) : List Bool :=
  List.ofFn q.2.1 ++ List.ofFn q.2.2

def polytime (test : Query → Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime encode (fun b : Bool => [b]) test)

def regular (E : Query → Bool) : Prop :=
  ∀ i, ∃ d : ℕ, 0 < d ∧
    (∀ r : Vertex i, (Finset.univ.filter fun b => E ⟨i, r, b⟩ = true).card = d) ∧
    (∀ b : Vertex i, (Finset.univ.filter fun r => E ⟨i, r, b⟩ = true).card = d)

def perfect (E M : Query → Bool) : Prop :=
  (∀ q, M q = true → E q = true) ∧
    (∀ i (r : Vertex i), ∃! b : Vertex i, M ⟨i, r, b⟩ = true) ∧
    (∀ i (b : Vertex i), ∃! r : Vertex i, M ⟨i, r, b⟩ = true)

theorem main : ∀ E : Query → Bool, polytime E → regular E →
    ∃ M : Query → Bool, polytime M ∧ perfect E M := by
  sorry

end OMA.S_mo_78411
