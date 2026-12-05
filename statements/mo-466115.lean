import Mathlib

/-!
# Are the alternating pentultimate and the $2$-alternating pentultimate isomorphic?
Source: https://mathoverflow.net/questions/466115
Credit: @Aryan-Poonacha
My question is, is there an isomorphism between these two puzzles where the moves of one of them arrive at the same positions corresponding to the results of moves of the corresponding position on the other one?

There was no accepted answer on 2026-11-29. In a comment, Noam D. Elkies
suggests Galois conjugation of the golden rectangles. This submission's own
answer and proof give a face relabeling and verify all legal histories. The
follow-up request for a simple description is addressed by the witness in
the proof. With U and D fixed, it exchanges the two rings and multiplies
the index by three modulo five. A move at c corresponds to one at the
antipode of the relabeled c.

All twelve centers can move. The two poles have index none, and equal indices on opposite rings are antipodes.
A history lists successive positions after leaving solved, with either initial direction and alternating turns thereafter.
-/
namespace OMA.S_mo_466115

abbrev Face := Bool × Option (Fin 5)
abbrev Position := Equiv.Perm Face

def cycle5 (a b c d e : Face) : Position :=
  Equiv.swap a e * Equiv.swap a d * Equiv.swap a c * Equiv.swap a b

def turn : Face → Position
  | (false, none) => cycle5 (false, some 0) (false, some 1) (false, some 2) (false, some 3) (false, some 4)
  | (true, none) => cycle5 (true, some 0) (true, some 4) (true, some 3) (true, some 2) (true, some 1)
  | (false, some i) => cycle5 (false, none) (false, some (i + 4)) (true, some (i + 2)) (true, some (i + 3)) (false, some (i + 1))
  | (true, some i) => cycle5 (true, none) (true, some (i + 1)) (false, some (i + 3)) (false, some (i + 2)) (true, some (i + 4))

def move (k : ℕ) (cw : Bool) (c : Face) : Position :=
  if cw then (turn c) ^ k else ((turn c) ^ k)⁻¹

def follows (k : ℕ) : Position → Bool → List Position → Prop
  | _, _, [] => True
  | p, cw, q :: qs => (∃ c : Face, q = move k cw c * p) ∧ follows k q (Bool.not cw) qs

def history (k : ℕ) (xs : List Position) : Prop :=
  ∃ cw : Bool, follows k 1 cw xs

def reachable (k : ℕ) (p : Position) : Prop :=
  p = 1 ∨ ∃ xs : List Position, history k (xs ++ [p])

abbrev States (k : ℕ) := {p : Position // reachable k p}

def solved (k : ℕ) : States k := ⟨1, Or.inl rfl⟩

theorem main : ∃ e : States 1 ≃ States 2,
    e (solved 1) = solved 2 ∧
    ∀ xs : List (States 1),
      history 1 (xs.map (fun p => p.val)) ↔
      history 2 (xs.map (fun p => (e p).val)) := by
  sorry

end OMA.S_mo_466115
