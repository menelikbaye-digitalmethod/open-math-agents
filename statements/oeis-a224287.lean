import Mathlib

/-!
# A224287: multiplicity-free Stanley symmetric functions

Sources: https://oeis.org/A224287 and Conjecture 3 of Billey and Pawlowski,
https://arxiv.org/abs/1304.7870.

We use the Edelman–Greene description from the paper: the Schur coefficient of a
partition counts semistandard tableaux of the transposed shape whose column word
is a reduced word for the permutation. Thus multiplicity-freeness is equivalent
to having at most one such tableau of each shape. The conjecture says that
testing patterns of size at most eleven characterizes multiplicity-freeness.
-/

namespace OMA.S_oeis_a224287

/-- The number of inversions is the length of a reduced word. -/
def inversionCount {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1).card

/-- The one-based simple transposition `sᵢ` on positions `i` and `i + 1`. -/
def simpleTransposition (n i : ℕ) : Equiv.Perm (Fin n) :=
  if h : 0 < i ∧ i < n then
    Equiv.swap ⟨i - 1, by omega⟩ ⟨i, h.2⟩
  else 1

/-- Read up each column, starting with the leftmost column. The number of cells
bounds the number of columns, and columns past the width are empty. -/
def columnWord {D : YoungDiagram} (T : SemistandardYoungTableau D) : List ℕ :=
  (List.range D.card).flatMap fun j =>
    (List.range (D.colLen j)).reverse.map fun i => T i j

/-- The semistandard tableaux whose column words are reduced words for `w`. -/
def IsEdelmanGreene {n : ℕ} (w : Equiv.Perm (Fin n)) {D : YoungDiagram}
    (T : SemistandardYoungTableau D) : Prop :=
  let word := columnWord T
  word.length = inversionCount w ∧
    (∀ i ∈ word, 0 < i ∧ i < n) ∧
    (word.map (simpleTransposition n)).prod = w

def MultiplicityFree {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ D : YoungDiagram,
    Set.Subsingleton {T : SemistandardYoungTableau D | IsEdelmanGreene w T}

/-- Pattern containment via an increasing choice of positions and relative order. -/
def ContainsPattern {n k : ℕ} (w : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin k)) : Prop :=
  ∃ f : Fin k ↪o Fin n, ∀ i j, v i < v j ↔ w (f i) < w (f j)

theorem main : ∀ (n : ℕ) (w : Equiv.Perm (Fin n)),
    MultiplicityFree w ↔
      ∀ (k : ℕ), k ≤ 11 → ∀ v : Equiv.Perm (Fin k),
        ContainsPattern w v → MultiplicityFree v := by
  sorry

end OMA.S_oeis_a224287
