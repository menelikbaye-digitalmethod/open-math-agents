import Mathlib

open Matrix

namespace OMA.S_mo_181255

/-- A coordinate subspace specified by the allowed matrix entries. -/
abbrev PatternMatrices (K : Type) {n : ℕ} (E : Finset (Fin n × Fin n)) :=
  (j : Fin n) → {i : Fin n // (i, j) ∈ E} → K

/-- Fill with zeros outside the allowed coordinates. -/
def toMatrix {K : Type} [Zero K] {n : ℕ} {E : Finset (Fin n × Fin n)}
    (A : PatternMatrices K E) : Matrix (Fin n) (Fin n) K :=
  fun i j => if h : (i, j) ∈ E then A j ⟨i, h⟩ else 0

/-- The weight sum in the question. The rank of the concatenation
is the dimension of the sum of the two column spaces. -/
noncomputable def score (K : Type) [Field K] [Fintype K] {n : ℕ}
    (E : Finset (Fin n × Fin n)) : ℚ :=
  ∑ A : PatternMatrices K E, ∑ B : PatternMatrices K E,
    1 / (Fintype.card K : ℚ) ^ (Matrix.fromCols (toMatrix A) (toMatrix B)).rank

/-- Columns incident with a row where v is nonzero. -/
noncomputable def neighbors {K : Type} [Zero K] {n : ℕ}
    (E : Finset (Fin n × Fin n)) (v : Fin n → K) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => ∃ i, (i, j) ∈ E ∧ v i ≠ 0)

/-- The bipartite neighborhood of a row set. -/
def rowNeighbors {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter (fun j => ∃ i ∈ S, (i, j) ∈ E)

/-- The support sum depends only on the allowed entries and the field size. -/
def patternSum {n : ℕ} (q : ℕ) (E : Finset (Fin n × Fin n)) : ℚ :=
  ∑ S : Finset (Fin n), ((q : ℚ) - 1) ^ S.card / (q : ℚ) ^ (2 * (rowNeighbors E S).card)

/-- Exchange rows and columns of the allowed-entry pattern. -/
def transposePattern {n : ℕ} (E : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  E.map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding

/-- All entries are allowed except the rectangle (R 	imes C). -/
def missingRect {n : ℕ} (R C : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun x => x.1 ∉ R ∨ x.2 ∉ C)

/-- An exact incidence criterion, with an explicit comparison when the
forbidden entries form a nonempty rectangle. -/
theorem main : ∀ (K : Type) [Field K] [Fintype K] (n : ℕ),
    (∀ E : Finset (Fin n × Fin n),
      score K E = (Fintype.card K : ℚ) ^ (2 * E.card) / (Fintype.card K : ℚ) ^ n *
        patternSum (Fintype.card K) E ∧
      (score K (transposePattern E) ≤ score K E ↔
        patternSum (Fintype.card K) (transposePattern E) ≤ patternSum (Fintype.card K) E)) ∧
    (∀ R C : Finset (Fin n), R.Nonempty → C.Nonempty →
      (score K (transposePattern (missingRect R C)) ≤ score K (missingRect R C) ↔
        R.card ≤ C.card)) := by
  sorry

end OMA.S_mo_181255
