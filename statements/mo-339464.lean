import Mathlib

/-!
# Counting graph classes by the linear chromatic coefficient

Source: https://mathoverflow.net/questions/339464
Credit: @romechenko

Inclusion-exclusion on the edge set computes the chromatic polynomial:
a spanning subgraph with `k` components contributes `(-1)^|E| · X^k`.
Taking the image of the linear coefficient over labeled edge sets also
counts the classes on isomorphism types, since the coefficient is
isomorphism invariant. The counts below include disconnected graphs.
For orders two through seven these add the single value zero to the
connected-graph counts reported in the question.
-/

namespace OMA.S_mo_339464

open Polynomial

def possibleEdges (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.1 < e.2

def graph {n : ℕ} (E : Finset (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i, j) ∈ E ∨ (j, i) ∈ E)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

noncomputable def chromaticPolynomial {n : ℕ} (E : Finset (Fin n × Fin n)) :
    ℤ[X] :=
  ∑ F ∈ E.powerset,
    C ((-1 : ℤ) ^ F.card) * X ^ Nat.card (graph F).ConnectedComponent

noncomputable def classCount (n : ℕ) : ℕ :=
  ((possibleEdges n).powerset.image fun E => (chromaticPolynomial E).coeff 1).card

theorem main :
    (∀ (n : ℕ) (E : Finset (Fin n × Fin n)), E ⊆ possibleEdges n →
      ∀ k : ℕ, (chromaticPolynomial E).eval (k : ℤ) =
        (Nat.card ((graph E).Coloring (Fin k)) : ℤ)) ∧
    (List.range 8).map classCount = [1, 1, 2, 3, 6, 13, 38, 122] := by
  sorry

end OMA.S_mo_339464
