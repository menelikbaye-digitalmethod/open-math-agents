import Mathlib

namespace OMA.S_oeis_a347699
variable {k l : ℕ}

/-- A nonzero column is the nonempty subset of its row indices with entry 1. -/
abbrev Columns (k : ℕ) := Multiset {s : Finset (Fin k) // s.Nonempty}

def singletonColumn (i : Fin k) : {s : Finset (Fin k) // s.Nonempty} := ⟨{i}, by simp⟩

def nonzeroMatrices (k l : ℕ) := {m : Columns k // m.card = l}

/-- A cover with k sets of an unlabeled (k+l)-set is specified by the incidences
of its elements with the k sets. It is minimal exactly when each set has
a private element, i.e. there is a singleton column for each row. -/
def minimalCovers (k l : ℕ) :=
  {m : Columns k // m.card = k + l ∧ ∀ i, singletonColumn i ∈ m}

def relabel (σ : Equiv.Perm (Fin k)) (s : {s : Finset (Fin k) // s.Nonempty}) :
    {s : Finset (Fin k) // s.Nonempty} :=
  ⟨s.val.map σ.toEmbedding, s.property.map⟩

def matrixRel (a b : nonzeroMatrices k l) : Prop :=
  ∃ σ : Equiv.Perm (Fin k), a.val.map (relabel σ) = b.val

def coverRel (a b : minimalCovers k l) : Prop :=
  ∃ σ : Equiv.Perm (Fin k), a.val.map (relabel σ) = b.val

/-- At an interior position k of the row n=k+l the two entries count
equivalence classes of these matrices and covers. At the moved boundary
entry there is one cover by n singleton sets, and the published matrix
triangle starts each row with the convention 1. -/
theorem main :
    ∀ (k l : ℕ), 0 < k →
      Nonempty (Quot (@matrixRel k l) ≃ Quot (@coverRel k l)) := by
  sorry

end OMA.S_oeis_a347699
