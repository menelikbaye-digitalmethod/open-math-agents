import Mathlib

/-!
# Lexicographically maximal incidence matrix by sorting rows

Source: https://mathoverflow.net/questions/475391

Enumerate the column permutations. For each one, sort the reordered
rows in descending lexicographic order, and retain the largest matrix
encountered. This gives the exact orbit maximum using one row sort
per column permutation.
-/

namespace OMA.S_mo_475391

abbrev Incidence (m n : ℕ) := Fin m → Fin n → Bool

def rowWord {m n : ℕ} (A : Incidence m n) (σ : Equiv.Perm (Fin n)) (i : Fin m) :
    List Bool := List.ofFn (fun j => A i (σ j))

def matrixWord {m n : ℕ} (A : Incidence m n) (ρ : Equiv.Perm (Fin m))
    (σ : Equiv.Perm (Fin n)) : List (List Bool) :=
  List.ofFn (rowWord A σ ∘ ρ)

def descendingRows {m n : ℕ} (A : Incidence m n) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin m) :=
  Tuple.sort (fun i => OrderDual.toDual (rowWord A σ i))

def bestForColumns {m n : ℕ} (A : Incidence m n) (σ : Equiv.Perm (Fin n)) :
    List (List Bool) :=
  matrixWord A (descendingRows A σ) σ

noncomputable def largest {m n : ℕ} (A : Incidence m n) : List (List Bool) :=
  (Finset.univ.image (bestForColumns A)).max'
    (Finset.univ_nonempty.image (bestForColumns A))

theorem main : ∀ (m n : ℕ) (A : Incidence m n),
    (∀ (ρ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n)), matrixWord A ρ σ ≤ largest A) ∧
    (∃ (ρ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n)), largest A = matrixWord A ρ σ) := by
  sorry

end OMA.S_mo_475391
