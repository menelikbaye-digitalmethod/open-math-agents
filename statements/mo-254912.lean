import Mathlib

namespace OMA.S_mo_254912

/-- The entry i,j records the edge between the ith left and jth right vertex. -/
abbrev Graph (n : ℕ) := Fin n → Fin n → Fin 2

def sameNeighborhoodCounts {n : ℕ} (g : Graph n) : Prop :=
  ∀ p q, (Finset.univ.filter (fun j => g p j = 1 ∧ g q j = 1)).card =
    (Finset.univ.filter (fun i => g i p = 1 ∧ g i q = 1)).card

instance {n : ℕ} (g : Graph n) : Decidable (sameNeighborhoodCounts g) := by
  unfold sameNeighborhoodCounts
  infer_instance

/-- Pack each row in base two, then pack the rows in base 2^n. -/
def pack (n : ℕ) : Graph n ≃ Fin ((2 ^ n) ^ n) :=
  (Equiv.arrowCongr (Equiv.refl _) finFunctionFinEquiv).trans finFunctionFinEquiv

def adjacency {n : ℕ} (g : Graph n) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of (fun i j => (g i j).val)

/-- Test each integer mask by the normality of its binary adjacency matrix. -/
def contribution (n : ℕ) (k : Fin ((2 ^ n) ^ n)) : ℕ :=
  let a := adjacency ((pack n).symm k)
  if a * a.transpose = a.transpose * a then 1 else 0

theorem main : ∀ n, (Finset.univ.filter (sameNeighborhoodCounts (n := n))).card =
    ∑ k, contribution n k := by
  sorry

end OMA.S_mo_254912
