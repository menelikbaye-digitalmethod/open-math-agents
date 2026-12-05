import Mathlib

/-!
# An operator derived from the divided difference operator d_{w_0}

Source: https://mathoverflow.net/questions/235052
Credit: @zarnab222-dev

For an m x n integer matrix A with m = n(n-1)/2 the source defines
alpha(A) = sum over T_n of (a_{1 i_1} - a_{1 j_1}) ... (a_{m i_m} - a_{m j_m}), the sum running over
sequences of transpositions t_{i_1 j_1}, ..., t_{i_m j_m} (with i_k < j_k) such that
l(t_{i_1 j_1} ... t_{i_k j_k}) = k for k = 1, ..., m, where l is the number of inversions. It asserts:
3. interchanging any pair of rows of A does not change alpha(A); 4. interchanging any pair of
columns of A multiplies alpha(A) by -1. This states the case n = 3 (so m = 3) of properties 3 and 4.
Rows and columns are indexed from 0; products of transpositions are composed left to right as in
the source (the list product t_1 * t_2 * ... * t_k of permutations).
-/

namespace OMA.S_mo_235052

/-- Number of inversions of a permutation. -/
def len {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1)).card

/-- The product of the first `k` transpositions of the sequence `s`. -/
def prefixProd {n m : ℕ} (s : Fin m → Fin n × Fin n) (k : ℕ) : Equiv.Perm (Fin n) :=
  (((List.finRange m).take k).map (fun i => Equiv.swap (s i).1 (s i).2)).prod

/-- The index set T_n: sequences of transpositions with lengths of prefixes increasing by one. -/
def IsChain {n m : ℕ} (s : Fin m → Fin n × Fin n) : Prop :=
  (∀ k : Fin m, (s k).1 < (s k).2) ∧ ∀ k : Fin m, len (prefixProd s (k.val + 1)) = k.val + 1

instance {n m : ℕ} (s : Fin m → Fin n × Fin n) : Decidable (IsChain s) := by
  unfold IsChain; infer_instance

/-- The operator alpha on (n(n-1)/2) x n integer matrices. -/
def alpha (n : ℕ) (A : Matrix (Fin (n * (n - 1) / 2)) (Fin n) ℤ) : ℤ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin (n * (n - 1) / 2) → Fin n × Fin n => IsChain s),
    ∏ k, (A k (s k).1 - A k (s k).2)

theorem main : ∀ A : Matrix (Fin (3 * (3 - 1) / 2)) (Fin 3) ℤ,
    (∀ k l : Fin (3 * (3 - 1) / 2), alpha 3 (A.submatrix (Equiv.swap k l) id) = alpha 3 A) ∧
    (∀ i j : Fin 3, i ≠ j → alpha 3 (A.submatrix id (Equiv.swap i j)) = - alpha 3 A) := by
  sorry

end OMA.S_mo_235052
