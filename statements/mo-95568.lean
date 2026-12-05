import Mathlib

/-! # Efficient methods to do summation
https://mathoverflow.net/questions/95568

Block tabulation for arbitrary subsets. Precompute a dictionary of all local sums
once per block; then add one looked-up value per block per output. The cost counts
integer additions (not operations on the description of the subsets).
-/
namespace OMA.S_mo_95568

def blocks (n k : ℕ) := Finset.range (n / k + 1)

def block (n k b : ℕ) : Finset (Fin n) := Finset.univ.filter (fun j => j.val / k = b)

def table {n : ℕ} (x : Fin n → ℤ) (k b : ℕ) : Finset (Finset (Fin n) × ℤ) :=
  (block n k b).powerset.image (fun s => (s, ∑ j ∈ s, x j))

def additions (n k : ℕ) :=
  (∑ b ∈ blocks n k, ∑ s ∈ (block n k b).powerset, s.card) + n * (blocks n k).card

theorem main : ∀ (n k : ℕ), 0 < n → 0 < k → ∀ (x : Fin n → ℤ)
    (rows : Fin n → Finset (Fin n)), ∃ localSum : Fin n → ℕ → ℤ,
    (∀ i b, b ∈ blocks n k → (rows i ∩ block n k b, localSum i b) ∈ table x k b) ∧
    (∀ i, ∑ b ∈ blocks n k, localSum i b = ∑ j ∈ rows i, x j) ∧
    additions n k ≤ (n / k + 1) * (2 ^ k * k + n) := by sorry

end OMA.S_mo_95568
