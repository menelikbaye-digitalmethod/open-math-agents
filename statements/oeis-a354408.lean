import Mathlib

/-!
# OEIS A354408: ordering generalized ménage numbers by the greatest common divisor

Source: https://oeis.org/A354408
Credit: @jiyongparkphysics

T(n,k) counts permutations of the residues modulo n avoiding both the diagonal
and the cyclic shift by k. The OEIS triangle has 1 ≤ k < n. The statement
collects the two conjectures in the comments and the strict comparison in the
formula section, including the stated exceptional value T(6,3) = 80.
-/

namespace OMA.S_oeis_a354408

/-- Standard representatives for the cyclic shift i ↦ i + k modulo n. -/
def shift (n k : ℕ) (i : Fin n) : Fin n := ⟨(i.val + k) % n, Nat.mod_lt _ i.pos⟩

/-- Generalized ménage number for offsets 0 and k on n labelled positions. -/
def T (n k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun p =>
    ∀ i, p i ≠ i ∧ p i ≠ shift n k i).card

theorem main :
    (∀ n k : ℕ, 1 < k → k < n → T n 1 ≤ T n k) ∧
    (∀ n k : ℕ, 1 ≤ k → k < n → 1 < Nat.gcd n k →
      (n, k) ≠ (6, 3) → T n 1 < T n k) ∧
    T 6 3 = 80 ∧
    (∀ n j k : ℕ, 1 ≤ j → j < n → 1 ≤ k → k < n →
      Nat.gcd n j < Nat.gcd n k → (n, k) ≠ (6, 3) → T n j < T n k) := by
  sorry

end OMA.S_oeis_a354408

