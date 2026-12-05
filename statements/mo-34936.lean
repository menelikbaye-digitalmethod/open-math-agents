import Mathlib

/-! # Modeling free Lie algebras with matrix algebras
Source: https://mathoverflow.net/questions/34936
-/

namespace OMA.S_mo_34936

/-- Bracket words with matrix leaves, indexed by their degree (number of leaves). -/
inductive Word (K : Type*) [Field K] (n : ℕ) : ℕ → Type _
  | leaf (A : Matrix (Fin n) (Fin n) K) : Word K n 1
  | bracket {i j : ℕ} : Word K n i → Word K n j → Word K n (i + j)

def Word.value {K : Type*} [Field K] {n k : ℕ} : Word K n k → Matrix (Fin n) (Fin n) K
  | .leaf A => A
  | .bracket u v => u.value * v.value - v.value * u.value

/-- No bound on the degree makes genuine commutators span the full matrix algebra
at any positive size. A degree-one leaf is not a commutator. -/
theorem main : ∀ (K : Type*) [Field K] [CharZero K] (d : ℕ),
    ¬ ∃ n : ℕ, 0 < n ∧ ∀ A : Matrix (Fin n) (Fin n) K,
      ∃ l : List (Σ k : ℕ, Word K n k),
        (∀ w ∈ l, 2 ≤ w.1 ∧ w.1 ≤ d) ∧ (l.map (fun w => w.2.value)).sum = A := by
  sorry

end OMA.S_mo_34936
