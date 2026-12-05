import Mathlib

/-! # Combinatorial/probabilistic statements having F_un/F_q geometric interpretation
Source: https://mathoverflow.net/questions/299998

Example: singleton subsets lift to lines. Projective space is partitioned into
one affine cell for each coordinate, and its counting polynomial at 1 counts singletons. -/

namespace OMA.S_mo_299998

theorem main :
    (∀ (K : Type) [Field K] (n : ℕ),
      Nonempty ((Σ i : Fin n, (Fin i.val → K)) ≃ Projectivization K (Fin n → K))) ∧
    (∀ (K : Type) [Field K] [Fintype K] (n : ℕ),
      Nat.card (Projectivization K (Fin n → K)) = ∑ i : Fin n, (Fintype.card K) ^ i.val) ∧
    (∀ n : ℕ, (∑ i : Fin n, (1 : ℕ) ^ i.val) =
      ((Finset.univ : Finset (Fin n)).powersetCard 1).card) := by sorry

end OMA.S_mo_299998
