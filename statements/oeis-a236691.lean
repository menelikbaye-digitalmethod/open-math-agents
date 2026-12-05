import Mathlib

/-!
# A236691: Number of totally symmetric solid partitions which fit in an n X n X n X n box.

A solid partition fitting in an n×n×n×n box is a down-closed set of points of
`(Fin 4 → Fin n)`. It is totally symmetric when it is invariant under all
permutations of the 4 coordinates. `a n` counts these sets. There is no
conjectured formula for `a n`. The theorem states the initial values
a(0) = 1, a(1) = 2, a(2) = 6.

Source: https://oeis.org/A236691
-- Credit: @max-otc
-/

namespace OMA.S_oeis_a236691

/-- Down-closed, S₄-symmetric subsets of `(Fin n)^4`. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun S : Finset (Fin 4 → Fin n) =>
    (∀ x ∈ S, ∀ y : Fin 4 → Fin n, (∀ i, y i ≤ x i) → y ∈ S) ∧
    (∀ σ : Equiv.Perm (Fin 4), ∀ x ∈ S, (fun i => x (σ i)) ∈ S))).card

theorem main : a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 6 := by
  sorry

end OMA.S_oeis_a236691
