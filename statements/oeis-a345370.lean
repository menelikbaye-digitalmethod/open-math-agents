import Mathlib

/-!
# A345370: a(12) = A287648(12) - A287647(12) + 1

Source: https://oeis.org/A345370
Credit: @max-otc

Conjecture: the number of distinct transversal counts over diagonal Latin squares of order 12 equals (max count) - (min count) + 1.
Conventions: a diagonal Latin square has all rows, columns, the main diagonal and the antidiagonal as permutations of the symbols. A diagonal transversal is an ordinary transversal of such a square, given by a permutation σ of columns such that the symbols f i (σ i) are pairwise distinct.
The max and min are A287648(12) and A287647(12), taken as sSup and sInf of the set of achievable counts (a nonempty set bounded by 12!).
-/

namespace OMA.S_oeis_a345370

/-- f is a diagonal Latin square of order n. -/
def IsDLS (n : ℕ) (f : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Function.Injective (f i)) ∧ (∀ j, Function.Injective (fun i => f i j)) ∧
  Function.Injective (fun i => f i i) ∧ Function.Injective (fun i => f i (Fin.rev i))

/-- Number of transversals of f. -/
noncomputable def transCount (n : ℕ) (f : Fin n → Fin n → Fin n) : ℕ :=
  Set.ncard {σ : Equiv.Perm (Fin n) | Function.Injective (fun i => f i (σ i))}

/-- Set of transversal counts achieved by diagonal Latin squares of order n. -/
def counts (n : ℕ) : Set ℕ :=
  {k | ∃ f : Fin n → Fin n → Fin n, IsDLS n f ∧ transCount n f = k}

/-- A345370 (for index n): number of distinct transversal counts. -/
noncomputable def a (n : ℕ) : ℕ := Set.ncard (counts n)

theorem main : a 12 = sSup (counts 12) - sInf (counts 12) + 1 := by
  sorry

end OMA.S_oeis_a345370
