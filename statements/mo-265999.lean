import Mathlib

/-!
# Counting colorings of co-bipartite graphs

Source: https://mathoverflow.net/questions/265999
Credit: @romechenko

The two parts are cliques. The matrix records which pairs across the
two parts may share a color. Matchings in this matrix give the
coefficients of the chromatic polynomial in the falling-factorial
basis. With two parts of size n and exactly n colors, dividing the
coloring count by n! recovers the permanent of the Boolean matrix.
-/

open scoped BigOperators

namespace OMA.S_mo_265999

def Proper {a b q : ℕ} (A : Fin a → Fin b → Bool)
    (c : Fin a ⊕ Fin b → Fin q) : Prop :=
  Function.Injective (fun i => c (Sum.inl i)) ∧
  Function.Injective (fun j => c (Sum.inr j)) ∧
  ∀ i j, c (Sum.inl i) = c (Sum.inr j) → A i j = true

noncomputable def coloringCount {a b : ℕ}
    (A : Fin a → Fin b → Bool) (q : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (Proper (q := q) A)).card

noncomputable def matchingCount {a b : ℕ}
    (A : Fin a → Fin b → Bool) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter fun M : Finset (Fin a × Fin b) =>
    M.card = k ∧ (∀ e ∈ M, A e.1 e.2 = true) ∧
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2).card

noncomputable def permanent {n : ℕ}
    (A : Fin n → Fin n → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
    ∀ i, A i (σ i) = true).card

theorem main :
    (∀ (a b q : ℕ) (A : Fin a → Fin b → Bool),
      coloringCount A q =
        ∑ k ∈ Finset.range (min a b + 1),
          matchingCount A k * q.descFactorial (a + b - k)) ∧
    (∀ (n : ℕ) (A : Fin n → Fin n → Bool),
      coloringCount A n = n.factorial * permanent A) := by
  sorry

end OMA.S_mo_265999
