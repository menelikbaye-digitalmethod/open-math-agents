import Mathlib

/-!
# A counting criterion for matrices with prescribed row and column sets

Source: https://mathoverflow.net/questions/90084
Credit: @marcusbuffett

The injections r i and c j enumerate the n distinct entries required in row i
and column j. Index a requirement by a pair (j,k), meaning that column j must
contain c j k. For a subset B of these pairs, count the permutations of each
row that omit every requirement in B. The criterion is positivity of an
inclusion–exclusion sum of products of these independent row counts.
-/

namespace OMA.S_mo_90084

open Finset

noncomputable def rowChoices {A : Type} {n : ℕ} (r c : Fin n → Fin n ↪ A)
    (B : Finset (Fin n × Fin n)) (i : Fin n) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact univ.filter fun π => ∀ j ∈ B, r i (π j.1) ≠ c j.1 j.2

noncomputable def criterion {A : Type} {n : ℕ} (r c : Fin n → Fin n ↪ A) : ℤ :=
  ∑ B ∈ (univ : Finset (Fin n × Fin n)).powerset,
    (-1 : ℤ) ^ B.card * ∏ i, ((rowChoices r c B i).card : ℤ)

theorem main : ∀ (A : Type) (n : ℕ) (r c : Fin n → Fin n ↪ A),
    (∃ σ τ : Fin n → Equiv.Perm (Fin n),
      ∀ i j, r i (σ i j) = c j (τ j i)) ↔ 0 < criterion r c := by
  sorry

end OMA.S_mo_90084
