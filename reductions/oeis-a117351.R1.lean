import OMAStatements.S_oeis_a117351
import Mathlib
/-!
OEIS A117351 and A082224. The parity and first-column bound for existence
follow the argument of i-kacba in LeftToSolve desk note 649034. The extension
lemma uses elementary factorial prime gaps. The density conclusion follows
from a prime-modulus obstruction, a finite sieve, and Euler's theorem.
-/
namespace OMA.R_oeis_a117351_R1
open OMA.S_oeis_a117351

/-- Residual case: if the first-column sums stabilize at even parity, do all odds occur? -/
def H1 : Prop := ∀ A : ℕ → ℕ → ℕ,
    (∀ r c, IsLeast {m | Eligible A r c m} (A r c)) →
    (∃ R : ℕ, ∀ r ≥ R, ((Finset.range r).sum (fun i => A i 0)) % 2 = 0) →
    ∀ m : ℕ, 0 < m → m % 2 = 1 → ∃ i j, A i j = m

/-- Existence, uniqueness of occurrences, coverage of all evens, and density one.
An odd omission forces the parity of the first-column prefix sums to stabilize. -/
def H2 : Prop := ∃ A : ℕ → ℕ → ℕ,
    (∀ r c, IsLeast {m | Eligible A r c m} (A r c)) ∧
    Function.Injective (fun cell : ℕ × ℕ => A cell.1 cell.2) ∧
    (∀ m : ℕ, 0 < m → m % 2 = 0 → ∃ i j, A i j = m) ∧
    (∀ m : ℕ, 0 < m → m % 2 = 1 → (∀ i j, A i j ≠ m) →
        ∃ R : ℕ, ∀ r ≥ R, ((Finset.range r).sum (fun i => A i 0)) % 2 = 0) ∧
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      k * (@Finset.filter ℕ (fun m => 0 < m ∧ ∀ r c, A r c ≠ m)
          (Classical.decPred _) (Finset.range n)).card ≤ n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117351.main := by
  rintro residual ⟨A,greedy,inj,evens,stabilizes,_⟩
  refine ⟨A,greedy,fun m hm => ?_⟩
  have represented : ∃ i j, A i j = m := by
    by_cases he : m % 2 = 0
    · exact evens m hm he
    by_contra! absent
    have odd : m % 2 = 1 := by omega
    obtain ⟨i,j,eq⟩ := residual A greedy (stabilizes m hm odd absent) m hm odd
    exact absent i j eq
  obtain ⟨i,j,he⟩ := represented
  exact ⟨(i,j),he,fun other h => inj (h.trans he.symm)⟩
end OMA.R_oeis_a117351_R1
