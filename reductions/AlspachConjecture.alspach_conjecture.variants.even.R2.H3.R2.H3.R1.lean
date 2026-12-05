import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2

/-! Ancestor lists with at least two Hamilton cycles. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1

open SimpleGraph Multiset AlspachConjecture
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ a : Multiset ℕ, (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) → a.sum = n.choose 2 → 2 ≤ a.count n →
    ((a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
       (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
       (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
       (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
       (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
       (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)) →
    ∃ C : Multiset (Cycle (completeGraph (Fin n))), IsCycleDecomposition _ C ∧ lengths C = a

def H2 : Prop :=
  ∀ (n : ℕ), Even n → 15 ≤ n → ∀ I : (completeGraph (Fin n)).Subgraph, I.IsPerfectMatching → ∀ a : Multiset ℕ, (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) → a.sum = n.choose 2 - n/2 → 2 ≤ a.count n →
    ((a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
       (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
       (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
       (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
       (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
       (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)) →
    ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)), IsCycleDecomposition _ C ∧ lengths C = a

theorem main : H1 → H2 → OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2.H3]
  intro odd even n hn a hb ht hh ha
  constructor
  · intro ho
    exact odd n ho hn a hb (by simpa [ho] using ht) hh ha
  · intro he I hI
    exact even n he hn I hI a hb (by simpa [Nat.not_odd_iff_even.mpr he] using ht) hh ha

end OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1
