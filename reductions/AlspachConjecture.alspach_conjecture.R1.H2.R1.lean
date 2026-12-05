import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1

/-! Reduction of the Bryant-Horsley ancestor-list transfer (R1.H2) to the
three-cycle triangle-join transfer lemma (H1, proved via OneDeg4 and TwoDeg4
edge-switching) and the complete ancestor-list transfer conditional on that
triangle-join lemma (H2, covering induction, small transfers, and uniform
cycle equalisation). -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_R1_H2_R1

open SimpleGraph Multiset AlspachConjecture

/-- Bryant-Horsley triangle-join transfer: given a cycle decomposition of K_n
containing cycles of lengths 3, a, b with 3 <= a, 3 + a <= b < n, and
3 + a + b <= n + 1, replace (3, a, b) by (3 + a, b). -/
def H1 : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ (r : Multiset ℕ) (a b : ℕ),
    3 ≤ a → 3 + a ≤ b → b < n → 3 + a + b ≤ n + 1 →
    (∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = 3 ::ₘ a ::ₘ b ::ₘ r) →
    ∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = (3 + a) ::ₘ b ::ₘ r

/-- Bryant-Horsley ancestor-list transfer (R1.H2) conditional on the
triangle-join transfer above. -/
def H2 : Prop :=
  (∀ (n : ℕ), Odd n → 15 ≤ n → ∀ (r : Multiset ℕ) (a b : ℕ),
    3 ≤ a → 3 + a ≤ b → b < n → 3 + a + b ≤ n + 1 →
    (∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = 3 ::ₘ a ::ₘ b ::ₘ r) →
    ∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = (3 + a) ::ₘ b ::ₘ r) →
  ∀ (n : ℕ), Odd n → 15 ≤ n →
    (∀ a : Multiset ℕ, (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) → a.sum = n.choose 2 →
      ((a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
       (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
       (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
       (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
       (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
       (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)) →
      ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = a) →
    ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → m.sum = n.choose 2 →
      ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m

theorem main : H1 → H2 → OMA.R_AlspachConjecture_alspach_conjecture_R1.H2 :=
  fun h1 h2 => h2 h1

end OMA.R_AlspachConjecture_alspach_conjecture_R1_H2_R1
