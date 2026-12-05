import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2

/-! Reduction of Even Theorem 3 (AlspachConjecture.alspach_conjecture.variants.even.R2.H2)
to the even-order triangle-join transfer lemma (H1, proved via MixedLeaveSwitch + OneDeg4/TwoDeg4)
and the full even ancestor-list transfer conditional on that triangle-join lemma (H2). -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H2_R1

open SimpleGraph Multiset AlspachConjecture
open scoped Classical

/-- Even-order Bryant-Horsley triangle-join transfer in K_n - I: replace (3, a, b) by (3 + a, b). -/
def H1 : Prop :=
  ∀ (n : ℕ), Even n → 15 ≤ n → ∀ (r : Multiset ℕ) (a b : ℕ),
    3 ≤ a → 3 + a ≤ b → b < n → 3 + a + b ≤ n + 1 →
    (∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      ∃ C : Multiset (Cycle (completeGraph (Fin n) \ J.spanningCoe)),
        IsCycleDecomposition (completeGraph (Fin n) \ J.spanningCoe) C ∧ lengths C = 3 ::ₘ a ::ₘ b ::ₘ r) →
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      ∃ C : Multiset (Cycle (completeGraph (Fin n) \ J.spanningCoe)),
        IsCycleDecomposition (completeGraph (Fin n) \ J.spanningCoe) C ∧ lengths C = (3 + a) ::ₘ b ::ₘ r

/-- Even-order Bryant-Horsley ancestor-list transfer (variants.even.R2.H2) conditional on the
even triangle-join transfer above. -/
def H2 : Prop :=
  (∀ (n : ℕ), Even n → 15 ≤ n → ∀ (r : Multiset ℕ) (a b : ℕ),
    3 ≤ a → 3 + a ≤ b → b < n → 3 + a + b ≤ n + 1 →
    (∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      ∃ C : Multiset (Cycle (completeGraph (Fin n) \ J.spanningCoe)),
        IsCycleDecomposition (completeGraph (Fin n) \ J.spanningCoe) C ∧ lengths C = 3 ::ₘ a ::ₘ b ::ₘ r) →
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      ∃ C : Multiset (Cycle (completeGraph (Fin n) \ J.spanningCoe)),
        IsCycleDecomposition (completeGraph (Fin n) \ J.spanningCoe) C ∧ lengths C = (3 + a) ::ₘ b ::ₘ r) →
  ∀ (n : ℕ), Even n → 15 ≤ n →
    let admissible := fun m : Multiset ℕ =>
      (∀ k ∈ m, 3 ≤ k ∧ k ≤ n) ∧ m.sum = n.choose 2 - n / 2
    let ancestor := fun m : Multiset ℕ =>
      (m.filter (fun k => 6 ≤ k ∧ k < n)).card ≤ 1 ∧
      (3 ≤ m.count 5 → 2 * m.count 4 + 6 ≤ n) ∧
      (2 ≤ m.count 5 → 3 * m.count 3 + 10 ≤ n) ∧
      (1 ≤ m.count 4 → 1 ≤ m.count 5 → 3 * m.count 3 + 9 ≤ n) ∧
      (1 ≤ m.count 4 → m.count (n - 2) = 0 ∧ m.count (n - 1) = 0) ∧
      (1 ≤ m.count 5 → m.count (n - 4) = 0 ∧ m.count (n - 3) = 0 ∧
        m.count (n - 2) = 0 ∧ m.count (n - 1) = 0)
    let realizes := fun m : Multiset ℕ =>
      ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
        ∃ C : Multiset (Cycle (completeGraph (Fin n) \ J.spanningCoe)),
          IsCycleDecomposition (completeGraph (Fin n) \ J.spanningCoe) C ∧ lengths C = m
    (∀ m, admissible m → ancestor m → realizes m) →
      ∀ m, admissible m → realizes m

theorem main : H1 → H2 → OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2.H2 :=
  fun h1 h2 => h2 h1

end OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H2_R1
