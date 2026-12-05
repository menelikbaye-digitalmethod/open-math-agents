import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2

/-! Reduction of the even-order ancestor-list construction (AlspachConjecture.alspach_conjecture.variants.even.R2.H3)
via simultaneous strong induction over all orders n (odd K_n and even K_n - I), mirroring
AlspachConjecture.alspach_conjecture.R1.H3.R1 (Bryant-Horsley-Pettersson 2014, arXiv:1204.3709):
- H1: Lemma 2 (base orders n <= 14, odd and even)
- H2: Theorem 3 (ancestor-list transfer for all n >= 15, odd and even)
- H3: Lemma 4 (ancestor lists with >= 2 Hamilton cycles for all n >= 15, odd and even)
- H4: Lemma 5 (ancestor lists with <= 1 Hamilton cycle for all n >= 15, odd and even, given n-1, n-2, n-3) -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2

open SimpleGraph AlspachConjecture
open scoped Classical

private lemma exists_perfectMatching_even {n : ℕ} (he : Even n) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching := by
  obtain ⟨q, rfl⟩ := he
  let e : Fin (q + q) ≃ Fin q × Bool := Fintype.equivOfCardEq (by simp; omega)
  let J : (completeGraph (Fin (q + q))).Subgraph :=
    { verts := Set.univ
      Adj := fun x y => (e x).1 = (e y).1 ∧ (e x).2 ≠ (e y).2
      adj_sub := fun h => by
        intro hxy
        exact h.2 (congrArg (fun z => (e z).2) hxy)
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩ }
  refine ⟨J, fun v _ => ?_, fun _ => Set.mem_univ _⟩
  refine ⟨e.symm ((e v).1, !(e v).2), ?_, ?_⟩
  · simp [J]
  · intro w hw
    apply e.injective
    apply Prod.ext
    · simp [hw.1.symm]
    · simp only [Equiv.apply_symm_apply]
      have hw2 : (e v).2 ≠ (e w).2 := hw.2
      cases h1 : (e v).2 <;> cases h2 : (e w).2 <;> simp_all

/-- Lemma 2 (Balister): cycle decompositions for all odd and even orders n <= 14. -/
def H1 : Prop :=
  (∀ (n : ℕ), Odd n → n ≤ 14 → ∀ m : Multiset ℕ,
    (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → m.sum = n.choose 2 →
    ∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m) ∧
  (∀ (n : ℕ), Even n → n ≤ 14 →
    ∀ (I : (completeGraph (Fin n)).Subgraph), I.IsPerfectMatching →
    ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → m.sum = n.choose 2 - n / 2 →
    ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      IsCycleDecomposition (completeGraph (Fin n) \ I.spanningCoe) C ∧ lengths C = m)

/-- Theorem 3 (Bryant-Horsley): ancestor-list transfer for all orders n >= 15 (odd and even). -/
def H2 : Prop :=
  ∀ (n : ℕ), 15 ≤ n →
    let budget := if Odd n then n.choose 2 else n.choose 2 - n / 2
    let realizes := fun m : Multiset ℕ =>
      (Odd n → ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m) ∧
      (Even n → ∀ I : (completeGraph (Fin n)).Subgraph, I.IsPerfectMatching →
        ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
          IsCycleDecomposition (completeGraph (Fin n) \ I.spanningCoe) C ∧ lengths C = m)
    let ancestor := fun a : Multiset ℕ =>
      (a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
      (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
      (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
      (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
      (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
      (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)
    (∀ a : Multiset ℕ, (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) → a.sum = budget → ancestor a → realizes a) →
    ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → m.sum = budget → realizes m

/-- Lemma 4 (BHP14 Sections 3 and 6): ancestor lists with at least two Hamilton cycles (n >= 15, odd and even). -/
def H3 : Prop :=
  ∀ (n : ℕ), 15 ≤ n →
    let budget := if Odd n then n.choose 2 else n.choose 2 - n / 2
    let realizes := fun m : Multiset ℕ =>
      (Odd n → ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m) ∧
      (Even n → ∀ I : (completeGraph (Fin n)).Subgraph, I.IsPerfectMatching →
        ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
          IsCycleDecomposition (completeGraph (Fin n) \ I.spanningCoe) C ∧ lengths C = m)
    ∀ a : Multiset ℕ, (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) → a.sum = budget → 2 ≤ a.count n →
      ((a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
       (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
       (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
       (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
       (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
       (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)) →
      realizes a

/-- Lemma 5 (BHP14 Sections 4 and 5): ancestor lists with at most one Hamilton cycle (n >= 15, odd and even). -/
def H4 : Prop :=
  ∀ (n : ℕ), 15 ≤ n →
    let holds := fun k : ℕ =>
      let budget := if Odd k then k.choose 2 else k.choose 2 - k / 2
      ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ k) → m.sum = budget →
        (Odd k → ∃ C : Multiset (Cycle (completeGraph (Fin k))),
          IsCycleDecomposition (completeGraph (Fin k)) C ∧ lengths C = m) ∧
        (Even k → ∀ I : (completeGraph (Fin k)).Subgraph, I.IsPerfectMatching →
          ∃ C : Multiset (Cycle (completeGraph (Fin k) \ I.spanningCoe)),
            IsCycleDecomposition (completeGraph (Fin k) \ I.spanningCoe) C ∧ lengths C = m)
    holds (n - 1) → holds (n - 2) → holds (n - 3) →
    ∀ a : Multiset ℕ, (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) →
      a.sum = (if Odd n then n.choose 2 else n.choose 2 - n / 2) → a.count n ≤ 1 →
      ((a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
       (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
       (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
       (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
       (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
       (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)) →
      (Odd n → ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = a) ∧
      (Even n → ∀ I : (completeGraph (Fin n)).Subgraph, I.IsPerfectMatching →
        ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
          IsCycleDecomposition (completeGraph (Fin n) \ I.spanningCoe) C ∧ lengths C = a)

theorem main : H1 → H2 → H3 → H4 → OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2.H3 := by
  intro hBase hThm3 hGe2 hLe1
  have allOrders : ∀ n : ℕ,
      ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) →
        m.sum = (if Odd n then n.choose 2 else n.choose 2 - n / 2) →
        (Odd n → ∃ C : Multiset (Cycle (completeGraph (Fin n))),
          IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m) ∧
        (Even n → ∀ I : (completeGraph (Fin n)).Subgraph, I.IsPerfectMatching →
          ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
            IsCycleDecomposition (completeGraph (Fin n) \ I.spanningCoe) C ∧ lengths C = m) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hs : n ≤ 14
      · intro m hm hsum
        refine ⟨fun ho => ?_, fun he I hI => ?_⟩
        · rw [if_pos ho] at hsum
          exact hBase.1 n ho hs m hm hsum
        · rw [if_neg (Nat.not_odd_iff_even.mpr he)] at hsum
          exact hBase.2 n he hs I hI m hm hsum
      · have hl : 15 ≤ n := by omega
        apply hThm3 n hl
        intro a ha hsum hanc
        by_cases h2 : 2 ≤ a.count n
        · exact hGe2 n hl a ha hsum h2 hanc
        · exact hLe1 n hl (ih (n - 1) (by omega)) (ih (n - 2) (by omega)) (ih (n - 3) (by omega))
            a ha hsum (by omega) hanc
  intro n he hl
  dsimp only
  intro a hadm _
  obtain ⟨J, hJ⟩ := exists_perfectMatching_even he
  exact ⟨J, hJ, (allOrders n a hadm.1 (by rw [if_neg (Nat.not_odd_iff_even.mpr he)]; exact hadm.2)).2 he J hJ⟩

end OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2
