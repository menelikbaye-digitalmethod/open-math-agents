import OMAStatements.S_oeis_a329413

-- Reduction oeis-a329413.R1 of A329413: Lexicographically earliest sequence of distinct positive numbers such that among the pairwise sums of any five consecutive terms t
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a329413_R1

open OMA.S_oeis_a329413 (IsLexEarliest IsValid LexLt primeSums)

/-- An omitted value can replace a larger entry while preserving the new
five-term window and a prime sum in the retained four-term suffix. -/
def H1 : Prop :=
  ∀ (s : ℕ → ℕ) (m : ℕ), IsLexEarliest s → 0 < m → (∀ i : ℕ, s i ≠ m) →
    ∃ n : ℕ, 4 ≤ n ∧ m < s n ∧
      let t := Function.update s n m
      primeSums t (n - 4) = 2 ∧
      ∃ i j : ℕ, n - 3 ≤ i ∧ i < j ∧ j ≤ n ∧ (t i + t j).Prime

/-- A legal prefix whose last four entries have a prime sum has an infinite
continuation. -/
def H2 : Prop :=
  ∀ (t : ℕ → ℕ) (n : ℕ), 4 ≤ n →
    (∀ i ≤ n, 0 < t i) → Set.InjOn t {i | i ≤ n} →
    (∀ i : ℕ, i + 4 ≤ n → primeSums t i = 2) →
    (∃ i j : ℕ, n - 3 ≤ i ∧ i < j ∧ j ≤ n ∧ (t i + t j).Prime) →
    ∃ u : ℕ → ℕ, IsValid u ∧ ∀ i ≤ n, u i = t i

lemma primeSums_congr_window {s t : ℕ → ℕ} {i : ℕ}
    (agree : ∀ j : ℕ, i ≤ j → j ≤ i + 4 → s j = t j) :
    primeSums s i = primeSums t i := by
  unfold primeSums
  congr 1
  apply Finset.filter_congr
  intro p hp
  obtain ⟨hleft, hright⟩ := Finset.mem_product.mp hp
  have hl := Finset.mem_range.mp hleft
  have hr := Finset.mem_range.mp hright
  rw [agree (i + p.1) (by omega) (by omega), agree (i + p.2) (by omega) (by omega)]

lemma update_injective_of_fresh {s : ℕ → ℕ} {n m : ℕ}
    (injective : Function.Injective s) (fresh : ∀ j, s j ≠ m) :
    Function.Injective (Function.update s n m) := by
  intro i j equal
  by_cases hi : i = n
  · subst i
    by_cases hj : j = n
    · exact hj.symm
    · exact (fresh j (by simpa [Function.update_of_ne hj] using equal.symm)).elim
  · by_cases hj : j = n
    · subst j
      exact (fresh i (by simpa [Function.update_of_ne hi] using equal)).elim
    · exact injective (by simpa [Function.update_of_ne hi, Function.update_of_ne hj] using equal)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329413.main := by
  intro insertable extend s least m positive
  by_contra! missing
  obtain ⟨n, hn, smaller, lastWindow, retainedEdge⟩ := insertable s m least positive missing
  let t := Function.update s n m
  have tPos : ∀ i ≤ n, 0 < t i := by
    intro i _
    by_cases equal : i = n
    · subst i
      simpa [t] using positive
    · simpa [t, Function.update_of_ne equal] using least.1.1 i
  have tInj : Set.InjOn t {i | i ≤ n} := (update_injective_of_fresh least.1.2.1 missing).injOn
  have tWindows : ∀ i : ℕ, i + 4 ≤ n → primeSums t i = 2 := by
    intro i hi
    by_cases equal : i + 4 = n
    · simpa only [show n - 4 = i by omega] using lastWindow
    · rw [primeSums_congr_window (t := s) (fun j _ hj =>
        Function.update_of_ne (show j ≠ n by omega) m s)]
      exact least.1.2.2 i
  obtain ⟨u, valid, agrees⟩ := extend t n hn tPos tInj tWindows retainedEdge
  have smallerSequence : LexLt u s := by
    refine ⟨n, ?_, ?_⟩
    · intro i hi
      rw [agrees i hi.le]
      exact Function.update_of_ne hi.ne m s
    · simpa [agrees n le_rfl, t] using smaller
  exact (least.2 u valid) smallerSequence

end OMA.R_oeis_a329413_R1
