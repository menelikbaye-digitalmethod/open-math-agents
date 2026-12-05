import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3

-- Reduction CollatzConjecture.collatz_conjecture.R3.H1.R2 of step CollatzConjecture.collatz_conjecture.R3.H1
-- Credit: @Twalways

/-!
# Splitting Collatz convergence density via Terras's 1976 stopping-time density theorem

Any positive integer `n >= 2` that fails to reach `1` either never drops strictly below `n`
(infinite stopping time) or drops strictly below `n` yet still fails to reach `1`. Partitioning
the non-1-reaching set in `[0, X)` into `{0}`, the infinite-stopping-time set, and the
finite-stopping-time non-convergent set splits `R3.H1` cleanly into two structural density
statements without any finite cutoff or modular sieve:

* `H1` (**Terras's 1976 theorem**, provable unconditionally): the set of integers `n >= 2` with
  infinite Collatz stopping time has natural density `0`.
* `H2` (**open complement**): the set of integers with finite stopping time that nonetheless fail
  to reach `1` has natural density `0`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2

open CollatzConjecture
open Classical

/-- Terras's 1976 theorem: the set of integers `n >= 2` that never drop strictly below `n`
under `collatzStep` has natural density `0`. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    d * ((Finset.range X).filter (fun n => 2 ≤ n ∧ ∀ i : ℕ, n ≤ collatzStep^[i] n)).card < X

/-- Open complement: the set of integers that drop strictly below themselves under `collatzStep`
yet still fail to reach `1` has natural density `0`. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    d * ((Finset.range X).filter (fun n =>
      (∃ i : ℕ, collatzStep^[i] n < n) ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1)).card < X

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3.H1 := by
  intro h1 h2 d N hd
  obtain ⟨N1, hN1⟩ := h1 (3 * d) (by omega)
  obtain ⟨N2, hN2⟩ := h2 (3 * d) (by omega)
  set X := max N (max N1 (max N2 (3 * d + 1)))
  have hXN : N ≤ X := le_max_left _ _
  have hXN1 : N1 ≤ X := le_trans (le_max_left _ _) (le_max_right _ _)
  have hXN2 : N2 ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hX3d : 3 * d < X :=
    lt_of_lt_of_le (by omega : 3 * d < 3 * d + 1)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨X, 1, hXN, by decide, ?_⟩
  let Bad := (Finset.range X).filter (fun n => ¬ ∃ t : ℕ, collatzStep^[t] n = 1)
  let A := (Finset.range X).filter (fun n => 2 ≤ n ∧ ∀ i : ℕ, n ≤ collatzStep^[i] n)
  let B := (Finset.range X).filter (fun n =>
    (∃ i : ℕ, collatzStep^[i] n < n) ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1)
  have hsub : Bad ⊆ ({0} : Finset ℕ) ∪ (A ∪ B) := by
    intro n hn
    obtain ⟨hnX, hnbad⟩ := Finset.mem_filter.mp hn
    by_cases hn0 : n = 0
    · exact Finset.mem_union_left _ (by simp [hn0])
    · have hn1 : n ≠ 1 := by
        intro h
        exact hnbad ⟨0, by simp [h]⟩
      have hn2 : 2 ≤ n := by omega
      apply Finset.mem_union_right
      by_cases hdrop : ∃ i : ℕ, collatzStep^[i] n < n
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnX, hdrop, hnbad⟩)
      · push_neg at hdrop
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnX, hn2, hdrop⟩)
  have hcard : Bad.card ≤ 1 + A.card + B.card := by
    calc Bad.card
        ≤ (({0} : Finset ℕ) ∪ (A ∪ B)).card := Finset.card_le_card hsub
      _ ≤ ({0} : Finset ℕ).card + (A ∪ B).card := Finset.card_union_le _ _
      _ ≤ 1 + (A.card + B.card) := by
          simp only [Finset.card_singleton]
          exact Nat.add_le_add_left (Finset.card_union_le A B) 1
      _ = 1 + A.card + B.card := by omega
  have hA : 3 * d * A.card < X := hN1 X hXN1
  have hB : 3 * d * B.card < X := hN2 X hXN2
  have h3d : 3 * (d * Bad.card) < 3 * X := by
    have hmul := Nat.mul_le_mul_left (3 * d) hcard
    have heq1 : 3 * d * (1 + A.card + B.card) = 3 * d + 3 * d * A.card + 3 * d * B.card := by ring
    have heq2 : 3 * (d * Bad.card) = 3 * d * Bad.card := by ring
    omega
  change d * Bad.card < X
  exact Nat.lt_of_mul_lt_mul_left h3d

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2
