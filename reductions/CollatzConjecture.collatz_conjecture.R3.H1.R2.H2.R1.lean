import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R2

-- Reduction CollatzConjecture.collatz_conjecture.R3.H1.R2.H2.R1 of step CollatzConjecture.collatz_conjecture.R3.H1.R2.H2
-- Credit: @Twalways

/-!
# Sharpening Collatz convergence density via Korec's 1994 power-law contraction (`n^(4/5)`)

Building directly on `R3.H1.R2` (Terras's 1976 stopping-time density theorem), we refine the
remaining density-zero core from simple descent (`collatzStep^[i] n < n`) to power-law
contraction below `n^(4/5)` (`(collatzStep^[i] n) ^ 5 < n ^ 4`, valid since `4/5 = 0.80 > log_4 3`),
without any finite cutoff or modular sieve:

* `H1` (**Korec's 1994 theorem**, provable unconditionally): the set of integers `n >= 2` whose
  Collatz orbit never drops strictly below `n^(4/5)` has natural density `0`.
* `H2` (**sharpened open core**): the set of integers whose Collatz orbit drops strictly below
  `n^(4/5)` yet still fails to reach `1` has natural density `0`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1

open CollatzConjecture
open Classical

/-- Korec's 1994 power-law contraction theorem (`4/5 > log_4 3`): the set of integers `n >= 2`
whose Collatz orbit never drops strictly below `n^(4/5)` has natural density `0`. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    d * ((Finset.range X).filter (fun n =>
      2 ≤ n ∧ ∀ i : ℕ, n ^ 4 ≤ (collatzStep^[i] n) ^ 5)).card < X

/-- Sharpened post-Korec open core: the set of integers whose Collatz orbit drops strictly below
`n^(4/5)` yet still fails to reach `1` has natural density `0`. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    d * ((Finset.range X).filter (fun n =>
      (∃ i : ℕ, (collatzStep^[i] n) ^ 5 < n ^ 4) ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1)).card < X

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2.H2 := by
  intro h1 h2 d hd
  obtain ⟨N1, hN1⟩ := h1 (2 * d) (by omega)
  obtain ⟨N2, hN2⟩ := h2 (2 * d) (by omega)
  refine ⟨max N1 N2, ?_⟩
  intro X hX
  let Target := (Finset.range X).filter (fun n =>
    (∃ i : ℕ, collatzStep^[i] n < n) ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1)
  let A := (Finset.range X).filter (fun n =>
    2 ≤ n ∧ ∀ i : ℕ, n ^ 4 ≤ (collatzStep^[i] n) ^ 5)
  let B := (Finset.range X).filter (fun n =>
    (∃ i : ℕ, (collatzStep^[i] n) ^ 5 < n ^ 4) ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1)
  have hsub : Target ⊆ A ∪ B := by
    intro n hn
    obtain ⟨hnX, hdrop, hnbad⟩ := Finset.mem_filter.mp hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      obtain ⟨i, hi⟩ := hdrop
      omega
    have hn1 : n ≠ 1 := by
      intro h
      exact hnbad ⟨0, by simp [h]⟩
    have hn2 : 2 ≤ n := by omega
    by_cases hkorec : ∃ i : ℕ, (collatzStep^[i] n) ^ 5 < n ^ 4
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnX, hkorec, hnbad⟩)
    · push_neg at hkorec
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnX, hn2, hkorec⟩)
  have hcard : Target.card ≤ A.card + B.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le A B)
  have hA : 2 * d * A.card < X := hN1 X (le_trans (le_max_left _ _) hX)
  have hB : 2 * d * B.card < X := hN2 X (le_trans (le_max_right _ _) hX)
  have h2d : 2 * (d * Target.card) < 2 * X := by
    have hmul := Nat.mul_le_mul_left (2 * d) hcard
    have heq1 : 2 * d * (A.card + B.card) = 2 * d * A.card + 2 * d * B.card := by ring
    have heq2 : 2 * (d * Target.card) = 2 * d * Target.card := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_left h2d

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1
