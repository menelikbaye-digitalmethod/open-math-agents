import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3
import Mathlib

-- Reduction of R3.H1: harmonic rigidity and a positive basin
-- Credit: @lukmon15

/-!
A mixed triple has equal outer basin labels and the opposite middle label.
The generic rigidity hypothesis separates the analytic zero-one law from
the arithmetic assertion that these triples have bounded harmonic mass.
Positive lower density selects the basin of one in the zero-one alternative.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3

open CollatzConjecture
open Classical
open scoped BigOperators

/-- The basin of one has positive lower natural density. -/
def H1 : Prop :=
  ∃ d N : ℕ, 0 < d ∧ ∀ X : ℕ, N ≤ X →
    X ≤ d * ((Finset.range X).filter
      (fun n => ∃ t : ℕ, collatzStep^[t] n = 1)).card

/-- The reciprocal-weighted prefix sums of mixed triples are bounded. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ,
    (∑ n ∈ Finset.range N,
      if ((∃ t : ℕ, collatzStep^[t] n = 1) ↔
          (∃ t : ℕ, collatzStep^[t] (n + 1) = 1)) ∧
          ¬ ((∃ t : ℕ, collatzStep^[t] n = 1) ↔
            (∃ t : ℕ, collatzStep^[t] (3 * n + 2) = 1))
      then (1 : ℝ) / ((n : ℝ) + 1) else 0) ≤ C

/-- The generic harmonic rigidity principle for shortcut-invariant labels. -/
def H3 : Prop :=
  ∀ b : ℕ → Prop,
    (∀ n, b (2 * n) ↔ b n) →
    (∀ n, b (2 * n + 1) ↔ b (3 * n + 2)) →
    (∃ C : ℝ, ∀ N : ℕ,
      (∑ n ∈ Finset.range N,
        if (b n ↔ b (n + 1)) ∧ ¬ (b n ↔ b (3 * n + 2))
        then (1 : ℝ) / ((n : ℝ) + 1) else 0) ≤ C) →
    (∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      d * ((Finset.range X).filter b).card < X) ∨
    (∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      d * ((Finset.range X).filter (fun n => ¬ b n)).card < X)

lemma basin_step_iff (n : ℕ) :
    (∃ t : ℕ, collatzStep^[t] n = 1) ↔
      ∃ t : ℕ, collatzStep^[t] (collatzStep n) = 1 := by
  refine ⟨OMA.R_CollatzConjecture_collatz_conjecture_R3.reaches_one_after_step, ?_⟩
  intro h
  exact OMA.R_CollatzConjecture_collatz_conjecture_R3.reaches_one_before_iterate
    (i := 1) (by simp) h

lemma basin_double_iff (n : ℕ) :
    (∃ t : ℕ, collatzStep^[t] (2 * n) = 1) ↔
      ∃ t : ℕ, collatzStep^[t] n = 1 := by
  have he : Even (2 * n) := ⟨n, by omega⟩
  have hs : collatzStep (2 * n) = n := by simp [collatzStep, he]
  simpa only [hs] using basin_step_iff (2 * n)

lemma basin_odd_iff (n : ℕ) :
    (∃ t : ℕ, collatzStep^[t] (2 * n + 1) = 1) ↔
      ∃ t : ℕ, collatzStep^[t] (3 * n + 2) = 1 := by
  have ho : ¬ Even (2 * n + 1) := by rw [Nat.even_iff]; omega
  have hs : collatzStep (2 * n + 1) = 2 * (3 * n + 2) := by
    rw [collatzStep, if_neg ho]
    omega
  calc
    (∃ t : ℕ, collatzStep^[t] (2 * n + 1) = 1) ↔
        ∃ t : ℕ, collatzStep^[t] (collatzStep (2 * n + 1)) = 1 := basin_step_iff _
    _ ↔ ∃ t : ℕ, collatzStep^[t] (3 * n + 2) = 1 := by
      rw [hs]
      exact basin_double_iff _

theorem main : H1 → H2 → H3 →
    OMA.R_CollatzConjecture_collatz_conjecture_R3.H1 := by
  intro hpos hsum hrig d N hd
  let b : ℕ → Prop := fun n => ∃ t : ℕ, collatzStep^[t] n = 1
  have hdouble : ∀ n, b (2 * n) ↔ b n := basin_double_iff
  have hodd : ∀ n, b (2 * n + 1) ↔ b (3 * n + 2) := basin_odd_iff
  have hbound : ∃ C : ℝ, ∀ M : ℕ,
      (∑ n ∈ Finset.range M,
        if (b n ↔ b (n + 1)) ∧ ¬ (b n ↔ b (3 * n + 2))
        then (1 : ℝ) / ((n : ℝ) + 1) else 0) ≤ C := hsum
  rcases hrig b hdouble hodd hbound with hzero | hone
  · obtain ⟨e, M, he, hpositive⟩ := hpos
    obtain ⟨K, hsparse⟩ := hzero e he
    let X := max M K
    have hlarge := hpositive X (le_max_left M K)
    have hsmall := hsparse X (le_max_right M K)
    exact False.elim ((Nat.not_lt_of_ge hlarge) hsmall)
  · obtain ⟨K, hsparse⟩ := hone d hd
    let X := max K N
    refine ⟨X, 1, le_max_right K N, Nat.one_pos, ?_⟩
    exact hsparse X (le_max_left K N)

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3
