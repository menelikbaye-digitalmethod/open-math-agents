import Mathlib

namespace OMA.S_mo_455774

open scoped Pointwise ENNReal

/-- Distinct nonidentity steps in the undirected Cayley graph for `S`. -/
noncomputable def directions {G : Type*} [Group G] (S : Finset G) : Finset G := by
  classical
  exact (S ∪ S⁻¹).erase 1

/-- Products of at most `n` steps. The identity pads shorter words to length `n`. -/
noncomputable def wordBall {G : Type*} [Group G] (S : Finset G) (n : ℕ) : Finset G := by
  classical
  exact (insert 1 (directions S)) ^ n

/-- Number of conjugacy classes in the ambient group meeting the word ball. -/
noncomputable def conjugacyCount {G : Type*} [Group G] (S : Finset G) (n : ℕ) : ℕ := by
  classical
  exact ((wordBall S n).image ConjClasses.mk).card

/-- The upper logarithmic exponential rate, the limsup of `log (u n) / n`. -/
noncomputable def logRate (u : ℕ → ℕ) : EReal :=
  ExpGrowth.expGrowthSup (fun n ↦ (u n : ℝ≥0∞))

/-- For a finite generating set the ordinary word growth rate bounds the conjugacy
growth rate. The former is bounded both by counting nonbacktracking steps and
by the normalized log size of any positive-radius ball. These upper bounds
hold in particular for every non-virtually nilpotent polycyclic group. -/
theorem main :
    ∀ (G : Type*) [Group G] (S : Finset G),
      logRate (conjugacyCount S) ≤ logRate (fun n ↦ (wordBall S n).card) ∧
      logRate (fun n ↦ (wordBall S n).card) ≤
        ENNReal.log (max 1 ((directions S).card - 1) : ℕ) ∧
      ∀ k : ℕ, 0 < k → logRate (fun n ↦ (wordBall S n).card) ≤
        ENNReal.log ((wordBall S k).card : ℝ≥0∞) / (k : EReal) := by
  sorry

end OMA.S_mo_455774
