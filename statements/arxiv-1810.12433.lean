import Mathlib

namespace OMA.S_arxiv_1810_12433

open Filter
open scoped Topology

private noncomputable def degree {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (H.neighborSet v).ncard

/-- Definition 1.5 with both margins equal to ε. Degrees are listed in
nonincreasing order. The paper suppresses rounding of the shifted
one-based index, which here is rounded down. -/
private def admissibleDeletion {n : ℕ} (H : SimpleGraph (Fin n)) (p ε : ℝ) : Prop :=
  ∃ order : Equiv.Perm (Fin n),
    (∀ i j, i ≤ j → degree H (order j) ≤ degree H (order i)) ∧
    ∀ i : Fin n, 2 * (i.val + 1) < n →
      let rank : ℝ := (i.val + 1 : ℕ)
      (degree H (order i) : ℝ) ≤ ((n : ℝ) - rank) * p - ε * n * p ∨
      ∃ j : Fin n,
        (j.val + 1 : ℤ) = Int.floor ((n : ℝ) - rank - ε * n) ∧
        (degree H (order j) : ℝ) ≤ rank * p - ε * n * p

private def resilient {n : ℕ} (G : SimpleGraph (Fin n)) (p ε : ℝ) : Prop :=
  ∀ H : SimpleGraph (Fin n), H ≤ G → admissibleDeletion H p ε → (G \ H).IsHamiltonian

/-- The probability of resilience in the binomial random graph on n
labelled vertices, obtained by summing the probability of each good graph. -/
private noncomputable def resilienceProbability (n : ℕ) (p ε : ℝ) : ℝ := by
  classical
  exact ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => resilient G p ε),
    p ^ G.edgeSet.ncard * (1 - p) ^ (n.choose 2 - G.edgeSet.ncard)

/-- Conjecture 1.7 of https://arxiv.org/abs/1810.12433.
At edge probability at least C log(n) / n, shifted Chvátal-resilience for
Hamiltonicity holds asymptotically almost surely. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
        (∀ᶠ n : ℕ in atTop, C * Real.log (n : ℝ) / (n : ℝ) ≤ p n) →
          Tendsto (fun n => resilienceProbability n (p n) ε) atTop (𝓝 1) := by
  sorry

end OMA.S_arxiv_1810_12433
