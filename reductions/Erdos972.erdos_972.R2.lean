import FormalConjectures.ErdosProblems.«972»

/-! Reduction R2 of Erdős Problem 972 through simultaneous prime Diophantine approximation.  H1 is
the analytic core: produce infinitely many prime pairs `(p, q)` with `q ≤ α p < q + 1`.  H2 is
the elementary floor-characterization bridge turning those inequalities into the graph of the
Beatty-transformed prime set.  H3 is the set-theoretic projection step extracting infinitely
many distinct input primes. -/

namespace OMA.R_Erdos972_erdos_972_R2

/-- Simultaneous-prime Diophantine core: for every irrational `α > 1`, infinitely many pairs of
primes `(p, q)` satisfy the exact Beatty interval condition `q ≤ α p < q + 1`. -/
def H1 : Prop :=
  ∀ α : ℝ, 1 < α → Irrational α →
    ∃ S : Set (ℕ × ℕ), S.Infinite ∧ ∀ pq ∈ S,
      pq.1.Prime ∧ pq.2.Prime ∧
        (pq.2 : ℝ) ≤ α * pq.1 ∧ α * pq.1 < (pq.2 : ℝ) + 1

/-- Floor bridge: Beatty interval pairs form an infinite graph of the map
`p ↦ ⌊α p⌋₊` inside `primeSet α`. -/
def H2 : Prop :=
  (∀ α : ℝ, 1 < α → Irrational α →
    ∃ S : Set (ℕ × ℕ), S.Infinite ∧ ∀ pq ∈ S,
      pq.1.Prime ∧ pq.2.Prime ∧
        (pq.2 : ℝ) ≤ α * pq.1 ∧ α * pq.1 < (pq.2 : ℝ) + 1) →
  ∀ α : ℝ, 1 < α → Irrational α →
    ∃ T : Set (ℕ × ℕ), T.Infinite ∧ ∀ pq ∈ T,
      pq.1 ∈ Erdos972.primeSet α ∧ pq.2 = ⌊α * pq.1⌋₊

/-- Projection transfer: an infinite graph of the Beatty prime map has infinitely many distinct
first coordinates. -/
def H3 : Prop :=
  (∀ α : ℝ, 1 < α → Irrational α →
    ∃ T : Set (ℕ × ℕ), T.Infinite ∧ ∀ pq ∈ T,
      pq.1 ∈ Erdos972.primeSet α ∧ pq.2 = ⌊α * pq.1⌋₊) →
  ∀ α : ℝ, 1 < α → Irrational α → (Erdos972.primeSet α).Infinite

theorem main : H1 → H2 → H3 → type_of% @Erdos972.erdos_972 := by
  intro h1 h2 h3
  exact h3 (h2 h1)

end OMA.R_Erdos972_erdos_972_R2
