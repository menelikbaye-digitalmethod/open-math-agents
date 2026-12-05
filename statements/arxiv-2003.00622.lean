import Mathlib

/-! Füredi, Jiang, Kostochka, Mubayi and Verstraëte,
*Extremal problems for hypergraph blowups of trees*, Conjecture 2.
Source: arXiv:2003.00622 and SIAM J. Discrete Math. 37 (2023), p. 2400. -/

namespace OMA.S_arxiv_2003_00622

/-- A copy of the (a,b)-blowup of a path with ℓ edges uses ℓ+1 pairwise
disjoint vertex sets. Starting from index zero, they alternate in size
between a and b. Each union of two consecutive sets must be an edge. -/
def containsPath {n : ℕ} (H : Finset (Finset (Fin n))) (ℓ a b : ℕ) : Prop :=
  ∃ A : Fin (ℓ + 1) → Finset (Fin n),
    (∀ i, (A i).card = if i.val % 2 = 0 then a else b) ∧
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    (∀ i : Fin ℓ, A i.castSucc ∪ A i.succ ∈ H)

/-- The largest size of a family of (a+b)-subsets of an n-element ground
set that contains no copy of the specified path. -/
noncomputable def turanNumber (n ℓ a b : ℕ) : ℕ := by
  classical
  let edges := (Finset.univ : Finset (Fin n)).powersetCard (a + b)
  exact (edges.powerset.filter (fun H => ¬ containsPath H ℓ a b)).sup Finset.card

/-- Number of r-subsets of [n] meeting its first t points, the size of
the source's family Ψₜ(n,r). -/
def crosscutSize (n r t : ℕ) : ℕ :=
  n.choose r - (n - t).choose r

/-- Conjecture 2. For even path length 2k and a ≤ b, the size of Ψ_{k−1}
gives the asymptotic Turán number. Both endpoint sets have size a. -/
theorem main :
    ∀ (a b k : ℕ), 1 ≤ a → 1 ≤ b → 3 ≤ a + b → a ≤ b → 2 ≤ k →
      Filter.Tendsto
        (fun n : ℕ => (turanNumber n (2 * k) a b : ℝ) / crosscutSize n (a + b) (k - 1))
        Filter.atTop (nhds 1) := by
  sorry

end OMA.S_arxiv_2003_00622
