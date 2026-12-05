import Mathlib

namespace OMA.S_arxiv_2610_22151

open scoped BigOperators

private abbrev Rows (n : ℕ) := Fin n → ℕ

private abbrev Boxes {n : ℕ} (shape : Rows n) :=
  {b : Fin n × Fin n // b.2.val < shape b.1}

private abbrev Tabloid (n : ℕ) := Fin n → Fin n

private def isPartition {n : ℕ} (shape : Rows n) : Prop :=
  Antitone shape ∧ (∑ i, shape i) = n

private def dominates {n : ℕ} (σ τ : Rows n) : Prop :=
  ∀ r : ℕ, (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.val < r), τ i) ≤
    ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.val < r), σ i

/-- A tabloid records the row occupied by each label. The signed column
stabilizer sum of the tabloid of a tableau gives its polytabloid. -/
private noncomputable def polytabloid {n : ℕ} {shape : Rows n}
    (T : Boxes shape ≃ Fin n) : Tabloid n → ℝ := by
  classical
  let row (i : Fin n) := (T.symm i).val.1
  let col (i : Fin n) := (T.symm i).val.2
  exact fun tab => ∑ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun g => ∀ i, col (g i) = col i),
    if tab = (fun i => row (g.symm i)) then (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) else 0

/-- The tabloid permutation representation uses the delta-function
basis. Polytabloids lie in the subspace of tabloids of the right shape. -/
private noncomputable def specht {n : ℕ} (shape : Rows n) : Submodule ℝ (Tabloid n → ℝ) :=
  Submodule.span ℝ (Set.range (fun T : Boxes shape ≃ Fin n => polytabloid T))

private noncomputable def energy {n : ℕ} (w : Fin n → Fin n → ℝ)
    (x : Tabloid n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
    w i j * ∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ Equiv.swap i j))

/-- The smallest eigenvalue is the infimum of the Rayleigh quotient
on the nonzero vectors of the Specht module. -/
private noncomputable def minEigenvalue {n : ℕ} (shape : Rows n)
    (w : Fin n → Fin n → ℝ) : ℝ :=
  sInf {r | ∃ x ∈ specht shape, x ≠ 0 ∧ r = energy w x / (∑ tab : Tabloid n, (x tab) ^ 2)}

/-- Alon, arXiv:2610.22151, Conjecture 1.5, in the form of (2)
(https://arxiv.org/html/2610.22151).
For every nonnegative weighted graph, the minimal eigenvalue on the
Specht module of `τ` is at least two thirds of that on the module of
`σ` whenever `σ` dominates `τ` and `σ` has more than one row. -/
theorem main :
    ∀ (n : ℕ) (σ τ : Rows n), isPartition σ → isPartition τ →
      (∃ i : Fin n, 0 < i.val ∧ 0 < σ i) → dominates σ τ →
      ∀ w : Fin n → Fin n → ℝ, (∀ i j, i < j → 0 ≤ w i j) →
        (2 / 3 : ℝ) * minEigenvalue σ w ≤ minEigenvalue τ w := by
  sorry

end OMA.S_arxiv_2610_22151
