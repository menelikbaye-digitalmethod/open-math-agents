import Mathlib

/-!
# Minimum induced subtree cover number in a random graph

Source: https://mathoverflow.net/questions/443702
Credit: @leyanpan

The question asks for the typical order of the smallest partition of the
edge set into induced trees. The closing observation gives the proposed
scale p n² / log n. We formulate matching lower and upper bounds with high
probability for each fixed edge probability strictly between zero and one.
-/

namespace OMA.S_mo_443702

open Filter
open scoped Topology

/-- Every selected vertex set induces a tree. Each edge of G belongs to
exactly one of those induced trees. Different trees may share vertices. -/
def TreePartition {n : ℕ} (G : SimpleGraph (Fin n)) (P : Finset (Finset (Fin n))) : Prop :=
  (∀ S ∈ P, (G.induce (S : Set (Fin n))).IsTree) ∧
    ∀ u v, G.Adj u v → ∃! S, S ∈ P ∧ u ∈ S ∧ v ∈ S

noncomputable def stc {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ P : Finset (Finset (Fin n)), TreePartition G P ∧ P.card = k}

/-- With high probability the minimum number of induced trees has order
p n² / log n, allowing the positive constants to depend on the fixed p. -/
theorem main : ∀ (p : Set.Icc (0 : ℝ) 1), 0 < p.val → p.val < 1 →
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      Tendsto (fun n : ℕ => (SimpleGraph.binomialRandom (Fin n) p)
        {G | c * (p.val * (n : ℝ)^2 / Real.log n) ≤ (stc G : ℝ) ∧
          (stc G : ℝ) ≤ C * (p.val * (n : ℝ)^2 / Real.log n)})
        atTop (𝓝 1) := by
  sorry

end OMA.S_mo_443702
