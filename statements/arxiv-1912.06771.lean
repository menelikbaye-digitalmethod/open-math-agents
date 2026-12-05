import Mathlib

namespace OMA.S_arxiv_1912_06771

open Filter Topology
open scoped BigOperators

def nodeCount (d h : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (h + 1), d ^ i

/-- In breadth-first order, the edge indexed by a nonroot vertex has
parent index `(v - 1) / d`. -/
def parent {n : ℕ} (d : ℕ) (v : Fin n) : Fin n :=
  ⟨(v.val - 1) / d, lt_of_le_of_lt
    ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) v.isLt⟩

/-- The lazy interchange transition matrix. A state maps positions to cards.
Each nonroot vertex indexes one uniformly sampled edge. -/
noncomputable def transition (d h : ℕ) :
    Matrix (Equiv.Perm (Fin (nodeCount d h))) (Equiv.Perm (Fin (nodeCount d h))) ℝ :=
  fun σ τ =>
    (if σ = τ then (1 : ℝ) / 2 else 0) +
      (∑ v : Fin (nodeCount d h),
        if v.val ≠ 0 ∧ (Equiv.swap v (parent d v)).trans σ = τ then (1 : ℝ) else 0) /
        (2 * ((nodeCount d h : ℝ) - 1))

/-- Total variation distance from the identity start to the uniform distribution. -/
noncomputable def totalVariation (d h t : ℕ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin (nodeCount d h)),
    |(transition d h ^ t) (Equiv.refl _) σ - 1 / ((nodeCount d h).factorial : ℝ)|) / 2

noncomputable def mixingTime (d h : ℕ) (ε : ℝ) : ℕ :=
  sInf {t | totalVariation d h t ≤ ε}

/-- The conjectured total variation cutoff time after Theorem 1.2.
For each fixed arity, the ratio tends to one for every mixing threshold.
Source: https://arxiv.org/html/1912.06771 -/
theorem main :
    ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun h : ℕ =>
        let n : ℝ := nodeCount d h
        (mixingTime d h ε : ℝ) / (n ^ 2 * Real.log n / ((d : ℝ) - 1))) atTop (𝓝 1) := by
  sorry

end OMA.S_arxiv_1912_06771
