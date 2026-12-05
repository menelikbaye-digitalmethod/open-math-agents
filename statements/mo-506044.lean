import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Bounds.Basic

/-!
# Sharp fourth-moment inequality for sums of pair weights

Source: https://mathoverflow.net/questions/506044
Credit: @SantaDemolisher

We state Brendan McKay's proposed form of an optimizer. The sharp constant is
the ratio for some choice of a vertex subset and two real weights. Requiring
a positive second moment makes that ratio well-defined. Values of a weight
function on sets other than pairs are never used. The decimal illustration
in the source is a numerical approximation.
-/

namespace OMA.S_mo_506044

noncomputable def moment {v : ℕ} (k p : ℕ) (weight : Finset (Fin v) → ℝ) : ℝ :=
  ∑ W ∈ (Finset.univ : Finset (Fin v)).powersetCard k,
    (∑ e ∈ W.powersetCard 2, weight e) ^ p

def admissible (v k : ℕ) : Set ℝ :=
  {c | ∀ weight : Finset (Fin v) → ℝ,
    moment k 4 weight ≤ c * (moment k 2 weight) ^ 2}

def twoClass {v : ℕ} (A : Finset (Fin v)) (α β : ℝ) (e : Finset (Fin v)) : ℝ :=
  if e ⊆ A then 1 else if Disjoint e A then β else α

theorem main : ∀ v k : ℕ, 2 ≤ k → k ≤ v →
    ∃ (A : Finset (Fin v)) (α β : ℝ),
      0 < moment k 2 (twoClass A α β) ∧
      IsLeast (admissible v k)
        (moment k 4 (twoClass A α β) / (moment k 2 (twoClass A α β)) ^ 2) := by
  sorry

end OMA.S_mo_506044
