import Mathlib.Analysis.Convex.Strict
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.Instances.Real.Lemmas

namespace OMA.S_arxiv_2603_00007

open scoped BigOperators
open Set

abbrev Space (d : ℕ) := Fin d → ℝ

/-- The integer span of a real basis, written as the image of the standard lattice. -/
def lattice {d : ℕ} (B : Space d ≃ₗ[ℝ] Space d) : Set (Space d) :=
  Set.range (fun z : Fin d → ℤ => B (fun i => (z i : ℝ)))

/-- The i-th successive minimum uses i+1 independent vectors at the
zero-based index i. -/
noncomputable def successiveMin {d : ℕ} (K L : Set (Space d)) (i : Fin d) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∃ v : Fin (i.val + 1) → Space d,
    LinearIndependent ℝ v ∧
      ∀ j, v j ∈ L ∧ ∃ x ∈ K, v j = r • x}

/-- Betke, Henk and Wills, Conjecture 2.1, including the strict convexity case. -/
theorem main :
    ∀ d : ℕ, 0 < d → ∀ (B : Space d ≃ₗ[ℝ] Space d) (K : Set (Space d)),
      IsCompact K → Convex ℝ K → (interior K).Nonempty →
      (∀ x ∈ K, -x ∈ K) →
      let points := (K ∩ lattice B).ncard
      let mins := successiveMin K (lattice B)
      ((points : ℤ) ≤ ∏ i : Fin d, Int.floor (2 / mins i + 1)) ∧
      (StrictConvex ℝ K →
        (points : ℤ) ≤ 2 * (∏ i : Fin d, Int.ceil (2 / mins i)) - 1) := by
  sorry

end OMA.S_arxiv_2603_00007
