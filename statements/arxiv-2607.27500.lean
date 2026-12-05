import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.PGroup
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Instances.Real.Lemmas

namespace OMA.S_arxiv_2607_27500

/-- The nontrivial elementary abelian p-subgroups, with vertices
ordered by inclusion of the underlying subgroups. -/
abbrev Vertex (p : ℕ) (G : Type) [Group G] :=
  {E : Subgroup G // E ≠ ⊥ ∧
    (∀ x y : E, x * y = y * x) ∧ (∀ x : E, x ^ p = 1)}

/-- The geometric realization of the order complex, in barycentric
coordinates. Positive coordinates are supported on a chain. -/
noncomputable def realization (p : ℕ) (G : Type) [Group G] [Finite G] :
    Set (Vertex p G → ℝ) :=
  letI : Finite (Subgroup G) :=
    Finite.of_injective (fun E : Subgroup G => (E : Set G)) SetLike.coe_injective
  letI := Fintype.ofFinite (Vertex p G)
  {w | (∀ E, 0 ≤ w E) ∧ (∑ E, w E) = 1 ∧
    ∀ E F : Vertex p G, w E ≠ 0 → w F ≠ 0 → E.val ≤ F.val ∨ F.val ≤ E.val}

/-- Quillen, Conjecture 2.9, in its original contractibility formulation. -/
theorem main :
    ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G],
      ContractibleSpace (realization p G) →
        ∃ P : Subgroup G, P ≠ ⊥ ∧ P.Normal ∧ IsPGroup p P := by
  sorry

end OMA.S_arxiv_2607_27500
