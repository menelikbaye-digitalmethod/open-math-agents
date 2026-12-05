import Mathlib.Algebra.Group.End
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Group

namespace OMA.S_arxiv_2207_03642

def isCocycle {M J : Type*} [Mul M] [Mul J] [TopologicalSpace M] [TopologicalSpace J]
    (action : M → J → J) (σ : M → J) : Prop :=
  Continuous σ ∧ ∀ g h, σ (g * h) = σ g * action g (σ h)

def twist {M J : Type*} [Group J] (action : M → J → J) (σ : M → J) (g : M) (x : J) : J :=
  σ g * action g x * (σ g)⁻¹

-- arXiv:2207.03642, Section 2.2.2 and Lemma 2.2.1(1).
-- The twist bijection is expressed on continuous cocycles by its membership criterion.
theorem main : ∀ {M J : Type*} [Group M] [Group J]
    [TopologicalSpace M] [TopologicalSpace J] [IsTopologicalGroup J]
    (action : M →* MulAut J) (σ τ : M → J)
    (hσ : isCocycle (fun g => action g) σ),
    (isCocycle (twist (fun g => action g) σ) τ ↔
      isCocycle (fun g => action g) (fun g => τ g * σ g)) ∧
    twist (twist (fun g => action g) σ) τ =
      twist (fun g => action g) (fun g => τ g * σ g) := by
  sorry

end OMA.S_arxiv_2207_03642
