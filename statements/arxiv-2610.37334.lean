import Mathlib

namespace OMA.S_arxiv_2610_37334

universe u

variable {G : Type u} [Group G]

def HasFinitePresentation (G : Type u) [Group G] : Prop :=
  ∃ (a : ℕ) (relations : Finset (FreeGroup (Fin a))) (presentation : FreeGroup (Fin a) →* G),
    Function.Surjective presentation ∧
      presentation.ker = Subgroup.normalClosure (relations : Set (FreeGroup (Fin a)))

def VirtuallyAbelian (G : Type u) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ a b : H, a * b = b * a

noncomputable def classesOfWords (S : Finset G) (n : ℕ) : Finset (ConjClasses G) := by
  classical
  exact Finset.univ.image fun word : Fin n → ↥S =>
    ConjClasses.mk (List.ofFn fun i => (word i).val).prod

noncomputable def conjugacyGrowth (S : Finset G) : PowerSeries ℚ := by
  classical
  exact PowerSeries.mk fun n =>
    ((Finset.range (n + 1)).biUnion (classesOfWords S)).card

def RationalSeries (F : PowerSeries ℚ) : Prop :=
  ∃ p q : Polynomial ℚ, q ≠ 0 ∧
    algebraMap (Polynomial ℚ) (PowerSeries ℚ) q * F =
      algebraMap (Polynomial ℚ) (PowerSeries ℚ) p

/-- Rationality of conjugacy growth for finitely presented groups. -/
theorem main :
    ∀ (G : Type u) [Group G], HasFinitePresentation G →
      ∀ S : Finset G, (∀ a ∈ S, a⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
        (RationalSeries (conjugacyGrowth S) ↔ VirtuallyAbelian G) := by
  sorry

end OMA.S_arxiv_2610_37334
