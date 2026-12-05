import Mathlib

namespace OMA.S_arxiv_2605_12793

universe u

variable {G : Type u} [Group G]

def letterValue {a : ℕ} (presentation : FreeGroup (Fin a) →* G) (letter : Fin a × Bool) : G :=
  let generator := presentation (FreeGroup.of letter.1)
  if letter.2 then generator else generator⁻¹

noncomputable def cogrowthSeries {a : ℕ} (presentation : FreeGroup (Fin a) →* G) :
    PowerSeries ℚ := by
  classical
  exact PowerSeries.mk fun n =>
    ((Finset.univ.filter fun word : Fin n → Fin a × Bool =>
      (List.ofFn fun i => letterValue presentation (word i)).prod = 1).card : ℚ)

def VirtuallyFree (G : Type u) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧
    ∃ generators : Type u, Nonempty (H ≃* FreeGroup generators)

/-- The algebraic cogrowth characterization of virtually free groups, Conjecture 1.2. -/
theorem main :
    ∀ (G : Type u) [Group G] (a : ℕ) (presentation : FreeGroup (Fin a) →* G),
      Function.Surjective presentation →
        (IsAlgebraic (Polynomial ℚ) (cogrowthSeries presentation) ↔ VirtuallyFree G) := by
  sorry

end OMA.S_arxiv_2605_12793
