import FormalConjectures.ErdosProblems.«329»

/-!
# Reduction of Erdos329.erdos_329.variants.converse_implication

Separates the conjecture that Sidon upper density is bounded away from 1 (`H1`)
from the elementary `csSup` separation lemma (`H2`).
-/

-- Reduction Erdos329.erdos_329.variants.converse_implication.R1
-- Credit: @UCHAkerman

namespace OMA.R_Erdos329_erdos_329_variants_converse_implication_R1

def H1 : Prop :=
  ∃ c : ℝ, c < 1 ∧ ∀ A : Set ℕ, IsSidon A → Erdos329.sidonUpperDensity A ≤ c

def H2 : Prop :=
  ∀ (S : Set ℝ) (c : ℝ), S.Nonempty → c < 1 → (∀ x ∈ S, x ≤ c) → sSup S ≠ 1

theorem main : H1 → H2 → type_of% @Erdos329.erdos_329.variants.converse_implication := by
  rintro ⟨c, hc1, hle⟩ h2 hsup
  have hne : {Erdos329.sidonUpperDensity A | (A : Set ℕ) (_ : IsSidon A)}.Nonempty := by
    refine ⟨Erdos329.sidonUpperDensity ∅, ∅, ?_, rfl⟩
    intro a ha b hb c' hc' d hd _
    simp at ha
  have hmem : ∀ x ∈ {Erdos329.sidonUpperDensity A | (A : Set ℕ) (_ : IsSidon A)}, x ≤ c := by
    rintro x ⟨A, hA, rfl⟩
    exact hle A hA
  exact absurd hsup (h2 _ c hne hc1 hmem)

end OMA.R_Erdos329_erdos_329_variants_converse_implication_R1
