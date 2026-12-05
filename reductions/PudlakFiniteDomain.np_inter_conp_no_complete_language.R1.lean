import FormalConjectures.Paper.PudlakFiniteDomainConjectures

-- Reduction PudlakFiniteDomain.np_inter_conp_no_complete_language.R1
-- Credit: @perturbedmuffin

/-!
# Disjoint coNP pairs and their separators

A complete language in NP ∩ coNP would yield a complete disjoint coNP pair
as soon as each disjoint coNP pair has a separator in NP ∩ coNP. For a
source pair, a reduction of the separator to the candidate language maps
the two parts into the candidate and its complement. This separates the
disjoint-pair completeness question from the coNP separation property.
-/

namespace OMA.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R1

open ComplexityTheory PudlakFiniteDomain

/-- No disjoint coNP pair is complete under polynomial-time pair reductions. -/
def H1 : Prop :=
  ¬ ∃ U V : DecisionProblem, U ∈ coNP ∧ V ∈ coNP ∧ (∀ x, ¬ (U x ∧ V x)) ∧
    ∀ A B : DecisionProblem, A ∈ coNP → B ∈ coNP → (∀ x, ¬ (A x ∧ B x)) →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧
        (∀ x, A x → U (f x)) ∧ (∀ x, B x → V (f x))

/-- Every disjoint coNP pair has a separator in NP ∩ coNP. -/
def H2 : Prop :=
  ∀ A B : DecisionProblem, A ∈ coNP → B ∈ coNP → (∀ x, ¬ (A x ∧ B x)) →
    ∃ S : DecisionProblem, S ∈ NP ∩ coNP ∧
      (∀ x, A x → S x = true) ∧ (∀ x, B x → S x = false)

theorem main : H1 → H2 → type_of% @PudlakFiniteDomain.np_inter_conp_no_complete_language := by
  intro h1 h2
  rintro ⟨L, hL⟩
  apply h1
  refine ⟨L, Lᶜ, hL.1.2, ?_, ?_, ?_⟩
  · change (Lᶜ)ᶜ ∈ NP
    simpa only [compl_compl] using hL.1.1
  · rintro x ⟨hx, hnx⟩
    change (!(L x)) = true at hnx
    simp [hx] at hnx
  · intro A B hA hB hAB
    obtain ⟨S, hS, hpos, hneg⟩ := h2 A B hA hB hAB
    obtain ⟨f, hf, heq⟩ := hL.2 S hS
    refine ⟨f, hf, ?_, ?_⟩
    · intro x hx
      rw [← heq x]
      exact hpos x hx
    · intro x hx
      change (!(L (f x))) = true
      rw [← heq x, hneg x hx]
      rfl

end OMA.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R1
