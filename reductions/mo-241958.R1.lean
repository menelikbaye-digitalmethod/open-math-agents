import OMAStatements.S_mo_241958

namespace OMA.R_mo_241958_R1

open OMA.S_mo_241958

/-- The local triangle test and its use after choosing longer cycles. -/
def H1 : Prop := recognitionLemmas

/-- Ports of the Hamiltonicity gadget and isolation of all added triangles. -/
def H2 : Prop := hardnessLemmas

/-- Formalize the polynomial algorithm and the many-one reduction for the
two explicit subfamilies from their respective local graph certificates. -/
def H3 : Prop :=
  (recognitionLemmas → ∀ B, InP (factorLanguage (boundedExceptional B))) ∧
  (hardnessLemmas → ∀ t, 1 ≤ t → NPComplete (factorLanguage (trianglesAndOne t)))

/-- The remaining dichotomy after the two contributions above. Equality of
languages treats rules agreeing on all valid instances as the same case. -/
def H4 : Prop :=
  ∀ F : TypeFamily, InP (typeLanguage F) →
    (∀ B, factorLanguage F ≠ factorLanguage (boundedExceptional B)) →
    (∀ t, 1 ≤ t → factorLanguage F ≠ factorLanguage (trianglesAndOne t)) →
    InP (factorLanguage F) ∨ NPComplete (factorLanguage F)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_241958.main := by
  intro h1 h2 h3 h4 F hF
  classical
  by_cases easy : ∃ B, factorLanguage F = factorLanguage (boundedExceptional B)
  · obtain ⟨B,hB⟩ := easy
    rw [hB]
    exact Or.inl (h3.1 h1 B)
  by_cases hard : ∃ t, 1 ≤ t ∧ factorLanguage F = factorLanguage (trianglesAndOne t)
  · obtain ⟨t,ht,he⟩ := hard
    rw [he]
    exact Or.inr (h3.2 h2 t ht)
  exact h4 F hF (fun B h => easy ⟨B,h⟩) (fun t ht h => hard ⟨t,ht,h⟩)

end OMA.R_mo_241958_R1
