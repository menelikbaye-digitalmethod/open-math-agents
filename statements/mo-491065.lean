import Mathlib

/-! A semantic counterexample for Jean Abou Samra's question, MathOverflow 491065
(2025-04-15, https://mathoverflow.net/questions/491065). The author credits Jean
Caspar for a syntactic counterexample. Here the formulas are instead values in a
finite chain, and the connectives are its ordinary Heyting operations. Contexts
are finite sets, not lists. We address the explicitly requested semantic
counterexample, not the accompanying historical question. -/
namespace OMA.S_mo_491065

abbrev Value := Fin 4
abbrev Consequence := Finset Value → Value → Prop

def implication (a b : Value) : Value := if a ≤ b then 3 else b

/-- All the source's natural deduction rules with the contextual axiom, but
without a separate weakening rule. -/
def Rules (E : Consequence) : Prop :=
  (∀ Γ a, a ∈ Γ → E Γ a) ∧
  (∀ Γ, E Γ 3) ∧
  (∀ Γ a, E Γ 0 → E Γ a) ∧
  (∀ Γ a b, E Γ (min a b) ↔ E Γ a ∧ E Γ b) ∧
  (∀ Γ a b, E Γ a → E Γ (max a b)) ∧
  (∀ Γ a b, E Γ b → E Γ (max a b)) ∧
  (∀ Γ a b c, E Γ (max a b) → E (insert a Γ) c → E (insert b Γ) c → E Γ c) ∧
  (∀ Γ a b, E (insert a Γ) b → E Γ (implication a b)) ∧
  (∀ Γ a b, E Γ a → E Γ (implication a b) → E Γ b)

theorem main : ∃ E : Consequence, Rules E ∧
    (∃ Γ a b, E Γ b ∧ ¬ E (insert a Γ) b) ∧
    (∃ a b c, E {a} b ∧ E {b} c ∧ ¬ E {a} c) := by sorry

end OMA.S_mo_491065
