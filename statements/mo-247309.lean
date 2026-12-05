import Mathlib

/-!
# An algebraically generated set of linear orders

Source: https://mathoverflow.net/questions/247309
Problem on MathOverflow (CC BY-SA 3.0).

Let S be the smallest class of linear orders (up to order isomorphism)
containing the one-point linear order and closed under:
- order reversal L^{-1} (OrderDual),
- binary sum L_1 + L_2 (lexicographic sum Sum.Lex),
- omega-sum sum_{n in omega} L_n (lexicographic sigma type Sigma.Lex).

By Hausdorff's theorem (1908; Rosenstein, Linear Orderings, Theorem 5.24),
a linear order belongs to S if and only if it is countable, nonempty, and
scattered (admits no order embedding of the rational numbers Q).
-/

namespace OMA.S_mo_247309

/-- The inductive class of linear orders generated from the one-point order
Unit under order reversal, binary lexicographic sum, and omega-indexed
lexicographic sum. -/
inductive Generated : (α : Type) → LinearOrder α → Prop
  | unit : Generated Unit inferInstance
  | dual {α : Type} [LinearOrder α] :
      Generated α inferInstance → Generated αᵒᵈ inferInstance
  | sum {α β : Type} [LinearOrder α] [LinearOrder β] :
      Generated α inferInstance → Generated β inferInstance →
      Generated (α ⊕ₗ β) inferInstance
  | omegaSum {α : ℕ → Type} [∀ n, LinearOrder (α n)] :
      (∀ n, Generated (α n) inferInstance) →
      Generated (Σₗ (n : ℕ), α n) inferInstance

/-- A linear order belongs to the class S if it is order-isomorphic to a
linear order in Generated. -/
def InS (L : Type) [LinearOrder L] : Prop :=
  ∃ (β : Type) (inst : LinearOrder β), Generated β inst ∧ Nonempty (L ≃o β)

/-- A linear order is scattered if the rational numbers do not order-embed into it. -/
def IsScattered (L : Type) [LinearOrder L] : Prop :=
  IsEmpty (ℚ ↪o L)

theorem main :
    ∀ (L : Type) [LinearOrder L],
      InS L ↔ (Countable L ∧ Nonempty L ∧ IsScattered L) := by
  sorry

end OMA.S_mo_247309
