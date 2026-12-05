import Mathlib

/-!
# Orders with a unique group with integral character table

Source: https://mathoverflow.net/questions/314539
Credit: @petepp2

A finite group is rational (has an integral character table) if every element `g` is conjugate to
`g^k` for every `k` coprime to the order of `g`. Call `n` special if, up to isomorphism, exactly one
group of order `n` is rational. The known special numbers start `1, 2, 4, 6, 12, 18, 54, 120`. Are
there infinitely many special numbers?

We state the positive answer.
-/

namespace OMA.S_mo_314539

/-- `G` is a rational group. -/
def IsRational (G : Type) [Group G] : Prop :=
  ∀ (g : G) (k : ℕ), Nat.Coprime k (orderOf g) → IsConj (g ^ k) g

/-- Exactly one rational group of order `n` exists, up to isomorphism. -/
def Special (n : ℕ) : Prop :=
  (∃ (G : Type) (_ : Group G) (_ : Fintype G), Fintype.card G = n ∧ IsRational G) ∧
  ∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H], Fintype.card G = n →
    Fintype.card H = n → IsRational G → IsRational H → Nonempty (G ≃* H)

/-- MathOverflow 314539: there are infinitely many special numbers. -/
theorem main : Set.Infinite {n : ℕ | Special n} := by
  sorry

end OMA.S_mo_314539
