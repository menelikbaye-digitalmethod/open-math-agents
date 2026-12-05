import Mathlib
/-! # Extending a representation to a finite little group
Source: https://mathoverflow.net/questions/114731

A counterexample in Q₈ × ℤ. The little group means the quotient of the
stabilizer by N (the stabilizer itself contains the infinite group N).
The finite-index central subgroup below is abelian; finite index implies
type I for a countable discrete group, and the trivial action on its dual
is regularly embedded. The central-commutator and finite-kernel conditions
below witness nilpotency of class at most two and finite derived subgroup.
-/
namespace OMA.S_mo_114731
abbrev Q := QuaternionGroup 2
abbrev G := Q × Multiplicative ℤ
def z : Q := QuaternionGroup.a 2
def N : Subgroup G where
  carrier := {g | g.1 = 1 ∨ g.1 = z}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    have h : ∀ a b : Q, (a = 1 ∨ a = z) → (b = 1 ∨ b = z) →
        (a * b = 1 ∨ a * b = z) := by decide
    exact h a.1 b.1 ha hb
  inv_mem' := by
    intro a ha
    have h : ∀ a : Q, (a = 1 ∨ a = z) → (a⁻¹ = 1 ∨ a⁻¹ = z) := by decide
    exact h a.1 ha
noncomputable def chi (n : N) : ℂ := if n.val.1 = 1 then 1 else -1
/-- Explicit counterexample: central finite-index N, a unitary character,
and no (ordinary) extension, even to a complex-valued multiplicative map.
The coset transversal is Q × {0}; the kernel of projection to ℤ is finite.
Centrality makes the stabilizer all of G. -/
theorem main :
    Infinite G ∧
    (∀ n : N, ∀ g : G, n.val * g = g * n.val) ∧
    (∀ g : G, ∃ q : Q, g * (q, 1)⁻¹ ∈ N) ∧
    (∀ g h : G, g * h * g⁻¹ * h⁻¹ ∈ N) ∧
    (∀ g h : G, (g * h * g⁻¹ * h⁻¹).2 = 1) ∧
    Finite {g : G // g.2 = 1} ∧
    chi 1 = 1 ∧
    (∀ n m : N, chi (n * m) = chi n * chi m) ∧
    (∀ n : N, ‖chi n‖ = 1) ∧
    ¬ ∃ f : G →* ℂ, ∀ n : N, f n.val = chi n := by sorry
end OMA.S_mo_114731
