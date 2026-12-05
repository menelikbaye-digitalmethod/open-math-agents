import Mathlib

/-! # Dependent Choice and Epistemological Justification: Munchausen's Trilemma in Not-DC Models?
Source: https://mathoverflow.net/questions/488289

The mathematical issue is whether having no infinite branch is the same as
well-foundedness. The tree edges below point from a child to its parent, so
`Acc` tests for well-foundedness in the direction of successive justifications.
The second conjunct keeps dependent choice explicit: the branch principle for
rooted pruned trees of height ω is exactly dependent choice.
-/

namespace OMA.S_mo_488289

universe u

def DependentChoice : Prop :=
  ∀ (α : Type u) (r : α → α → Prop), (∀ x, ∃ y, r x y) →
    ∀ a : α, ∃ f : ℕ → α, f 0 = a ∧ ∀ n, r (f n) (f (n + 1))

def Pruned {T : ℕ → Type u} (parent : ∀ n, T (n + 1) → T n) : Prop :=
  ∀ n (x : T n), ∃ y : T (n + 1), parent n y = x

def Child {T : ℕ → Type u} (parent : ∀ n, T (n + 1) → T n)
    (y x : Sigma T) : Prop :=
  ∃ (n : ℕ) (z : T (n + 1)), y = ⟨n + 1, z⟩ ∧ x = ⟨n, parent n z⟩

theorem main :
    (∀ (T : ℕ → Type u) (parent : ∀ n, T (n + 1) → T n),
      Pruned parent → ∀ x : Sigma T, ¬ Acc (Child parent) x) ∧
    (DependentChoice.{u} ↔
      ∀ (T : ℕ → Type u) (parent : ∀ n, T (n + 1) → T n) (root : T 0),
        (∀ t : T 0, t = root) → Pruned parent →
        ∃ b : ∀ n, T n, b 0 = root ∧ ∀ n, parent n (b (n + 1)) = b n) := by
  sorry

end OMA.S_mo_488289
