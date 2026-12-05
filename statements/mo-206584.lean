import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Splitting a finitely generated CSA group over an infinitely generated abelian subgroup

Source: Hao, https://mathoverflow.net/questions/206584 (CC BY-SA 3.0).
This is Question 1, in its Bass–Serre tree formulation. There is one orbit of unoriented edges, no edge inversions, and no global fixed vertex. The subgroup is the stabilizer of a chosen edge.
-/

namespace OMA.S_mo_206584

def abelian {G : Type} [Group G] (A : Subgroup G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a * b = b * a

def csa (G : Type) [Group G] : Prop :=
  ∀ A : Subgroup G, abelian A → (∀ B : Subgroup G, abelian B → A ≤ B → B ≤ A) →
    ∀ g : G, g ∉ A → ∀ a ∈ A, g * a * g⁻¹ ∈ A → a = 1

def fg {G : Type} [Group G] (A : Subgroup G) : Prop :=
  ∃ S : Finset G, Subgroup.closure (S : Set G) = A

theorem main : ∃ (G : Type) (_ : Group G), fg (⊤ : Subgroup G) ∧ csa G ∧
    ∃ (V : Type) (T : SimpleGraph V) (ρ : G →* Equiv.Perm V) (u v : V),
      T.IsTree ∧ T.Adj u v ∧
      (∀ g x y, T.Adj x y ↔ T.Adj (ρ g x) (ρ g y)) ∧
      (∀ x y, T.Adj x y → ∃ g, (ρ g u = x ∧ ρ g v = y) ∨ (ρ g u = y ∧ ρ g v = x)) ∧
      (∀ g, ¬(ρ g u = v ∧ ρ g v = u)) ∧ (∀ x, ∃ g, ρ g x ≠ x) ∧
      ∃ A : Subgroup G, (∀ g, g ∈ A ↔ ρ g u = u ∧ ρ g v = v) ∧
        abelian A ∧ ¬fg A := by
  sorry

end OMA.S_mo_206584
