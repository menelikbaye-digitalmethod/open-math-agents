import Mathlib

/-! Source: https://mathoverflow.net/questions/236941 -/

namespace OMA.S_mo_236941

/-- A length bound for the word metric, expressed before taking the
least length. The word multiplies the starting coset on the left. -/
def Reach {G : Type} [Group G] (S : Finset G) (H : Subgroup G) (r : ℕ)
    (a b : G ⧸ H) : Prop :=
  ∃ w : List G, w.length ≤ r ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod • a = b

/-- For nested subgroups, the natural projection is a quasi-isometry
exactly when the diameters of its fibers in the source word metric are
uniformly bounded. In the projection direction the distance never
increases. The other quasi-isometry inequality allows a multiplicative
constant A and additive constant B. -/
theorem main : ∀ (G : Type) [Group G] (S : Finset G)
    (H K : Subgroup G) (h : H ≤ K),
    (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    let p := Subgroup.quotientMapOfLE h
    Function.Surjective p ∧
      (∀ r a b, Reach S H r a b → Reach S K r (p a) (p b)) ∧
      ((∃ A B : ℕ, 1 ≤ A ∧
          ∀ r a b, Reach S K r (p a) (p b) → Reach S H (A * r + B) a b) ↔
        ∃ D : ℕ, ∀ a b, p a = p b → Reach S H D a b) := by sorry

end OMA.S_mo_236941
