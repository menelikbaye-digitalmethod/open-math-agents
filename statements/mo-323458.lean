import Mathlib

/-!
# The kernel of the map to the component group of a central quotient
Source: https://mathoverflow.net/questions/323458

The quotient map sends G onto H = G/Z. Its induced map to the component
group of H has kernel G⁰Z exactly when the inverse image of H⁰ consists
of the products of an element of G⁰ and an element of Z.

We state the group-topological argument using the properties of the
Zariski topology needed here. The identity component of an algebraic
group is open, translations on the quotient are continuous, and the
algebraic quotient map is open and surjective (on geometric points).
-/

namespace OMA.S_mo_323458

theorem main :
    ∀ {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
      (q : G →* H) (Z : Subgroup G),
      Z ≤ Subgroup.center G → MonoidHom.ker q = Z →
      Function.Surjective q → Continuous q → IsOpenMap q →
      IsOpen (connectedComponent (1 : G)) →
      (∀ g : G, Continuous fun x : G => g * x) → Continuous (Inv.inv : G → G) →
      (∀ h : H, Continuous fun x : H => h * x) →
      ∀ g : G, q g ∈ connectedComponent (1 : H) ↔
        ∃ c ∈ connectedComponent (1 : G), ∃ z ∈ Z, g = c * z := by
  sorry

end OMA.S_mo_323458
