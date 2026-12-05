import Mathlib

/-!
# Distal actions on coset spaces
Source: https://mathoverflow.net/questions/225438
Credit: @Aryan-Poonacha
To show $H$ acts distally on $G/K$, is it enough to show that no $H$-orbit accumulates at the trivial coset?
The extension and Ellis semigroup questions are left out. L is immaterial to this
first ask and may be taken trivial. The question had no accepted answer on
2026-11-29 UTC. The answer and proof here are this submission's own.
The trivial coset is tested against orbits of other cosets. Distality uses joint orbit closure in the product topology.
-/
namespace OMA.S_mo_225438

theorem main :
    ¬ (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [T2Space G] [LocallyCompactSpace G] (H : Subgroup (MulAut G)) (K : Subgroup G),
        let q : G → G ⧸ K := Quotient.mk _
        (∀ h : H, Continuous (fun x : G => (h : MulAut G) x)) →
        IsClosed (K : Set G) →
        (∀ h : H, ∀ k : K, (h : MulAut G) (k : G) ∈ K) →
        (∀ x : G, x ∉ K → q 1 ∉ closure (Set.range (fun h : H => q ((h : MulAut G) x)))) →
        ∀ (x y : G) (z : G ⧸ K),
          (z, z) ∈ closure (Set.range (fun h : H =>
            (q ((h : MulAut G) x), q ((h : MulAut G) y)))) →
          q x = q y) := by
  sorry

end OMA.S_mo_225438
