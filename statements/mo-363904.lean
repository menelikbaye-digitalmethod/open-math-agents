import Mathlib

/-!
# Interpolating between curves in different characteristics

Source: https://mathoverflow.net/questions/363904 (user158636, 2020-06-23; CC BY-SA).
Credit: @Toolbloxindex

For any two distinct primes and any positive integer genus, choose smooth proper geometrically connected curves of that genus over the respective prime fields. Is there a proper flat morphism $X\to\mathrm{Spec}\:\mathbb{Z}$ such that the fibers over $p$ and $q$ are isomorphic to the chosen curves?

Conventions: Primes are natural numbers and the genus parameter is a positive integer. Schemes are taken in universe zero, and the prime field of order p is ZMod p. A curve has topological Krull dimension one. Smoothness, properness, geometric connectedness, and flatness use the corresponding Mathlib morphism properties. Genus is the dimension over the prime field of the first Zariski cohomology of the structure sheaf, expressed by the cardinality p raised to the given genus. The fibers are scheme pullbacks along the maps induced by integer reduction, and their isomorphisms are in the corresponding categories of schemes over the prime fields.

Not stated here: The comments on weak approximation and the elliptic-curve example.
-/

namespace OMA.S_mo_363904

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- The structure sheaf with its rings of sections viewed as additive groups. -/
noncomputable def additiveStructureSheaf (C : Scheme.{0}) :
    TopCat.Sheaf AddCommGrpCat.{0} (C : TopCat) :=
  (sheafCompose (Opens.grothendieckTopology C)
    (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)).obj C.sheaf

/-- The genus criterion for a proper smooth geometrically connected curve over the prime field
of order p, using the cardinality of its first structure sheaf cohomology group. -/
def HasGenus (p : ℕ) (g : ℤ) (C : Scheme.{0}) : Prop :=
  Nat.card (Sheaf.H.{0, 0, 0, 0} (additiveStructureSheaf C) 1) = p ^ g.toNat

/-- The fiber of a scheme over the integers at the closed point given by a prime p. -/
noncomputable def fiberOverPrime {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℤ))
    (p : ℕ) : Over (Spec (CommRingCat.of (ZMod p))) :=
  Over.mk (pullback.snd f (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod p)))))

theorem main :
    ∀ (p q : ℕ) (_ : p.Prime) (_ : q.Prime) (_ : p ≠ q) (g : ℤ) (_ : 0 < g)
      (Cp : Scheme.{0}) (cp : Cp ⟶ Spec (CommRingCat.of (ZMod p)))
      (_ : Smooth cp) (_ : IsProper cp) (_ : GeometricallyConnected cp)
      (_ : topologicalKrullDim Cp = 1) (_ : HasGenus p g Cp)
      (Cq : Scheme.{0}) (cq : Cq ⟶ Spec (CommRingCat.of (ZMod q)))
      (_ : Smooth cq) (_ : IsProper cq) (_ : GeometricallyConnected cq)
      (_ : topologicalKrullDim Cq = 1) (_ : HasGenus q g Cq),
      ∃ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of ℤ)),
        IsProper f ∧ Flat f ∧
          Nonempty (fiberOverPrime f p ≅ Over.mk cp) ∧
          Nonempty (fiberOverPrime f q ≅ Over.mk cq) := by
  sorry

end OMA.S_mo_363904
