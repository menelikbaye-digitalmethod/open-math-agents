import Mathlib

namespace OMA.S_mo_314606

universe u v w

/-- The Baer correspondence gives a global logarithm for a class-at-most-two group
whose center is uniquely 2-divisible. It carries commutators to Lie brackets and
satisfies the class-two Baker–Campbell–Hausdorff product formula. -/
def HasBaerLog (G : Type u) [Group G] : Prop :=
  ∃ (L : Type u) (_ : LieRing L) (log : G ≃ L),
    log 1 = 0 ∧
    (∀ x y : G, log (commutatorElement.bracket x y) = ⁅log x, log y⁆) ∧
    ∀ (x y : G) (c : Subgroup.center G), (c : G) ^ 2 = commutatorElement.bracket x y →
      log (x * y) = log x + log y + log c

/-- Dual-number points of the automorphism functor lying over the identity.
Fixing ε expresses linearity over the dual numbers of the base. -/
def InfAut (k : Type v) (A : Type w) [CommRing k] [CommRing A] [Algebra k A] :=
  {f : DualNumber A ≃ₐ[k] DualNumber A //
    f DualNumber.eps = DualNumber.eps ∧ ∀ z, (f z).fst = z.fst}

/-- Two algebraic tangent constructions. The second applies in particular to
absolute derivations of any commutative local ring by taking the base to be ℤ.
The coordinate formula specifies both first-order exponential and logarithm,
and composition of infinitesimal automorphisms corresponds to addition. -/
theorem main :
    (∀ (G : Type u) [Group G],
      (∀ x y : G, commutatorElement.bracket x y ∈ Subgroup.center G) →
      Function.Bijective (fun c : Subgroup.center G => c ^ 2) → HasBaerLog G) ∧
    (∀ (k : Type v) (A : Type w) [CommRing k] [CommRing A] [Algebra k A],
      ∃ exp : Derivation k A A ≃ InfAut k A,
        (∀ (D : Derivation k A A) (z : DualNumber A),
          ((exp D).val z).snd = z.snd + D z.fst) ∧
        ∀ D E, (exp (D + E)).val = (exp D).val * (exp E).val) := by
  sorry

end OMA.S_mo_314606
