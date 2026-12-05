import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Solvable

/-!
# Bounds on the derived subgroup when derived lengths agree

Source: https://mathoverflow.net/questions/342618/a-question-to-the-derived-length-in-modular-group-algebras

Read the final conjecture as applying to each of the two comparisons in
the post. Here the prime and finite coefficient field are fixed before the
bound is chosen; the bound is uniform over the finite p-groups and the two
comparisons. A separate bound for each comparison is equivalent, by taking
their maximum. The post does not specify an absolute bound independent of
the coefficient field and characteristic.
-/

namespace OMA.S_mo_342618

universe u v

/-- The augmentation sends each group element to 1 in the coefficient field. -/
noncomputable def augmentation (K : Type u) [Field K] (G : Type v) [Group G] :
    MonoidAlgebra K G →ₐ[K] K :=
  MonoidAlgebra.lift K K G (1 : G →* K)

/-- For a finite p-group in characteristic p the augmentation ideal is
the Jacobson radical. Thus the units of augmentation 1 are 1 + rad(K[G]). -/
noncomputable def normalizedUnits (K : Type u) [Field K] (G : Type v) [Group G] :
    Subgroup (MonoidAlgebra K G)ˣ :=
  (Units.map (augmentation K G).toMonoidHom).ker

/-- Group derived length, used here only for finite p-groups. -/
noncomputable def groupLength (G : Type*) [Group G] : ℕ :=
  sInf {n : ℕ | derivedSeries G n = ⊥}

noncomputable instance lieRingMonoidAlgebra (K : Type u) [Field K] (G : Type v) [Group G] :
    LieRing (MonoidAlgebra K G) := LieRing.ofAssociativeRing

noncomputable instance lieAlgebraMonoidAlgebra (K : Type u) [Field K] (G : Type v) [Group G] :
    LieAlgebra K (MonoidAlgebra K G) := LieAlgebra.ofAssociativeAlgebra

/-- The modular-group-algebra derived-subgroup bound conjecture. -/
theorem main :
    ∀ (p : ℕ) (_hp : p.Prime) (K : Type u) [Field K] [Finite K] [CharP K p],
      ∃ B : ℕ, ∀ (G : Type v) [Group G] [Finite G],
        IsPGroup p G → (∃ x y : G, x * y ≠ y * x) →
        (groupLength (normalizedUnits K G) = groupLength G ∨
          LieAlgebra.derivedLength K (MonoidAlgebra K (normalizedUnits K G)) =
            LieAlgebra.derivedLength K (MonoidAlgebra K G)) →
        Nat.card (commutator G) ≤ B := by
  sorry

end OMA.S_mo_342618
