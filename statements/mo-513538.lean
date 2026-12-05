import Mathlib

/-!
# A universal homogeneous intersection-closed family of finite sets

Source: https://mathoverflow.net/questions/513538
Credit: @Ajaypal260

The ground set of each finite family is finite. This is the intended finite
interpretation in the question about extending point bijections. A finite
family has an empty set, is closed under intersections, and contains its
whole ground set. Embeddings identify a whole principal family and are
induced by bijections of the underlying points. Finite ground sets are
represented by finite subsets of the natural numbers.

The universal family constructed on the natural numbers has cofinal
finite ground sets, so the union of its members is the whole atom space.
Its automorphisms are represented by permutations of those atoms.
-/

namespace OMA.S_mo_513538

/-- An intersection-closed family on the finite ground set `A`. -/
structure Family (A : Finset ℕ) where
  members : Finset (Finset ℕ)
  empty_mem : ∅ ∈ members
  ground_mem : A ∈ members
  subset_ground : ∀ {S}, S ∈ members → S ⊆ A
  inter_mem : ∀ {S T}, S ∈ members → T ∈ members → S ∩ T ∈ members

/-- Identify two principal families by a bijection on the points of their anchors. -/
structure LocalIso (F G : Set (Finset ℕ)) (A B : Finset ℕ) where
  pointMap : ℕ → ℕ
  bijOn : Set.BijOn pointMap (A : Set ℕ) (B : Set ℕ)
  mem_iff : ∀ S : Finset ℕ, S ⊆ A → (S ∈ F ↔ S.image pointMap ∈ G)

/-- An intersection-closed countable family with universality, extension, and homogeneity. -/
theorem main :
    ∃ U : Set (Finset ℕ),
      U.Countable ∧ ∅ ∈ U ∧ (∀ S ∈ U, ∀ T ∈ U, S ∩ T ∈ U) ∧
      (∀ (A : Finset ℕ) (F : Family A),
        ∃ B ∈ U, Nonempty (LocalIso (F.members : Set (Finset ℕ)) U A B)) ∧
      (∀ (A : Finset ℕ) (F : Family A) (S : Finset ℕ), S ∈ F.members →
        ∀ B ∈ U, ∀ f : LocalIso (F.members : Set (Finset ℕ)) U S B,
          ∃ C ∈ U, ∃ g : LocalIso (F.members : Set (Finset ℕ)) U A C,
            Set.EqOn g.pointMap f.pointMap (S : Set ℕ)) ∧
      (∀ A ∈ U, ∀ B ∈ U, ∀ f : LocalIso U U A B,
        ∃ σ : Equiv.Perm ℕ,
          Set.EqOn σ f.pointMap (A : Set ℕ) ∧
          ∀ S : Finset ℕ, S ∈ U ↔ S.image σ ∈ U) := by
  sorry

end OMA.S_mo_513538
