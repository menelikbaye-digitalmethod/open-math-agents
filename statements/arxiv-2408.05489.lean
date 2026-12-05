import Mathlib

namespace OMA.S_arxiv_2408_05489

structure Kei (X : Type) where
  op : X → X → X
  idem : ∀ x, op x x = x
  involution : ∀ x y, op x (op x y) = y
  distribute : ∀ x y z, op x (op y z) = op (op x y) (op x z)

def Kei.translation {X : Type} (K : Kei X) (x : X) : Equiv.Perm X :=
  ⟨K.op x, K.op x, K.involution x, K.involution x⟩

def Kei.inner {X : Type} (K : Kei X) : Subgroup (Equiv.Perm X) :=
  Subgroup.closure (Set.range K.translation)

def Kei.innerTranslation {X : Type} (K : Kei X) (x : X) : K.inner :=
  ⟨K.translation x, Subgroup.subset_closure ⟨x, rfl⟩⟩

structure Augmentation (X G : Type) [Group G] [MulAction G X] where
  element : X → G
  fixed : ∀ x, element x • x = x
  square : ∀ x, element x * element x = 1
  equivariant : ∀ g x, element (g • x) = g * element x * g⁻¹

/--
Ariel Davis and Tomer M. Schlank, *Arithmetic Kei Theory*, Proposition 2.11
(https://arxiv.org/abs/2408.05489).

A surjective kei morphism out of a concise augmented kei induces a unique
compatible group homomorphism to the target inner group, which is surjective.
-/
theorem main : ∀ (X Y G : Type) [Group G] [MulAction G X]
    (A : Augmentation X G) (K : Kei Y) (f : X → Y),
    Subgroup.closure (Set.range A.element) = ⊤ →
    Function.Surjective f →
    (∀ x y, f (A.element x • y) = K.op (f x) (f y)) →
    (∃! ρ : G →* K.inner,
      (∀ x, ρ (A.element x) = K.innerTranslation (f x)) ∧
      ∀ g x, (ρ g).val (f x) = f (g • x)) ∧
    ∀ ρ : G →* K.inner,
      (∀ x, ρ (A.element x) = K.innerTranslation (f x)) →
      Function.Surjective ρ := by sorry

end OMA.S_arxiv_2408_05489
