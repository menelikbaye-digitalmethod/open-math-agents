import Mathlib

/-!
# Generalized linear periods on Jordan–Hölder constituents

Prem Dagar and Hariom Sharma,
*On Representations of GL_n(D) admitting a generalized linear period*, Lemma 2.5.
https://arxiv.org/abs/2609.34307

A nonzero linear form equivariant for a subgroup character passes to a constituent of
a finite-length representation. The group-algebra formulation works for every subgroup
and character, including the block diagonal subgroup and character of Lemma 2.5.
-/

namespace OMA.S_arxiv_2609_34307

def HasPeriod {G V : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] [Module (MonoidAlgebra ℂ G) V]
    (H : Subgroup G) (χ : H →* ℂˣ) : Prop :=
  ∃ f : V →ₗ[ℂ] ℂ, f ≠ 0 ∧
    ∀ (g : H) (v : V), f (MonoidAlgebra.single (g : G) (1 : ℂ) • v) = (χ g : ℂ) * f v

theorem main :
    ∀ {G V : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] [Module (MonoidAlgebra ℂ G) V] [IsScalarTower ℂ (MonoidAlgebra ℂ G) V]
    (H : Subgroup G) (χ : H →* ℂˣ),
    IsFiniteLength (MonoidAlgebra ℂ G) V → HasPeriod (V := V) H χ →
    ∃ s : CompositionSeries (Submodule (MonoidAlgebra ℂ G) V),
      s.head = ⊥ ∧ s.last = ⊤ ∧
      ∃ i : Fin s.length,
        HasPeriod (V := (s i.succ) ⧸ (s i.castSucc).comap (s i.succ).subtype) H χ := by
  sorry

end OMA.S_arxiv_2609_34307
