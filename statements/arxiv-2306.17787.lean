import Mathlib

namespace OMA.S_arxiv_2306_17787

/-- The multiplication and distinguished inverse satisfy the inverse monoid laws. -/
def InverseLaws (M : Type*) [Monoid M] [Inv M] : Prop :=
  (∀ x : M, x * x⁻¹ * x = x) ∧
  (∀ x : M, x⁻¹⁻¹ = x) ∧
  (∀ e f : M, e * e = e → f * f = f → e * f = f * e)

/-- Evaluate a word in generators and their distinguished inverses. -/
def wordValue {A M : Type*} [Monoid M] [Inv M]
    (g : A → M) (w : List (A × Bool)) : M :=
  (w.map fun (a, inv) => if inv then (g a)⁻¹ else g a).prod

/-- A presentation by signed words set equal to one. Only the universal property
for small inverse monoids is needed here. -/
def SpecialPresentation {A M : Type*} [Monoid M] [Inv M]
    (g : A → M) (rels : Set (List (A × Bool))) : Prop :=
  (∀ x : M, ∃ w : List (A × Bool), wordValue g w = x) ∧
  (∀ w ∈ rels, wordValue g w = 1) ∧
  (∀ (N : Type) [Monoid N] [Inv N], InverseLaws N →
    ∀ f : A → N, (∀ w ∈ rels, wordValue f w = 1) →
    ∃ F : M →* N, (∀ x : M, F (x⁻¹) = (F x)⁻¹) ∧ ∀ a, F (g a) = f a)

/-- Corollary 2.7 of Robert D. Gray and Mark Kambites, *Subgroups of E-unitary
and R1-injective special inverse monoids* (https://arxiv.org/abs/2306.17787).
Every element of a finite special inverse monoid is a unit, so the monoid
is a finite group. -/
theorem main :
    ∀ (A M : Type*) [Monoid M] [Inv M] [Finite M],
      InverseLaws M →
      ∀ (g : A → M) (rels : Set (List (A × Bool))), SpecialPresentation g rels →
        ∀ x : M, IsUnit x := by
  sorry

end OMA.S_arxiv_2306_17787
