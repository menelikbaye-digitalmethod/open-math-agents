import Mathlib

/-!
# The Euler element of a commutative Frobenius algebra

Jiancai Sun and Ruochen Yang, *Classification and C₂-cofiniteness of rational
vertex operator algebras generated in low conformal weights*, Lemma 3.9.
https://arxiv.org/abs/2611.06983

The Euler element is the sum of the products of corresponding basis and
dual basis elements for the Frobenius pairing. It is basis independent and
recovers the trace of multiplication. In the local case it spans the socle
and, unless the algebra is the scalar field, belongs to the maximal ideal
and has square zero.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2611_06983

variable {A : Type*} [CommRing A] [Algebra ℂ A]

def IsDual {ι : Type*} [DecidableEq ι] (f : A →ₗ[ℂ] ℂ)
    (b : Module.Basis ι ℂ A) (d : ι → A) : Prop :=
  ∀ i j, f (b i * d j) = if i = j then 1 else 0

noncomputable def euler {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A) (d : ι → A) : A :=
  ∑ i, b i * d i

theorem main : ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (f : A →ₗ[ℂ] ℂ)
    (b : Module.Basis ι ℂ A) (d : ι → A) (_ : IsDual f b d),
    let e := euler b d
    (∀ {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Module.Basis κ ℂ A)
      (g : κ → A), IsDual f c g → e = euler c g) ∧
    (∀ a : A, f (e * a) = Algebra.trace ℂ A a) ∧
    f e = Module.finrank ℂ A ∧
    (∀ [IsLocalRing A],
      {x : A | ∀ y ∈ IsLocalRing.maximalIdeal A, x * y = 0} =
        (Submodule.span ℂ {e} : Set A) ∧
      (¬ Nonempty (A ≃ₐ[ℂ] ℂ) → e ∈ IsLocalRing.maximalIdeal A ∧ e ^ 2 = 0)) := by
  sorry

end OMA.S_arxiv_2611_06983
