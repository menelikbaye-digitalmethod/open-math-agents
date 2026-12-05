import Mathlib

/-!
# Shadow cocycles and scalar Reidemeister invariance

Calvin McPhail-Snyder, *A quantization of the SL₂(ℂ) Chern-Simons invariant of
tangle exteriors*, Proposition 3.20, equations (3.6) and (3.7).
https://arxiv.org/abs/2509.02365

The admissible crossing colors carry nonzero complex weights. The scalar pre-model
uses one-dimensional spaces and reciprocal weights at the opposite crossing.
The model condition is expressed by the scalar products on the move diagrams.
-/

namespace OMA.S_arxiv_2509_02365

abbrev Crossing {U Q : Type} (A : U → Q → Q → Prop) :=
  {p : U × Q × Q // A p.1 p.2.1 p.2.2}

def weight {U Q : Type} {A : U → Q → Q → Prop} (φ : Crossing A → ℂˣ)
    {u x y} (h : A u x y) : ℂˣ := φ ⟨(u, x, y), h⟩

structure ThirdMove {U Q : Type} (A : U → Q → Q → Prop)
    (cross : Q → Q → Q) (act : Q → U → U) where
  u : U
  x : Q
  y : Q
  z : Q
  leftFirst : A u x (cross y x)
  leftSecond : A (act (cross y x) u) x (cross z x)
  common : A u x (cross (cross z y) x)
  rightSecond : A (act x u) y (cross z y)
  rightThird : A (act (cross (cross z y) x) u) x (cross y x)

structure FramedMove {U Q : Type} (A : U → Q → Q → Prop) (invAct : Q → U → U) where
  u : U
  x : Q
  outside : A u x x
  inside : A (invAct x u) x x

theorem main : ∀ (U Q : Type) (A : U → Q → Q → Prop)
    (cross : Q → Q → Q) (act invAct : Q → U → U) (φ : Crossing A → ℂˣ),
    ((∀ p, φ p * (φ p)⁻¹ = 1 ∧ (φ p)⁻¹ * φ p = 1) ∧
      (∀ m : ThirdMove A cross act,
        weight φ m.leftFirst * weight φ m.leftSecond * weight φ m.common *
          (weight φ m.common * weight φ m.rightSecond * weight φ m.rightThird)⁻¹ = 1) ∧
      (∀ m : FramedMove A invAct, weight φ m.outside * (weight φ m.inside)⁻¹ = 1)) ↔
    ((∀ m : ThirdMove A cross act,
        weight φ m.leftFirst * weight φ m.leftSecond =
          weight φ m.rightSecond * weight φ m.rightThird) ∧
      (∀ m : FramedMove A invAct, weight φ m.outside = weight φ m.inside)) := by
  sorry

end OMA.S_arxiv_2509_02365
