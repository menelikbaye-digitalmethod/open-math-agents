import Mathlib

/-!
# Pullback of distributions along a surjective submersion is injective

Source: https://mathoverflow.net/questions/480956

We use the local normal form of a smooth submersion. On a product chart
the pullback of a scalar distribution pairs with a test density φ(u)ψ(w)
as the base distribution paired with φ times the integral of ψ. Chart
coordinates identify the local sections with Mathlib's Euclidean
distributions. The underlying sheaves are taken in types since only
equality of sections is at issue. The conclusion holds on every open set.
-/

namespace OMA.S_mo_480956

open CategoryTheory Opposite TopologicalSpace MeasureTheory
open scoped Distributions

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def rectangle {m k : ℕ} (A : Opens (Space m)) (W : Opens (Space k)) :
    Opens (Space m × Space k) := ⟨(A:Set _) ×ˢ (W:Set _), A.isOpen.prod W.isOpen⟩

structure Chart {X Y : TopCat} (f : X ⟶ Y)
    (D : Y.Sheaf (Type)) (G : X.Sheaf (Type)) (m k : ℕ) where
  B : Opens Y
  V : Opens X
  A : Opens (Space m)
  W : Opens (Space k)
  baseCoord : B ≃ₜ A
  srcCoord : V ≃ₜ (A × W)
  into : V ≤ (Opens.map f).obj B
  projection : ∀ v : V, baseCoord ⟨f v,into v.property⟩ = (srcCoord v).1
  baseSection : D.1.obj (op B) ≃ 𝓓'(A, ℝ)
  srcSection : G.1.obj (op V) ≃ 𝓓'(rectangle A W, ℝ)

def Chart.pairs {X Y : TopCat} {f : X ⟶ Y} {D : Y.Sheaf (Type)} {G : X.Sheaf (Type)}
    {m k : ℕ} (c : Chart f D G m k)
    (P : D.1 ⟶ (TopCat.Presheaf.pushforward (Type) f).obj G.1) : Prop :=
  ∀ (T : D.1.obj (op c.B)) (φ : 𝓓(c.A,ℝ)) (ψ : 𝓓(c.W,ℝ)) (g : 𝓓(rectangle c.A c.W,ℝ)),
    (∀ v, g v = φ v.1 * ψ v.2) →
    c.srcSection (G.1.map (homOfLE c.into).op (P.app (op c.B) T)) g =
      c.baseSection T φ * ∫ w, ψ w

theorem main : ∀ (X Y : TopCat) (f : X ⟶ Y) (D : Y.Sheaf (Type)) (G : X.Sheaf (Type))
    (m k : ℕ) (P : D.1 ⟶ (TopCat.Presheaf.pushforward (Type) f).obj G.1),
    Function.Surjective f →
    (∀ (U : Opens Y) (x : X), f x ∈ U →
      ∃ c : Chart f D G m k, x ∈ c.V ∧ c.B ≤ U ∧ c.pairs P) →
    ∀ U : Opens Y, Function.Injective (P.app (op U)) := by
  sorry

end OMA.S_mo_480956
