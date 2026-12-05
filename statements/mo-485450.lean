import Mathlib
/-! # Equivariant Galois cover
https://mathoverflow.net/questions/485450

Site formulation. On the slice over any test scheme, `P` is the torsor of the
chosen object of [Y/G], `b` its map to Y. We exhibit local trivializations of
the fiber of [X/G] as the deck-group sheaf, equivariantly. The fiber is written
using the specified identification of the underlying torsor with P. Taking
D to be the functor of points of the finite constant group gives the finite
étale torsor criterion. -/
namespace OMA.S_mo_485450
open CategoryTheory
universe u v w
structure Fam (C : Type u) [Category.{v} C] where
  F : C → Type w
  r : ∀ {U V : C}, (V ⟶ U) → F U → F V
  idr : ∀ U x, r (𝟙 U) x = x
  comp : ∀ {U V W} (a : W ⟶ V) (b : V ⟶ U) x, r (a ≫ b) x = r a (r b x)
structure Act {C : Type u} [Category.{v} C] (G X : Fam.{u,v,w} C) where
  op : ∀ U, G.F U → X.F U → X.F U
  nat : ∀ {U V} (a : V ⟶ U) g x, X.r a (op U g x) = op V (G.r a g) (X.r a x)
structure Lift {C : Type u} [Category.{v} C] {G P X Y : Fam.{u,v,w} C} (T : Act G P) (A : Act G X)
    (f : ∀ U, X.F U → Y.F U) (b : ∀ U, P.F U → Y.F U) (U : C) where
  val : ∀ {V}, (V ⟶ U) → P.F V → X.F V
  nat : ∀ {V W} (j : V ⟶ U) (k : W ⟶ V) p, X.r k (val j p) = val (k ≫ j) (P.r k p)
  equiv : ∀ {V} (j : V ⟶ U) g p, val j (T.op V g p) = A.op V g (val j p)
  liesOver : ∀ {V} (j : V ⟶ U) p, f V (val j p) = b V p

theorem main : ∀ {C : Type u} [Category.{v} C] (Cov : ∀ {U V : C}, (V ⟶ U) → Prop),
    (∀ {U V W : C} (a : W ⟶ V) (b : V ⟶ U), Cov a → Cov b → Cov (a ≫ b)) →
    ∀ {G D P X Y : Fam.{u,v,w} C} [∀ U, Group (G.F U)] [∀ U, Group (D.F U)]
      (T : Act G P) (A : Act G X) (B : Act G Y) (E : Act D X)
      (f : ∀ U, X.F U → Y.F U) (b : ∀ U, P.F U → Y.F U),
      (∀ {U V} (a : V ⟶ U) x, Y.r a (f U x) = f V (X.r a x)) →
      (∀ {U V} (a : V ⟶ U) p, Y.r a (b U p) = b V (P.r a p)) →
      (∀ U g x, f U (A.op U g x) = B.op U g (f U x)) →
      (∀ U g p, b U (T.op U g p) = B.op U g (b U p)) →
      (∀ U g h p, T.op U (g*h) p = T.op U g (T.op U h p)) →
      (∀ U g h x, A.op U (g*h) x = A.op U g (A.op U h x)) →
      (∀ U x, E.op U 1 x = x) → (∀ U d e x, E.op U (d*e) x = E.op U d (E.op U e x)) →
      (∀ U, ∃ (V : C) (a : V ⟶ U), Cov a ∧ Nonempty (P.F V)) →
      (∀ U (p q : P.F U), ∃! g, T.op U g p = q) →
      (∀ U y, ∃ (V : C) (a : V ⟶ U), Cov a ∧ ∃ x, f V x = Y.r a y) →
      (∀ U d x, f U (E.op U d x) = f U x) →
      (∀ U (x z : X.F U), f U x = f U z → ∃! d, E.op U d x = z) →
      (∀ U g d x, A.op U g (E.op U d x) = E.op U d (A.op U g x)) →
      ∀ U, ∃ (V : C) (a : V ⟶ U), Cov a ∧ ∃ s : Lift T A f b V,
        ∀ W (k : W ⟶ V), ∃ e : D.F W ≃ Lift T A f b W,
          ∀ d Z (j : Z ⟶ W) p, (e d).val j p = E.op Z (D.r j d) (s.val (j ≫ k) p) := by sorry
end OMA.S_mo_485450
