import Mathlib

/-! # Commutation of simplicial homotopy colimits and homotopy products in spaces
Source: https://mathoverflow.net/questions/181188

Test the assertion on simplicial diagrams of discrete spaces. The homotopy
colimit of such a diagram is represented by the simplicial set it defines;
pointwise homotopy products of discrete spaces are ordinary products.
On π₀ the comparison is the map from edge-zigzag components of the
countable degreewise product to the product of edge-zigzag components.
-/
namespace OMA.S_mo_181188
open CategoryTheory

def Edge (X : SSet.{0}) (a b : X.obj (Opposite.op (SimplexCategory.mk 0))) : Prop :=
  ∃ e : X.obj (Opposite.op (SimplexCategory.mk 1)),
    X.map (SimplexCategory.δ (1 : Fin 2)).op e = a ∧
    X.map (SimplexCategory.δ (0 : Fin 2)).op e = b

def ConnectedByEdges (X : SSet.{0}) (a b : X.obj (Opposite.op (SimplexCategory.mk 0))) : Prop :=
  Relation.EqvGen (Edge X) a b

abbrev degreewiseProduct (X : ℕ → SSet.{0}) : SSet.{0} where
  obj k := ∀ n, (X n).obj k
  map f := TypeCat.ofHom (fun a n => (X n).map f (a n))
  map_id k := by ext a n; simp
  map_comp f g := by ext a n; simp

/-- Injectivity on π₀ of the comparison, restricted to countable products
of simplicial diagrams of discrete spaces. -/
theorem main : ∀ (X : ℕ → SSet.{0})
    (a b : (degreewiseProduct X).obj (Opposite.op (SimplexCategory.mk 0))),
    (∀ n, ConnectedByEdges (X n) (a n) (b n)) →
    ConnectedByEdges (degreewiseProduct X) a b := by sorry
end OMA.S_mo_181188
