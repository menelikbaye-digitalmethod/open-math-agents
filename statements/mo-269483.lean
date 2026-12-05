import Mathlib

/-!
# A strict directed colimit of Hausdorff locally convex spaces that is not Hausdorff

Source: https://mathoverflow.net/questions/269483 (Jonathan Gleason, 11 May 2017).

Consider a directed system `(V_λ, ι_{λ₂, λ₁})` indexed by a directed set `Λ`, where each `V_λ` is a
Hausdorff locally convex real topological vector space and each transition map `ι_{λ₂, λ₁}` is a
linear topological embedding (a strict directed system). The question asks whether the locally
convex directed colimit `colim_{λ ∈ Λ} V_λ` must be Hausdorff.

This formalization states the negative answer: there exist a directed preorder `Λ`, a strict
directed system `(V, ι)` of Hausdorff locally convex spaces over `ℝ`, and a locally convex space
`W` satisfying the categorical colimit universal property in locally convex spaces over `ℝ` (with
canonical continuous linear maps `j λ : V λ →L[ℝ] W`), such that `W` is nontrivial (`Nontrivial W`)
yet not Hausdorff (`¬ T2Space W`).
-/

namespace OMA.S_mo_269483

open Topology

/-- A real locally convex topological vector space. -/
structure LCSpace where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  module : @Module ℝ carrier _ addCommGroup.toAddCommMonoid
  topSpace : TopologicalSpace carrier
  topAddGroup : @IsTopologicalAddGroup carrier topSpace addCommGroup.toAddGroup
  contSMul : @ContinuousSMul ℝ carrier _ _ topSpace
  lcs : @LocallyConvexSpace ℝ carrier _ _ addCommGroup.toAddCommMonoid module topSpace

instance (X : LCSpace) : AddCommGroup X.carrier := X.addCommGroup
instance (X : LCSpace) : Module ℝ X.carrier := X.module
instance (X : LCSpace) : TopologicalSpace X.carrier := X.topSpace
instance (X : LCSpace) : IsTopologicalAddGroup X.carrier := X.topAddGroup
instance (X : LCSpace) : ContinuousSMul ℝ X.carrier := X.contSMul
instance (X : LCSpace) : LocallyConvexSpace ℝ X.carrier := X.lcs

/-- A strict directed system of Hausdorff locally convex spaces over `ℝ`: a directed preorder `Λ`,
Hausdorff locally convex spaces `V a`, and compatible continuous linear topological embeddings
`ι hab : V a →L[ℝ] V b` for `a ≤ b`. -/
structure StrictDirectedLCS where
  Λ : Type
  preorder : Preorder Λ
  directed : @IsDirected Λ (preorder.le)
  V : Λ → LCSpace
  t2 : ∀ a, T2Space (V a).carrier
  ι : ∀ {a b : Λ}, preorder.le a b → ((V a).carrier →L[ℝ] (V b).carrier)
  ι_id : ∀ a (v : (V a).carrier), ι (preorder.le_refl a) v = v
  ι_comp : ∀ {a b c : Λ} (hab : preorder.le a b)
    (hbc : preorder.le b c) (v : (V a).carrier),
    ι (preorder.le_trans a b c hab hbc) v = ι hbc (ι hab v)
  ι_emb : ∀ {a b : Λ} (hab : preorder.le a b), IsEmbedding (ι hab)

instance (D : StrictDirectedLCS) : Preorder D.Λ := D.preorder
instance (D : StrictDirectedLCS) : IsDirected D.Λ (· ≤ ·) := D.directed
instance (D : StrictDirectedLCS) (a : D.Λ) : T2Space (D.V a).carrier := D.t2 a

/-- `W` (with canonical maps `j`) is the categorical colimit of the directed system `D` in the
category of real locally convex topological vector spaces and continuous linear maps. -/
def IsLocallyConvexColimit (D : StrictDirectedLCS) (W : LCSpace)
    (j : ∀ a : D.Λ, (D.V a).carrier →L[ℝ] W.carrier) : Prop :=
  (∀ {a b : D.Λ} (hab : a ≤ b) (v : (D.V a).carrier), j b (D.ι hab v) = j a v) ∧
  (∀ (Z : LCSpace) (k : ∀ a : D.Λ, (D.V a).carrier →L[ℝ] Z.carrier),
    (∀ {a b : D.Λ} (hab : a ≤ b) (v : (D.V a).carrier), k b (D.ι hab v) = k a v) →
    ∃! u : W.carrier →L[ℝ] Z.carrier, ∀ a (v : (D.V a).carrier), u (j a v) = k a v)

/-- **MathOverflow #269483**: There exists a strict directed system of Hausdorff locally convex
real vector spaces whose locally convex colimit is nontrivial and not Hausdorff. -/
theorem main :
    ∃ (D : StrictDirectedLCS) (W : LCSpace) (j : ∀ a : D.Λ, (D.V a).carrier →L[ℝ] W.carrier),
      IsLocallyConvexColimit D W j ∧ Nontrivial W.carrier ∧ ¬ T2Space W.carrier := by
  sorry

end OMA.S_mo_269483
