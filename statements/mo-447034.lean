import Mathlib
/-! # When is the ground model [κ]^λ cofinal in [κ]^λ in a forcing extension?
https://mathoverflow.net/questions/447034

Boolean-valued formulation over the ground universe. A name for a member of κ^λ is
represented by its coordinate truth values. Its range, padded by a fixed ground
λ-set if necessary, represents a λ-set. The join over ground covers expresses
existence of a ground cover in the extension. The criterion tests partitions by
counting the columns still possible below a strengthening. -/
namespace OMA.S_mo_447034

def Name {B I K : Type} [CompleteBooleanAlgebra B] (a : I → K → B) : Prop :=
  ∀ i, (⨆ k, a i k) = ⊤ ∧ Pairwise (fun k l => Disjoint (a i k) (a i l))

def Bounding (B I K : Type) [CompleteBooleanAlgebra B] : Prop :=
  ∀ a : I → K → B, Name a → (⨆ Y : {s : Set K // Cardinal.mk s = Cardinal.mk I}, ⨅ i, ⨆ k : (Y.val), a i k) = ⊤

theorem main : ∀ (B I K : Type) [CompleteBooleanAlgebra B] [Nontrivial B],
  Cardinal.aleph0 ≤ Cardinal.mk I → Cardinal.mk I ≤ Cardinal.mk K →
  (Bounding B I K ↔ ∀ a : I → K → B, Name a → ∀ p : B, p ≠ ⊥ →
    ∃ q : B, q ≠ ⊥ ∧ q ≤ p ∧ Cardinal.mk {k : K | ∃ i, ¬ Disjoint q (a i k)} ≤ Cardinal.mk I) := by sorry
end OMA.S_mo_447034
