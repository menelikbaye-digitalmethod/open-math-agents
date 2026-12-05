import Mathlib
/-! # Reflective factorization systems - from reflections to general adjunction?
https://mathoverflow.net/questions/246939

Failure of the pullback-preservation characterization of semi-left-exactness:
the left adjoint preserves even unrestricted pullbacks, and its inverted maps
are stable under all base changes, yet the adjunction is not even simple.
Moreover the induced right adjoint on slices is not fully faithful (its
slice counit is not invertible). -/
namespace OMA.S_mo_246939
abbrev F (X : Type) := X × Bool
abbrev G (Y : Type) := Bool → Y
def fm {X Y : Type} (f : X → Y) (p : F X) : F Y := (f p.1, p.2)
def gm {X Y : Type} (g : X → Y) (p : G X) : G Y := g ∘ p
def eta {X : Type} (x : X) : G (F X) := fun b => (x,b)
abbrev Pull {X Y Z : Type} (f : X → Z) (g : Y → Z) := {p : X × Y // f p.1 = g p.2}
def cmp {X Y Z : Type} (f : X → Z) (g : Y → Z) (p : F (Pull f g)) : Pull (fm f) (fm g) := ⟨((p.1.val.1,p.2),(p.1.val.2,p.2)),Prod.ext p.1.property rfl⟩
abbrev R {X Y : Type} (g : Y → F X) := Pull (eta (X := X)) (gm g)
def sliceCounit {X Y : Type} (g : Y → F X) (p : F (R g)) : Y := p.1.val.2 p.2
abbrev PB {X Y : Type} (f : X → Y) := R (fm f)
def leftMap {X Y : Type} (f : X → Y) (x : X) : PB f := ⟨(f x,eta x),rfl⟩
theorem main :
    (∃ e : ∀ X Y : Type, (F X → Y) ≃ (X → G Y),
      (∀ (X Y : Type) (k : F X → Y) (x : X) (b : Bool), e X Y k x b = k (x,b)) ∧
      (∀ (X : Type) (x : X), e X (F X) id x = eta x)) ∧
    (∀ {X Y Z : Type} (f : X → Z) (g : Y → Z), Function.Bijective (cmp f g)) ∧
    (∀ {X Y Z : Type} (f : X → Z) (g : Y → Z), Function.Bijective (fm f) → Function.Bijective (fm (fun p : Pull f g => p.val.2))) ∧
    ¬ Function.Bijective (sliceCounit (fm (fun _ : Bool => (PUnit.unit : PUnit)))) ∧
    ¬ Function.Bijective (fm (leftMap (fun _ : Bool => (PUnit.unit : PUnit)))) := by sorry
end OMA.S_mo_246939
