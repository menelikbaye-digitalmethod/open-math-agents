import Mathlib

/-! # What do we need if we want to be able to define the composite of two internal distributors/profunctors?
https://mathoverflow.net/questions/269128
-/
namespace OMA.S_mo_269128

structure Coend {A X Y : Type} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] (f g : A → X) (e : X → Y) : Prop where
  cont : Continuous e
  eqv : e ∘ f = e ∘ g
  desc : ∀ (Z : Type) [TopologicalSpace Z] (h : X → Z), Continuous h →
    h ∘ f = h ∘ g → ∃! k : Y → Z, Continuous k ∧ k ∘ e = h

def Restrict {S T X : Type} (b : S → T) (p : X → T) :=
  {z : S × X // b z.1 = p z.2}

instance {S T X : Type} [TopologicalSpace S] [TopologicalSpace X]
    (b : S → T) (p : X → T) : TopologicalSpace (Restrict b p) :=
  inferInstanceAs (TopologicalSpace {z : S × X // b z.1 = p z.2})

def restrictMap {S T X Y : Type} {b : S → T} {p : X → T} {q : Y → T}
    (e : X → Y) (h : q ∘ e = p) (z : Restrict b p) : Restrict b q :=
  ⟨(z.1.1, e z.1.2), z.2.trans (congrFun h z.1.2).symm⟩

/-- A binary composition instance in `Top`, which has finite limits and coequalizers.
Take the internal category with objects `T ⊔ S` and, apart from identities, one
arrow `b(s) → s` for each `s : S` (the nonidentity arrow space has the topology
of `S`). A covariant action of this category on a family over `T ⊔ S` is a
map from the pullback of its `T`-part to its `S`-part, over `S`. Use the
walking parallel pair as the middle internal category (with discrete object
and arrow spaces), with the variance chosen so that the diagram on the
`T`-part is `f,g : A → X`. On the `S`-part take the restriction of this same
diagram along `b`. The nonidentity action is then the identity on each
restricted space and commutes with the parallel arrows. This gives one
internal distributor; the other is the constant singleton distributor on
the middle category, with terminal outer category. Equivalently, one can
opposite the categories to use the other distributor variance convention.

The underlying coends on the two open summands are the coequalizers `e`
and `d`, respectively. Adding the identity summands to the parallel pair
in the coend presentation changes none of its coequalizing conditions.
The coequalizer in the slice over `T ⊔ S` is their disjoint union with its
induced structure map. Thus to compose these two distributors by the coend
construction, the nonidentity action must descend to a continuous map `a`
from the pullback of the `T`-coend to the `S`-coend. The two equations below
say that it lies over `S` and extends the action on the coend generators. -/
theorem main :
    ∀ (S T A X Y W : Type) [TopologicalSpace S] [TopologicalSpace T]
      [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
      (b : S → T) (p : X → T) (q : Y → T) (r : A → T) (w : W → S)
      (f g : A → X) (e : X → Y) (d : Restrict b p → W),
      Continuous b → Continuous p → Continuous q → Continuous r → Continuous w →
      Continuous f → Continuous g →
      ∀ (hf : p ∘ f = r) (hg : p ∘ g = r) (he : q ∘ e = p),
      Coend f g e →
      Coend (restrictMap (b := b) f hf) (restrictMap (b := b) g hg) d →
      w ∘ d = (fun z => z.1.1) →
      ∃ a : Restrict b q → W, Continuous a ∧
        w ∘ a = (fun z => z.1.1) ∧ a ∘ restrictMap (b := b) e he = d := by sorry

end OMA.S_mo_269128
