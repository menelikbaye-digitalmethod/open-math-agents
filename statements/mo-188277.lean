import Mathlib

namespace OMA.S_mo_188277

universe u

/-- A truth function depends on a finite set of variables if agreement on those
variables determines its value. -/
def DependsOn {G : Type u} (s : Finset G) (f : (G → Bool) → Bool) : Prop :=
  ∀ x y, (∀ g ∈ s, x g = y g) → f x = f y

/-- The free Boolean algebra on G in its truth-function representation. -/
def truthFunctions (G : Type u) : BooleanSubalgebra ((G → Bool) → Bool) where
  carrier := {f | ∃ s, DependsOn s f}
  supClosed' := by
    classical
    rintro f ⟨s, hs⟩ g ⟨t, ht⟩
    refine ⟨s ∪ t, fun x y hxy => ?_⟩
    change f x ⊔ g x = f y ⊔ g y
    rw [hs x y (fun i hi => hxy i (Finset.mem_union_left t hi)),
        ht x y (fun i hi => hxy i (Finset.mem_union_right s hi))]
  infClosed' := by
    classical
    rintro f ⟨s, hs⟩ g ⟨t, ht⟩
    refine ⟨s ∪ t, fun x y hxy => ?_⟩
    change f x ⊓ g x = f y ⊓ g y
    rw [hs x y (fun i hi => hxy i (Finset.mem_union_left t hi)),
        ht x y (fun i hi => hxy i (Finset.mem_union_right s hi))]
  compl_mem' := by
    rintro f ⟨s, hs⟩
    refine ⟨s, fun x y hxy => ?_⟩
    change (f x)ᶜ = (f y)ᶜ
    rw [hs x y hxy]
  bot_mem' := ⟨∅, fun _ _ _ => rfl⟩

abbrev FreeBoolean (G : Type u) := ↥(truthFunctions G)

/-- The new valuation gives variable g the value of F with every variable h
evaluated at the coordinate g * h of the original valuation. -/
def substitutedValuation {G : Type u} [Group G] (F : FreeBoolean G)
    (x : G → Bool) (g : G) : Bool :=
  F.val (fun h => x (g * h))

def substitution {G : Type u} [Group G] (F : FreeBoolean G) :
    BoundedLatticeHom (FreeBoolean G) (FreeBoolean G) where
  toFun p := ⟨fun x => p.val (substitutedValuation F x), by
    classical
    obtain ⟨s, hs⟩ := p.property
    obtain ⟨t, ht⟩ := F.property
    refine ⟨s.biUnion (fun g => t.image (fun h => g * h)), fun x y hxy => ?_⟩
    apply hs
    intro g hg
    apply ht
    intro h hh
    exact hxy (g * h) (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem _ hh⟩)⟩
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

/--
Tri asks whether a surjective substitution endomorphism of the free Boolean algebra
on a group must be an automorphism. https://mathoverflow.net/questions/188277

The opening sentence quantifies over arbitrary groups. In the next two sentences,
the generators are indexed by the underlying set of G, and F is any element of the
free Boolean algebra. Here a formula is represented by its Boolean truth function
on valuations G → Bool. Each generator is its coordinate projection. Every truth
function depending on finitely many coordinates has a finite disjunctive normal form.

The example in the first paragraph specifies that at generator g, each variable h
of F becomes g * h. At g = 1 this gives F, as required by the preceding sentence.
The resulting substitution preserves the Boolean operations pointwise. In the final
paragraph, onto means surjectivity on the Boolean algebra. A bijective Boolean
endomorphism is a Boolean automorphism, so bijectivity of this same map expresses
the conclusion.

Controls. For cyclic groups of orders 1, 2, and 3, exhaustively compared the image
size on truth functions with two to the power of the image size on valuations for
each choice of F. The counts of surjective substitutions were 2, 4, and 36,
respectively. For S₃, compared the example h ∨ ¬k under substitution with the
explicit left products g * h and g * k for all 384 pairs of valuations and
translating elements, using two noncommuting generators h and k.
-/
theorem main :
    ∀ (G : Type u) [Group G] (F : FreeBoolean G),
      Function.Surjective (substitution F) → Function.Bijective (substitution F) := by
  sorry

end OMA.S_mo_188277
