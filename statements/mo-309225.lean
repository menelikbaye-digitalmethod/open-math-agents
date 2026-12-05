import Mathlib.Topology.IsLocalHomeomorph

/-!
# Colimits of sheaves on a closed exhaustion

The open sets of the base are detected by the closed stages, as BrianT
clarifies in the source discussion with Tom Goodwillie. Sheaves of sets
are presented as étalé spaces. Take the topological directed colimit of
the varying-base étalé spaces and its projection to the base. Its
preimage of each closed stage is the topological colimit of the
restricted tail. The second assertion gives the section formula for
the sheaf of continuous sections of the colimit projection. For each
open of the base, its sections are the compatible sections of the local
colimits on the intersections. A topological directed colimit is
specified by the usual representative relation and the final topology.

Question: BrianT.
Source: https://mathoverflow.net/questions/309225
Formalization: Maurizio Parton with Codex.
-/

open Set

namespace OMA.S_mo_309225

abbrev Transition (I : Type*) [LE I] (A : I → Type*) :=
  (i j : I) → i ≤ j → A i → A j

def finalMaps {I E : Type*} {A : I → Type*} [TopologicalSpace E]
    [∀ i, TopologicalSpace (A i)] (insert : (i : I) → A i → E) : Prop :=
  ∀ s : Set E, IsOpen s ↔ ∀ i, IsOpen (insert i ⁻¹' s)

def compatible {I E : Type*} [LE I] {A : I → Type*}
    (step : Transition I A) (insert : (i : I) → A i → E) : Prop :=
  ∀ i j (h : i ≤ j) x, insert j (step i j h x) = insert i x

def isDirectedColimit {I E : Type*} [LE I] {A : I → Type*}
    [TopologicalSpace E] [∀ i, TopologicalSpace (A i)]
    (step : Transition I A) (insert : (i : I) → A i → E) : Prop :=
  compatible step insert ∧
  (∀ x : E, ∃ i a, insert i a = x) ∧
  (∀ i j x y, insert i x = insert j y ↔
    ∃ (k : I) (hi : i ≤ k) (hj : j ≤ k), step i k hi x = step j k hj y) ∧
  finalMaps insert

abbrev Tail {I : Type*} [LE I] (i : I) := { j : I // i ≤ j }

def tailStep {I E : Type*} [LE I] {A : I → Type*}
    {step : Transition I A} {insert : (i : I) → A i → E}
    (comm : compatible step insert) (i : I) (s : Set E) :
    Transition (Tail i) (fun j ↦ insert j.val ⁻¹' s) :=
  fun j k h a ↦ ⟨step j.val k.val h a.val, by
    change insert k.val (step j.val k.val h a.val) ∈ s
    rw [comm]
    exact a.property⟩

def sectionStage {I X : Type*} (stages : I → Set X) (U : Set X) (i : I) : Set U :=
  (Subtype.val : U → X) ⁻¹' stages i

theorem main : ∀ {I X E : Type*} {A : I → Type*} [Preorder I]
    [TopologicalSpace X] [TopologicalSpace E] [∀ i, TopologicalSpace (A i)]
    (stages : I → Set X) (p : E → X) (step : Transition I A)
    (insert : (i : I) → A i → E)
    (dir : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k)
    (cover : ∀ x : X, ∃ i, x ∈ stages i)
    (finalBase : finalMaps (fun i ↦ (Subtype.val : stages i → X)))
    (closedStages : ∀ i, IsClosed (stages i)) (hp : Continuous p)
    (hstep : ∀ i j (h : i ≤ j), Continuous (step i j h))
    (hcolim : isDirectedColimit step insert),
    (∀ i, isDirectedColimit
      (tailStep hcolim.1 i (p ⁻¹' stages i))
      (fun j : Tail i ↦ (p ⁻¹' stages i).restrictPreimage (insert j.val))) ∧
    ∀ (U : Set X), IsOpen U → ∀ maps : (i : I) → sectionStage stages U i → E,
      (∀ i, Continuous (maps i)) →
      (∀ i x, p (maps i x) = (x.val : X)) →
      (∀ i j x (hi : x ∈ sectionStage stages U i) (hj : x ∈ sectionStage stages U j),
        maps i ⟨x, hi⟩ = maps j ⟨x, hj⟩) →
      ∃! f : U → E, Continuous f ∧
        (∀ x, p (f x) = (x : X)) ∧ ∀ i x, f x.val = maps i x := by
  sorry

end OMA.S_mo_309225
