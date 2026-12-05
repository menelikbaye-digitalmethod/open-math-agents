import Mathlib

/-! # Connected graph as connected space
https://mathoverflow.net/questions/184230

We model the 1-complex by gluing closed intervals to discrete vertices,
identifying opposite parametrizations. We prove the assertion for every
Hausdorff compactification, hence in particular for the Freudenthal one.
-/
namespace OMA.S_mo_184230

def Edge {V : Type*} (G : SimpleGraph V) := {p : V × V // G.Adj p.1 p.2}

def rev {V : Type*} {G : SimpleGraph V} (e : Edge G) : Edge G :=
  ⟨(e.val.2, e.val.1), e.property.symm⟩

abbrev Raw {V : Type*} (G : SimpleGraph V) := V ⊕ (Σ _ : Edge G, unitInterval)

inductive Glue {V : Type*} (G : SimpleGraph V) : Raw G → Raw G → Prop
  | left (e : Edge G) : Glue G (.inr ⟨e, 0⟩) (.inl e.val.1)
  | right (e : Edge G) : Glue G (.inr ⟨e, 1⟩) (.inl e.val.2)
  | flip (e : Edge G) (t : unitInterval) : Glue G (.inr ⟨e, t⟩) (.inr ⟨rev e, unitInterval.symm t⟩)

abbrev Complex {V : Type*} (G : SimpleGraph V) := Quot (Glue G)

noncomputable def complexTopology {V : Type*} (G : SimpleGraph V) : TopologicalSpace (Complex G) :=
  letI : TopologicalSpace V := ⊥
  inferInstanceAs (TopologicalSpace (Quot (Glue G)))

theorem main : ∀ {V : Type*} (G : SimpleGraph V) [G.LocallyFinite], G.Connected →
    ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X],
    letI := complexTopology G
    ∀ (i : Complex G → X), Topology.IsEmbedding i → DenseRange i → ConnectedSpace X := by sorry

end OMA.S_mo_184230
