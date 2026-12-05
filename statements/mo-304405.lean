import Mathlib
/-! # What is an ambient isotopy categorically?
https://mathoverflow.net/questions/304405

For fixed source and ambient spaces, construct a groupoid of parametrized
embeddings whose isomorphism classes are exactly ambient-isotopy classes.
This applies in particular to embeddings of the circle in the 3-sphere.
An ambient isotopy is a family of ambient homeomorphisms starting at the
identity, jointly continuous together with its inverse family. Morphisms
in the constructed groupoid are endpoint homeomorphisms of such isotopies,
not choices of isotopy paths. -/
namespace OMA.S_mo_304405
open CategoryTheory
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
abbrev Emb (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] := {f : X → Y // Topology.IsEmbedding f}
def Endpoint (h : Y ≃ₜ Y) : Prop := ∃ H : unitInterval → Y ≃ₜ Y,
  Continuous (fun p : unitInterval × Y => H p.1 p.2) ∧
  Continuous (fun p : unitInterval × Y => (H p.1).symm p.2) ∧ H 0 = Homeomorph.refl Y ∧ H 1 = h

theorem main : ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y],
  ∃ C : Groupoid.{v} (Emb X Y), letI := C; ∀ e f : Emb X Y,
    Nonempty (e ≅ f) ↔ ∃ h : Y ≃ₜ Y, Endpoint h ∧ ∀ x, h (e.val x) = f.val x := by sorry
end OMA.S_mo_304405
