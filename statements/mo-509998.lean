import Mathlib

/-! # Maximizing the Euler characteristic of a nullbordism
Source: https://mathoverflow.net/questions/509998

We use Kirby diagrams, working only in the subclass in which the attaching
link is a split unlink. Such a diagram is specified up to framed isotopy by
one integer framing per component. Its trace is a compact connected oriented
4-manifold (one oriented 0-handle, an oriented 2-handle attached along each
component, no other handles). Its oriented boundary is the surgery diagram's
3-manifold. For the *boundary* one may use Kirby move I, insertion or deletion
of a split unknot with coefficient ±1. Thus a Kirby path to the empty diagram
certifies that the trace bounds the fixed oriented 3-sphere. We need only this
sufficient test, not completeness of the calculus. Unboundedness already for
these certified diagrams rules out a maximizer even among unrestricted fillings.
-/
namespace OMA.S_mo_509998

abbrev FramedUnlink := List ℤ

/-- Boundary Kirby moves restricted to split unlink diagrams. -/
inductive BoundaryMove : FramedUnlink → FramedUnlink → Prop where
  | reorder {L L' : FramedUnlink} : List.Perm L L' → BoundaryMove L L'
  | blowUp (L : FramedUnlink) (e : ℤ) : e.natAbs = 1 → BoundaryMove L (e :: L)
  | blowDown (L : FramedUnlink) (e : ℤ) : e.natAbs = 1 → BoundaryMove (e :: L) L

/-- Indices of the handles of the trace of this Kirby diagram. -/
def traceHandles (L : FramedUnlink) : List ℕ := 0 :: L.map (fun _ => 2)

/-- Alternating sum over the handles, i.e. the Euler characteristic of the trace. -/
def traceEuler (L : FramedUnlink) : ℤ := ((traceHandles L).map (fun i => (-1 : ℤ)^i)).sum

theorem main : ∀ B : ℤ, ∃ L : FramedUnlink,
    Relation.ReflTransGen BoundaryMove L [] ∧ B < traceEuler L := by sorry

end OMA.S_mo_509998
