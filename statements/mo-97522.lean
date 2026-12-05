import Mathlib

/-!
# Constructible fans

Source: https://mathoverflow.net/questions/97522 (Taladris, 2012-05-21; CC BY-SA).
Credit: @Toolbloxindex

“Is it known whether a (simplicial complete) fan is constructible or not?” The proposition
asks whether the simplicial face complex of every complete simplicial fan is constructible.

Conventions: A fan is finite and real, with ambient vector space `Fin d → ℝ` for
`d : ℕ`. Its rays have labels in `Fin r` for `r : ℕ` and one generator vector per label.
Mathlib's `AbstractSimplicialComplex` lists the nonempty ray faces and uses every label
as a vertex. The empty face is implicit in this complex and represents the zero cone.
Cones are Mathlib nonnegative conical hulls. Each face has linearly independent
generators, each pair of cones intersects in the cone on the shared ray labels, and
the cones cover the ambient space. Constructibility is defined by simplex and gluing
rules on Mathlib's `PreAbstractSimplicialComplex`, which allows subcomplexes with
fewer vertices. The rank is the number of vertices in a facet, so a simplex on zero
vertices has rank zero. A complete fan in ambient dimension `d` has face complex of
rank `d`.

Not stated here: The background assertions about simplicial spheres, failure of
shellability in general, partitionability, and the implication from shellability to
constructibility.
-/

namespace OMA.S_mo_97522

/-- The cone of nonnegative linear combinations of the generators of a ray face. -/
def faceCone {d r : ℕ} (rays : Fin r → (Fin d → ℝ)) (face : Finset (Fin r)) :
    PointedCone ℝ (Fin d → ℝ) :=
  PointedCone.hull ℝ (rays '' (face : Set (Fin r)))

/-- The ray faces give a complete simplicial fan if their generators are independent
on each face, their cones meet in the cone of their common face, and they cover
the ambient space. -/
def IsCompleteSimplicialFan {d r : ℕ} (rays : Fin r → (Fin d → ℝ))
    (K : AbstractSimplicialComplex (Fin r)) : Prop :=
  let faces := insert ∅ K.faces
  (∀ face ∈ faces, LinearIndependent ℝ (fun i : ↥face => rays i.val)) ∧
    (∀ face ∈ faces, ∀ other ∈ faces,
      faceCone rays face ⊓ faceCone rays other = faceCone rays (face ∩ other)) ∧
    (∀ x, ∃ face ∈ faces, x ∈ faceCone rays face)

/-- A constructible complex of rank `rank` is a simplex on `rank` vertices or
is obtained by gluing two constructible complexes of that rank along a constructible
complex of rank one less. Every complex here has an implicit empty face. -/
inductive Constructible {ι : Type*} : ℕ → PreAbstractSimplicialComplex ι → Prop
  | simplex (vertices : Finset ι) (K : PreAbstractSimplicialComplex ι)
      (faces : K.faces = {face | face.Nonempty ∧ face ⊆ vertices}) :
      Constructible vertices.card K
  | union {rank : ℕ} {K L : PreAbstractSimplicialComplex ι}
      (left : Constructible (rank + 1) K) (right : Constructible (rank + 1) L)
      (intersection : Constructible rank (K ⊓ L)) :
      Constructible (rank + 1) (K ⊔ L)

theorem main :
    ∀ (d r : ℕ) (rays : Fin r → (Fin d → ℝ)) (K : AbstractSimplicialComplex (Fin r)),
      (IsCompleteSimplicialFan rays K → Constructible d K.toPreAbstractSimplicialComplex) := by
  sorry

end OMA.S_mo_97522
