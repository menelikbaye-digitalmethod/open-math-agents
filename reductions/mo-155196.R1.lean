import OMAStatements.S_mo_155196

/-!
# MathOverflow 155196: quadrilateralate away from infinity, then triangulate the quadrilaterals

The target asks whether every finite arrangement of lines in the real plane can be extended to a
finite line arrangement all of whose *bounded* complementary components are open triangles.

The reduction splits this into the two propositions below.

`H1` (Bogdanov, MathOverflow 155196, 23 Jan 2014): every finite line arrangement can be
extended so that every bounded component is an open convex polygon with at most four sides.
Concretely: choose a point `A` lying on none of the lines and add, for every intersection point
`P` of the original arrangement, the line through `A` and `P`; every resulting region has at
most four sides, because it cannot carry two consecutive sides on old lines. (Adam Goucher's
alternative in the same thread superimposes a sufficiently fine square mesh, whose cells are
quadrilaterals; both constructions quadrilateralate away from infinity.) The condition "at most
four sides" is stated in the same shape the target uses for triangles: the component is the
interior of the convex hull of four points, which describes exactly the components with at most
four sides (repeat a vertex for a triangle; `convexHull` of four points has at most four
extremal points, so a pentagonal component can never be written this way).

`H2`: an arrangement whose bounded components all have at most four sides -- exactly the output
shape of `H1` -- can be extended further, so that every bounded component is the interior of the
convex hull of three affinely independent points. This is the remaining open step ("problem
quadrilaterals"): a quadrilateral has to be cut by a line added to the whole arrangement, so the
cut also acts on every other cell.

`H1 -> H2 -> target` is bookkeeping: apply `H1`, feed its conclusion to `H2`, and keep the
inclusion transitive. Both hypotheses are strictly weaker than the target (a triangulated
extension is in particular a quadrilateralated one), and neither implies the other.
-/

namespace OMA.R_mo_155196_R1

open OMA.S_mo_155196

def H1 : Prop :=
  ∀ lines : Set (AffineSubspace ℝ Plane),
    lines.Finite → (∀ L ∈ lines, IsLine L) →
      ∃ ext : Set (AffineSubspace ℝ Plane),
        ext.Finite ∧ lines ⊆ ext ∧ (∀ L ∈ ext, IsLine L) ∧
          ∀ x ∈ OMA.S_mo_155196.Complement ext,
            Bornology.IsBounded
                (connectedComponentIn (OMA.S_mo_155196.Complement ext) x) →
              ∃ v : Fin 4 → Plane,
                connectedComponentIn (OMA.S_mo_155196.Complement ext) x =
                  interior (convexHull ℝ (Set.range v))

def H2 : Prop :=
  ∀ lines : Set (AffineSubspace ℝ Plane),
    lines.Finite → (∀ L ∈ lines, IsLine L) →
      (∀ x ∈ OMA.S_mo_155196.Complement lines,
        Bornology.IsBounded
            (connectedComponentIn (OMA.S_mo_155196.Complement lines) x) →
          ∃ v : Fin 4 → Plane,
            connectedComponentIn (OMA.S_mo_155196.Complement lines) x =
              interior (convexHull ℝ (Set.range v))) →
        ∃ ext : Set (AffineSubspace ℝ Plane),
          ext.Finite ∧ lines ⊆ ext ∧ (∀ L ∈ ext, IsLine L) ∧
            ∀ x ∈ OMA.S_mo_155196.Complement ext,
              Bornology.IsBounded
                  (connectedComponentIn (OMA.S_mo_155196.Complement ext) x) →
                ∃ v : Fin 3 → Plane, AffineIndependent ℝ v ∧
                  connectedComponentIn (OMA.S_mo_155196.Complement ext) x =
                    interior (convexHull ℝ (Set.range v))

theorem main : H1 → H2 → type_of% @OMA.S_mo_155196.main := by
  intro h1 h2 lines hfin hline
  obtain ⟨ext, hfin₁, hsub₁, hline₁, hquad⟩ := h1 lines hfin hline
  obtain ⟨ext₂, hfin₂, hsub₂, hline₂, htri⟩ := h2 ext hfin₁ hline₁ hquad
  exact ⟨ext₂, hfin₂, hsub₁.trans hsub₂, hline₂, htri⟩

end OMA.R_mo_155196_R1
