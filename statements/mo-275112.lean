import Mathlib

/-!
# How does the topology of the graphs' Riemann surface relate to its knot representation?

Source: https://mathoverflow.net/questions/275112

We use the dessin (Hurwitz monodromy) model of the Riemann surface. On the
edge set, `b` and `w` rotate the edges at the black and white vertices. The
cycles of `b`, `w`, and `b * w` encode the vertex, vertex, and face sets of
the compact oriented surface. A connected planar rotation system has Euler
characteristic two.

The link is represented by its diagram's strand endpoints. At each vertex
there is a strand connecting the after-side of an incident edge to the
before-side of the next edge. An untwisted band would join before to after
across the edge. A half twist instead joins before to before and after to
after. The two strands cross in projection but do not meet in the link;
the common handedness does not affect the component relation. This includes
the knot case of a single component.

Reversing the white rotations gives another dessin. Its surface is the one
obtained by capping the boundary circles of the orientable half-twisted band
surface (the white disks receive the opposite orientation). The theorem
identifies its faces with the link components and relates its Euler
characteristic to that of the original Riemann surface. The topology here
is that of the oriented surfaces, not their complex moduli.
-/
namespace OMA.S_mo_275112

abbrev Cycles {E : Type} (p : Equiv.Perm E) :=
  Quotient (Relation.EqvGen.setoid fun x y => p x = y)

/-- Euler characteristic of the compact surface encoded by the dessin. -/
noncomputable def dessinEuler {E : Type} [Fintype E] (b w : Equiv.Perm E) : ℤ :=
  (Nat.card (Cycles b) : ℤ) + Nat.card (Cycles w) - Fintype.card E +
    Nat.card (Cycles (b * w))

inductive Port (E : Type) : Type
  | blackBefore : E → Port E
  | blackAfter : E → Port E
  | whiteBefore : E → Port E
  | whiteAfter : E → Port E

/-- Connections in the uniformly half-twisted diagram. -/
inductive Strand {E : Type} (b w : Equiv.Perm E) : Port E → Port E → Prop
  | black (e : E) : Strand b w (.blackAfter e) (.blackBefore (b e))
  | white (e : E) : Strand b w (.whiteAfter e) (.whiteBefore (w e))
  | before (e : E) : Strand b w (.blackBefore e) (.whiteBefore e)
  | after (e : E) : Strand b w (.blackAfter e) (.whiteAfter e)

abbrev LinkComponents {E : Type} (b w : Equiv.Perm E) :=
  Quotient (Relation.EqvGen.setoid (Strand b w))

/-- The face of the white-reversed dessin at an edge is the link component
at the black before-side of that edge. The Euler characteristic comparison
also gives twice the genus of the capped half-twisted surface: the original
face count minus the link component count. -/
theorem main : ∀ (E : Type) [Fintype E] [Nonempty E] (b w : Equiv.Perm E),
    (∀ e, b (b (b e)) = e ∧ b e ≠ e ∧ w (w (w e)) = e ∧ w e ≠ e) →
    (∀ e f, Relation.EqvGen (fun x y => b x = y ∨ w x = y) e f) →
    dessinEuler b w = 2 →
    (∃ equiv : Cycles (b * w.symm) ≃ LinkComponents b w,
      ∀ e : E, equiv (Quotient.mk _ e) = Quotient.mk _ (Port.blackBefore e)) ∧
    2 - dessinEuler b w.symm =
      (Nat.card (Cycles (b * w)) : ℤ) - Nat.card (LinkComponents b w) := by
  sorry

end OMA.S_mo_275112
