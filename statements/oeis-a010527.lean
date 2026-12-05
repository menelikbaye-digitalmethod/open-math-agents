import Mathlib

/-!
# A010527: Decimal expansion of sqrt(3)/2.

Source: https://oeis.org/A010527
Credit: @prbuckley

The constant √3/2 is the height-to-base ratio of an equilateral triangle. A comment on the OEIS
entry (Charles R Greathouse IV, Dec 11 2012) records the Gilbert–Pollak conjecture: this constant
is the Steiner ratio ρ₂ of the Euclidean plane, "the least upper bound of the ratio of the length
of the Steiner minimal tree to the length of the minimal tree in dimension 2." See also Ivanov and
Tuzhilin, "The Steiner ratio Gilbert-Pollak conjecture is still open," Algorithmica 62 (2012)
(linked from the entry).

Standard reading (used below). The Steiner ratio of the plane is the infimum of
L_s(P) / L_m(P) over finite sets P of at least two points in ℝ² with positive minimum-spanning
length, where L_s(P) is the length of a Steiner minimal tree for P and L_m(P) is the length of a
minimum spanning tree for P. That infimum is at most √3/2 because the three vertices of an
equilateral triangle attain the value √3/2; the open content of the conjecture is that no point
set has a strictly smaller ratio. The OEIS phrase "least upper bound" of L_s/L_m would be the
trivial constant 1 (attained e.g. by collinear points). The standard name "Steiner ratio ρ₂" and
the identification with √3/2 are those of Gilbert and Pollak (1968): ρ₂ is the greatest lower
bound of L_s/L_m, equivalently the reciprocal of the least upper bound of L_m/L_s, which is
2/√3. This is the same statement already recorded for MathOverflow 144081 and for the Wikipedia
article on the Gilbert–Pollak conjecture.

Conventions.
- Points of the plane are vectors in `EuclideanSpace ℝ (Fin 2)`.
- `mstLength Q` is the infimum of the total Euclidean lengths of connected simple graphs on the
  finite vertex set `Q` (edges are straight segments). A minimum spanning tree realises this
  infimum when it exists; using an infimum avoids assuming attainment.
- `steinerLength P` is the infimum of `mstLength (P ∪ S)` over finite sets `S` of Steiner points.
- The ratio is taken only over sets with at least two points and with `0 < mstLength P`, so that
  the quotient is defined (coincident point-sets have spanning length zero).
-/

namespace OMA.S_oeis_a010527

/-- Minimum total Euclidean length of a connected simple graph on the point set `Q`. -/
noncomputable def mstLength (Q : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sInf {L | ∃ G : SimpleGraph Q, ∃ _ : DecidableRel G.Adj, G.Connected ∧
    L = ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun (x y : Q) =>
          dist (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)),
        fun x y => dist_comm _ _⟩ e}

/-- Length of a Steiner minimal tree of `P`: the infimum of `mstLength` after adding finitely
many Steiner points. -/
noncomputable def steinerLength (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sInf {L | ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), L = mstLength (P ∪ S)}

/-- The Steiner ratio ρ₂ of the Euclidean plane: the infimum of L_s(P) / L_m(P) over finite
point sets with at least two points and positive minimum-spanning length. -/
noncomputable def steinerRatio : ℝ :=
  sInf {r | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
    2 ≤ P.card ∧ 0 < mstLength P ∧ r = steinerLength P / mstLength P}

/-- Gilbert–Pollak conjecture: ρ₂ = √3/2. -/
theorem main : steinerRatio = Real.sqrt 3 / 2 := by
  sorry

end OMA.S_oeis_a010527
