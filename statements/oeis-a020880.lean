import Mathlib

/-!
# OEIS A020880: Barker's conjectures for strong elementary edge-subgraphs of the Möbius ladder

Source: https://oeis.org/A020880 (OEIS Foundation, CC BY-SA 4.0); J. P. McSorley, Counting structures in
the Moebius ladder, Discrete Math. 184 (1998), 137-164.
Conjectures from Colin Barker, Dec 20 2019, as listed in the entry's formula section.
Credit: @kaceymon

Entry A020880, offset 2: Number of strong elementary edge-subgraphs in Moebius ladder M_n.
Data: 6, 21, 26, 81, 129, 349, 650, 1614, ...

Formalization notes:
* The Möbius ladder M_n (n ≥ 2) is the cycle on 2n vertices together with the n "rungs" joining
  opposite vertices: the circulant graph with jumps 1 and n on `ZMod (2 * n)` (Mathlib's
  `circulantGraph`). M_2 is the complete graph K_4.
* An edge-subgraph is a simple graph H ≤ M_n on the same vertex set (a subset of the edges).
* A strong elementary edge-subgraph of M_n is an elementary one (spanning, components single
  vertices, single edges or cycles) with no isolated vertex, so its components are single edges
  and cycles. ("Strong" is read as: no isolated vertex; this reading reproduces the data.)
  Checked by brute force against the listed terms a(2..7).
* The g.f. is A(x) = Sum_{n >= 2} a(n) x^n (the entry's offset), stated as A(x) D(x) = N(x) in the
  formal power series ring over the rationals, with N and D the entry's numerator and denominator:
  G.f.: x^2*(6 + 9*x - 46*x^2 - 22*x^3 + 74*x^4 + 16*x^5 - 38*x^6 - 3*x^7 + 6*x^8) / ((1 - x)*(1 + x)*(1 + x - x^2)*(1 - x - x^2)*(1 - 2*x - x^2 + x^3)).
  D has constant term 1, so this is the entry's quotient.
* The recurrence is stated in the integers for n > 10, as in the entry.
* main is the conjunction of the two conjectures.
-/

namespace OMA.S_oeis_a020880

open SimpleGraph PowerSeries

variable {n : ℕ}

/-- The Möbius ladder M_n: the 2n-cycle on `ZMod (2 * n)` together with the n rungs joining x and
x + n, i.e. the circulant graph with jumps 1 and n. -/
abbrev moebius (n : ℕ) : SimpleGraph (ZMod (2 * n)) := circulantGraph {1, (n : ZMod (2 * n))}

/-- The degree of v in an edge-subgraph H (any simple graph on the same vertices). -/
noncomputable def deg (H : SimpleGraph (ZMod (2 * n))) (v : ZMod (2 * n)) : ℕ := (H.neighborSet v).ncard

/-- Elementary: every connected component of H is a single vertex, a single edge or a cycle. With all
degrees at most 2, a component is a single vertex or a single edge exactly when it has at most 2
vertices, and a cycle exactly when all its vertices have degree 2. -/
def Elementary (H : SimpleGraph (ZMod (2 * n))) : Prop :=
  (∀ v, deg H v ≤ 2) ∧ ∀ c : H.ConnectedComponent, c.supp.ncard ≤ 2 ∨ ∀ v ∈ c.supp, deg H v = 2

/-- a(n): the number of edge-subgraphs H of M_n counted by the entry. -/
noncomputable def a (n : ℕ) : ℕ :=
  {H : SimpleGraph (ZMod (2 * n)) | H ≤ moebius n ∧ Elementary H ∧ ∀ v, 1 ≤ deg H v}.ncard

/-- The sequence from the entry's offset 2. -/
noncomputable def A : PowerSeries ℚ := PowerSeries.mk fun n => if 2 ≤ n then (a n : ℚ) else 0

/-- Barker's conjectured g.f. and linear recurrence. -/
theorem main :
    A * ((1 - X) * (1 + X) * (1 + X - X ^ 2) * (1 - X - X ^ 2) * (1 - 2 * X - X ^ 2 + X ^ 3)) =
      X ^ 2 * (6 + 9 * X - 46 * X ^ 2 - 22 * X ^ 3 + 74 * X ^ 4 + 16 * X ^ 5 - 38 * X ^ 6 - 3 * X ^ 7 + 6 * X ^ 8) ∧
    ∀ n : ℕ, 10 < n →
      (a n : ℤ) = 2 * a (n - 1) + 5 * a (n - 2) - 9 * a (n - 3) - 8 * a (n - 4) + 12 * a (n - 5) + 5 * a (n - 6) - 6 * a (n - 7) - a (n - 8) + a (n - 9) := by
  sorry

end OMA.S_oeis_a020880
