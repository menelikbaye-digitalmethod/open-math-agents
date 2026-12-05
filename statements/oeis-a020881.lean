import Mathlib

/-!
# OEIS A020881: Barker's conjectures for strong restricted edge-subgraphs of the Möbius ladder

Source: https://oeis.org/A020881 (OEIS Foundation, CC BY-SA 4.0); J. P. McSorley, Counting structures in
the Moebius ladder, Discrete Math. 184 (1998), 137-164.
Conjectures from Colin Barker, Dec 20 2019, as listed in the entry's formula section.
Credit: @kaceymon

Entry A020881, offset 2: Number of strong restricted edge-subgraphs in Moebius ladder M_n.
Data: 18, 102, 418, 2006, 8946, 41222, 187202, 855606, ...

Formalization notes:
* The Möbius ladder M_n (n ≥ 2) is the cycle on 2n vertices together with the n "rungs" joining
  opposite vertices: the circulant graph with jumps 1 and n on `ZMod (2 * n)` (Mathlib's
  `circulantGraph`). M_2 is the complete graph K_4.
* An edge-subgraph is a simple graph H ≤ M_n on the same vertex set (a subset of the edges).
* A strong restricted edge-subgraph of M_n is a spanning subgraph in which every vertex has
  degree 1 or 2. This is the definition used by the enumeration program linked from the entry
  (S. A. Irvine, joeis A020881). Checked by brute force against the listed terms a(2..7).
* The g.f. is A(x) = Sum_{n >= 2} a(n) x^n (the entry's offset), stated as A(x) D(x) = N(x) in the
  formal power series ring over the rationals, with N and D the entry's numerator and denominator:
  G.f.: 2*x^2*(9 + 33*x + 8*x^2 - 12*x^3) / ((1 + x)*(1 + 2*x)*(1 - 5*x + 2*x^2)).
  D has constant term 1, so this is the entry's quotient.
* The recurrence is stated in the integers for n > 5, as in the entry.
* main is the conjunction of the two conjectures.
-/

namespace OMA.S_oeis_a020881

open SimpleGraph PowerSeries

variable {n : ℕ}

/-- The Möbius ladder M_n: the 2n-cycle on `ZMod (2 * n)` together with the n rungs joining x and
x + n, i.e. the circulant graph with jumps 1 and n. -/
abbrev moebius (n : ℕ) : SimpleGraph (ZMod (2 * n)) := circulantGraph {1, (n : ZMod (2 * n))}

/-- The degree of v in an edge-subgraph H (any simple graph on the same vertices). -/
noncomputable def deg (H : SimpleGraph (ZMod (2 * n))) (v : ZMod (2 * n)) : ℕ := (H.neighborSet v).ncard


/-- a(n): the number of edge-subgraphs H of M_n counted by the entry. -/
noncomputable def a (n : ℕ) : ℕ :=
  {H : SimpleGraph (ZMod (2 * n)) | H ≤ moebius n ∧ ∀ v, 1 ≤ deg H v ∧ deg H v ≤ 2}.ncard

/-- The sequence from the entry's offset 2. -/
noncomputable def A : PowerSeries ℚ := PowerSeries.mk fun n => if 2 ≤ n then (a n : ℚ) else 0

/-- Barker's conjectured g.f. and linear recurrence. -/
theorem main :
    A * ((1 + X) * (1 + 2 * X) * (1 - 5 * X + 2 * X ^ 2)) =
      2 * X ^ 2 * (9 + 33 * X + 8 * X ^ 2 - 12 * X ^ 3) ∧
    ∀ n : ℕ, 5 < n →
      (a n : ℤ) = 2 * a (n - 1) + 11 * a (n - 2) + 4 * a (n - 3) - 4 * a (n - 4) := by
  sorry

end OMA.S_oeis_a020881
