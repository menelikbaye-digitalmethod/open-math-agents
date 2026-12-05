import Mathlib

/-!
# OEIS A307933: Barker's conjectures for Hamiltonian paths in the antiprism graph

Source: https://oeis.org/A307933 (Eric W. Weisstein, May 06 2019), OEIS Foundation, CC BY-SA 4.0.
Conjectures from Colin Barker, Mar 29 2020, as listed in the entry's formula section.
Credit: @kaceymon

Entry A307933, offset 3: Number of (undirected) Hamiltonian paths in the n-antiprism graph.
Data: 120, 408, 1200, 3240, 8330, 20720, 50418, 120760, ...

Formalization notes:
* The n-antiprism graph (n ≥ 3) has 2n vertices placed on a circle, each joined to the vertices one
  and two steps away (MathWorld, "Antiprism Graph"): the circulant graph C_{2n}(1, 2). It is stated
  with Mathlib's `circulantGraph {1, 2}` on `ZMod (2 * n)`.
* A directed Hamiltonian path is a walk (Mathlib `Walk`) visiting every vertex exactly once
  (`Walk.IsHamiltonian`), recorded with its two endpoints. Each undirected Hamiltonian path has
  exactly two orientations (it has 2n ≥ 2 vertices), so a(n) is half the number of directed ones.
* The g.f. is A(x) = Sum_{n >= 3} a(n) x^n (the entry's offset), stated as A(x) D(x) = N(x) in the
  formal power series ring over the rationals, with N and D the entry's numerator and denominator as
  written; D has constant term 1, so this is the entry's quotient.
* The recurrence is stated in the integers for n > 11, as in the entry.
* main is the conjunction of the two conjectures.
-/

namespace OMA.S_oeis_a307933

open SimpleGraph PowerSeries

/-- The n-antiprism graph: vertices `ZMod (2 * n)`, each joined to the vertices at distance 1 and 2
around the circle. -/
abbrev antiprism (n : ℕ) : SimpleGraph (ZMod (2 * n)) := circulantGraph {1, 2}

/-- Directed Hamiltonian paths of the n-antiprism graph, with their endpoints. -/
def hamPaths (n : ℕ) : Set (Σ u v : ZMod (2 * n), (antiprism n).Walk u v) :=
  {p | p.2.2.IsHamiltonian}

/-- a(n): the number of undirected Hamiltonian paths in the n-antiprism graph. -/
noncomputable def a (n : ℕ) : ℕ := (hamPaths n).ncard / 2

/-- The sequence from the entry's offset 3. -/
noncomputable def A : PowerSeries ℚ := PowerSeries.mk fun n => if 3 ≤ n then (a n : ℚ) else 0

/-- Barker's conjectured g.f. and linear recurrence. -/
theorem main :
    A * ((1 - X) ^ 3 * (1 - X - 2 * X ^ 2 - X ^ 3) ^ 2) =
      2 * X ^ 3 * (60 - 96 * X - 60 * X ^ 2 + 84 * X ^ 3 + 61 * X ^ 4 - 73 * X ^ 5 - 41 * X ^ 6 +
        15 * X ^ 7 + 14 * X ^ 8) ∧
    ∀ n : ℕ, 11 < n →
      (a n : ℤ) = 5 * a (n - 1) - 6 * a (n - 2) - 4 * a (n - 3) + 7 * a (n - 4) + 5 * a (n - 5) -
        5 * a (n - 6) - 3 * a (n - 7) + a (n - 8) + a (n - 9) := by
  sorry

end OMA.S_oeis_a307933
