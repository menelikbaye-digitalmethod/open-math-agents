import Mathlib

/-!
# OEIS A290347: numerators of the Harary index of the halved n-cube graph

Source: https://oeis.org/A290347 (OEIS Foundation, CC BY-SA 4.0).

Entry, offset 1: Numerators of the Harary index for the n-halved cube graph.
Data: 0, 1, 6, 26, 100, 1096, 3920, 13936, 16544, 296256, 1068672, 11652352, 42658304,
1100471296, 4079876096, 15205967872, 56939270144, 642281037824, ...
Comment section (Thomas Ordowski, Mar 30 2025): For p > 3, if p is prime, then p^2 divides
a(p). Conjecture: for n > 3, if n^2 divides a(n), then n is prime.

Formalization notes:
* A vertex of the n-cube, a binary word of length n, is encoded by its support, a finset of
  `Fin n`. The halved n-cube graph `halvedCube n` has the words of even weight as vertices
  (`V n`), two of them adjacent when they differ in exactly two coordinates, i.e. when the
  symmetric difference of their supports has two elements.
* The Harary index of a connected graph is the sum, over unordered pairs of distinct vertices,
  of the reciprocal of their distance. `harary n` is half the sum over ordered pairs of distinct
  vertices of `1 / dist`, with `SimpleGraph.dist` the graph distance.
* `a n` is the numerator of this rational number in lowest terms (`Rat.num`), the OEIS entry;
  the denominators are A290348.
-/

namespace OMA.S_oeis_a290347

/-- Even-weight binary words of length `n`, encoded by their supports. -/
abbrev V (n : ℕ) := {s : Finset (Fin n) // Even s.card}

/-- The halved `n`-cube graph: even-weight words at Hamming distance 2 are adjacent. -/
def halvedCube (n : ℕ) : SimpleGraph (V n) where
  Adj s t := (symmDiff s.1 t.1).card = 2
  symm := ⟨fun s t h => by simpa [symmDiff_comm] using h⟩
  loopless := ⟨fun s h => by simp at h⟩

/-- The Harary index of the halved `n`-cube graph. -/
noncomputable def harary (n : ℕ) : ℚ :=
  (∑ u : V n, ∑ v : V n, if u = v then 0 else 1 / ((halvedCube n).dist u v : ℚ)) / 2

/-- A290347: the numerator of the Harary index of the halved `n`-cube graph. -/
noncomputable def a (n : ℕ) : ℤ := (harary n).num

theorem main : ∀ n : ℕ, 3 < n → (n : ℤ) ^ 2 ∣ a n → n.Prime := by
  sorry

end OMA.S_oeis_a290347
