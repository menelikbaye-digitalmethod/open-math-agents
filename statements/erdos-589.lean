import Mathlib

/-!
# Erdős Problem 589

Source: https://www.erdosproblems.com/589 ([Er84])
Credit: @ThomasRbr

## The problem

Let g(n) be maximal such that in any set of n points in ℝ² with no four points on a line there
exists a subset of g(n) points with no three points on a line. Estimate g(n).

The source page records: the trivial greedy algorithm gives g(n) ≫ n^(1/2). Erdős thought that
g(n) ≫ n, but in fact g(n) = o(n), which follows from the density Hales–Jewett theorem of
Furstenberg and Katznelson [FuKa91]. Füredi [Fu91b] proved n^(1/2) log n ≪ g(n) = o(n), and
Balogh and Solymosi [BaSo18] improved the upper bound to g(n) ≪ n^(5/6 + o(1)).

## Formalization notes

* Points are in `EuclideanSpace ℝ (Fin 2)`; a set of n points is a `Finset` of cardinality n
  (so the points are distinct). Lying on a line is Mathlib's `Collinear ℝ`.
* No four points on a line: no 4-element subset is collinear. No three points on a line: no
  3-element subset is collinear. (For a set of at least k points, having no k collinear points
  is equivalent to every k-subset being non-collinear, since any subset of a collinear set is
  collinear.)
* `g n` is the largest m such that every admissible n-point set contains a subset of m points with
  no three on a line, written as `sSup` of the set of such m. This set contains 0 and is bounded
  by n (there are n-point sets with no four on a line, e.g. n points on a parabola, and a subset
  of an n-point set has at most n points), so `sSup` is its maximum and not a junk value.
* The source asks to estimate g(n), an open-ended question. As for other open-ended problems,
  `main` states the recorded bounds: Füredi's lower bound c · n^(1/2) · log n ≤ g(n) for all
  sufficiently large n (some c > 0), g(n) = o(n), and the Balogh–Solymosi bound
  g(n) ≪ n^(5/6 + o(1)), read as g(n) = O(n^(5/6 + ε)) for every ε > 0. The greedy bound
  g(n) ≫ n^(1/2) is implied by Füredi's and is not stated separately.
-/

namespace OMA.S_erdos_589

open Filter Asymptotics

/-- No four points of `P` lie on a line. -/
def NoFourOnALine (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ S ⊆ P, S.card = 4 → ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))

/-- No three points of `Q` lie on a line. -/
def NoThreeOnALine (Q : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ S ⊆ Q, S.card = 3 → ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))

/-- g(n): the largest m such that every set of n points with no four on a line contains m points
with no three on a line. -/
noncomputable def g (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n → NoFourOnALine P →
    ∃ Q ⊆ P, Q.card = m ∧ NoThreeOnALine Q}

theorem main :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * Real.sqrt n * Real.log n ≤ (g n : ℝ)) ∧
    ((fun n : ℕ => (g n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε →
      (fun n : ℕ => (g n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ) / 6 + ε))) := by
  sorry

end OMA.S_erdos_589
