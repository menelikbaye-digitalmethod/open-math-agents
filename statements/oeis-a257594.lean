import Mathlib

/-!
# A257594: Circles of the hexagonal packing enclosed by a closed chain of n circles

Source: https://oeis.org/A257594
Credit: @sarrazola

Definition (name of the entry): consider the hexagonal lattice packing of circles; a(n) is the
maximum number of circles that can be enclosed by a closed chain of n circles.

Conjecture (R. J. Mathar, Jul 14 2015, in the formula section of the entry):
a(n) = 1 + (A069813(n) - n)/2 = A001399(n-6), which means the g.f. is
x^6 / ((1+x)(1+x+x^2)(1-x)^3).

Formalization notes.
* The circles of the hexagonal packing have diameter 1 and their centers form the triangular
  lattice; the circle indexed by (a, b) in Z x Z has center a*(1,0) + b*(1/2, sqrt 3/2). Two
  circles touch exactly when their indices differ by one of (1,0), (0,1), (-1,1) or their
  negatives (the six neighbours).
* A closed chain of n circles is a cyclic sequence of n distinct circles of the packing in which
  each circle touches the next one, and the last touches the first (indices in Fin n, successor
  `finRotate n`).
* A circle is enclosed by the chain when its center lies off the closed polygonal curve through
  the centers of the chain (the union of the segments joining consecutive centers) and in a
  bounded connected component of the complement of that curve. In particular the circles of the
  chain itself are not counted.
* a(n) is the supremum (a maximum: the counts are bounded) of the number of enclosed circles
  over all closed chains of n circles; it is 0 when there is no chain, as for small n.
* A001399(m) is the number of partitions of m into at most 3 parts; its g.f.
  1/((1-x)(1-x^2)(1-x^3)) times x^6 is exactly x^6/((1+x)(1+x+x^2)(1-x)^3), so the conjecture
  says a(n) = 0 for n < 6 and a(n) = A001399(n-6) for n >= 6 (agreeing with the data
  0,0,0,0,0,0,1,1,2,3,4,5,7,8,10 for n = 0..14).
-/

namespace OMA.S_oeis_a257594

/-- The center in the plane of the circle with lattice index (a, b). -/
noncomputable def center (p : ℤ × ℤ) : ℝ × ℝ :=
  ((p.1 : ℝ) + (p.2 : ℝ) / 2, (p.2 : ℝ) * (Real.sqrt 3 / 2))

/-- Two circles of the hexagonal packing touch: their indices are neighbours in the
triangular lattice. -/
def Touch (p q : ℤ × ℤ) : Prop :=
  q - p ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Set (ℤ × ℤ))

/-- A closed chain of n circles: n distinct circles, each touching the next one cyclically. -/
def IsClosedChain (n : ℕ) (c : Fin n → ℤ × ℤ) : Prop :=
  Function.Injective c ∧ ∀ i : Fin n, Touch (c i) (c (finRotate n i))

/-- The closed polygonal curve through the centers of the circles of the chain. -/
def curve (n : ℕ) (c : Fin n → ℤ × ℤ) : Set (ℝ × ℝ) :=
  ⋃ i : Fin n, segment ℝ (center (c i)) (center (c (finRotate n i)))

/-- The circle p is enclosed by the chain c: its center is off the curve and lies in a bounded
connected component of the complement of the curve. -/
def IsEnclosed (n : ℕ) (c : Fin n → ℤ × ℤ) (p : ℤ × ℤ) : Prop :=
  center p ∉ curve n c ∧
    Bornology.IsBounded (connectedComponentIn (curve n c)ᶜ (center p))

/-- a(n): the maximum number of circles enclosed by a closed chain of n circles. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ c : Fin n → ℤ × ℤ, IsClosedChain n c ∧
    Nat.card {p : ℤ × ℤ // IsEnclosed n c p} = m}

/-- A001399(m): the number of partitions of m into at most 3 parts. -/
def A001399 (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun π : Nat.Partition m => π.parts.card ≤ 3)).card

theorem main : ∀ n : ℕ, a n = if n < 6 then 0 else A001399 (n - 6) := by
  sorry

end OMA.S_oeis_a257594
