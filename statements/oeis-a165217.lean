import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Regions cut out by diagonals parallel to the sides of a regular polygon

Source: https://oeis.org/A165217
Conjecture by Thomas Young, December 23, 2018.
Credit: @darylmartis
-/

namespace OMA.S_oeis_a165217

open Finset

abbrev K (m : ℕ) := CyclotomicField (2 * m) ℚ

/-- Identify the primitive root with exp(πi/m) in a complex embedding. Its
powers then give the vertices in cyclic order. Choosing another primitive root
preserves all polynomial equalities used in the incidence test below. -/
noncomputable def root (m : ℕ) : K m :=
  if h : m = 0 then 0 else
    letI : NeZero m := ⟨h⟩
    letI : NeZero ((2 * m : ℕ) : ℚ) :=
      ⟨Nat.cast_ne_zero.mpr (mul_ne_zero (by decide) h)⟩
    letI : IsCyclotomicExtension {2 * m} ℚ (K m) :=
      CyclotomicField.isCyclotomicExtension (2 * m) ℚ
    IsCyclotomicExtension.zeta (2 * m) ℚ (K m)

/-- The chord with unit-circle endpoints a,b has equation
z + ab conj(z) = a + b. Eliminating z and conj(z) from the three chord
equations gives this determinant. -/
def det {F : Type*} [Field F] (a b c d e f : F) : F :=
  (a * b - c * d) * (a + b - e - f) - (a * b - e * f) * (a + b - c - d)

/-- A third chord passes through the finite crossing of the first two.
Distinct chords at an interior point have distinct endpoints. -/
def extra {F : Type*} [Field F] (a b c d e f : F) : Prop :=
  a ≠ c ∧ a ≠ e ∧ c ≠ e ∧ b ≠ d ∧ b ≠ f ∧ d ≠ f ∧
    a * b ≠ c * d ∧ det a b c d e f = 0

/-- The chord from vertex i to vertex j is parallel to a side exactly when
i+j is odd: its direction is π/2 + π(i+j)/(2m) modulo π. Thus every chord
in this arrangement has one even and one odd endpoint. At the crossing of
(0,2k+1) and (2u,2v+1), count those two chords and every additional chord
through their intersection. -/
noncomputable def mult (m k u v : ℕ) : ℕ := by
  classical
  exact 2 + ((range m ×ˢ range m).filter fun p =>
    extra 1 (root m ^ (2 * k + 1)) (root m ^ (2 * u)) (root m ^ (2 * v + 1))
      (root m ^ (2 * p.1)) (root m ^ (2 * p.2 + 1))).card

/-- Euler's region count for the polygon dissection. The sides enclose one
region and the m(m−2) proper diagonals each add one. An interior crossing of
r diagonals adds a further r−1. The ordered pairs through this crossing number
r(r−1), so giving each pair weight 1/r counts it with exactly that contribution.

Rotate the even endpoint of the first chord to zero (m choices). Its odd endpoint
is 2k+1. A second chord crosses it iff its endpoints alternate with the first:
one lies strictly between 0 and 2k+1 and the other strictly beyond 2k+1. The
two summands distinguish which of those endpoints is even. Boundary edges
have no crossing pairs in this sum. -/
noncomputable def a (m : ℕ) : ℚ :=
  1 + (m : ℚ) * ((m : ℚ) - 2) + m * ∑ k ∈ range m, ∑ i ∈ range k,
    ∑ j ∈ range (m - 1 - k),
      (1 / (mult m k (i + 1) (k + 1 + j) : ℚ) +
       1 / (mult m k (k + 1 + j) i : ℚ))

/-- The sequence starts at index 3, so its even indices 2n start at n = 2. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    a (2 * n) =
      (2 * (n : ℚ) - 1) * (4 * (n : ℚ) ^ 3 - 4 * (n : ℚ) ^ 2 + 6 * n - 3) / 3 := by
  sorry

end OMA.S_oeis_a165217
