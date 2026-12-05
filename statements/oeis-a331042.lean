import Mathlib

/-!
# OEIS A331042: record inradii of integer triangles that are multiples of 1/4

Source: https://oeis.org/A331042
Credit: Sudharsan Rajendiran

For integer triangles with sides i <= j <= k, consider the squared inradius
rho^2 = (s - i)(s - j)(s - k)/s with s = (i + j + k)/2. Scanning the possible values of rho^2 in
increasing order, a value is a record when the number of triangles with this squared inradius
exceeds the number for every smaller value. A331042(n) is 4 rho^2 for the n-th record if the
record radius is a multiple of 1/4 (as in the entry: when 4 rho^2 is an integer), and 0
otherwise. The first two records are rho^2 = 1/12 and 35/52, giving a(1) = a(2) = 0.

The entry (Hugo Pfoertner, 2020) conjectures that all record radii except the first two are
multiples of 1/4, i.e. a(n) > 0 for all n > 2. We state: every record value rho^2 that has at
least two smaller record values satisfies 4 rho^2 = m for some integer m.

Conventions: triangles are triples (i, j, k) of naturals with 1 <= i <= j <= k < i + j;
with P = i + j + k we use rho^2 = (P - 2i)(P - 2j)(P - 2k)/(4P) over ℚ; counts are Set.ncard
(for each value only finitely many triangles occur).
-/

namespace OMA.S_oeis_a331042

/-- (i, j, k) is an integer triangle with 1 <= i <= j <= k. -/
def IsTri (t : ℕ × ℕ × ℕ) : Prop :=
  1 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.2.2 < t.1 + t.2.1

/-- The squared inradius of the triangle with sides i, j, k. -/
def r2 (t : ℕ × ℕ × ℕ) : ℚ :=
  (((t.1 + t.2.1 + t.2.2 : ℕ) : ℚ) - 2 * t.1) * (((t.1 + t.2.1 + t.2.2 : ℕ) : ℚ) - 2 * t.2.1) *
    (((t.1 + t.2.1 + t.2.2 : ℕ) : ℚ) - 2 * t.2.2) / (4 * ((t.1 + t.2.1 + t.2.2 : ℕ) : ℚ))

/-- The number of integer triangles with squared inradius q. -/
noncomputable def cnt (q : ℚ) : ℕ :=
  Set.ncard {t : ℕ × ℕ × ℕ | IsTri t ∧ r2 t = q}

/-- q is a record value of the squared inradius. -/
def IsRecord (q : ℚ) : Prop :=
  0 < cnt q ∧ ∀ q' : ℚ, q' < q → cnt q' < cnt q

theorem main : ∀ q : ℚ, IsRecord q → 2 ≤ Set.ncard {q' : ℚ | IsRecord q' ∧ q' < q} →
    ∃ m : ℤ, 4 * q = m := by
  sorry

end OMA.S_oeis_a331042
