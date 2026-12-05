import Mathlib

/-!
# A350541: Twin primes x, represented by their average, such that x is the first and x+18 the last of three successive twins

Source: https://oeis.org/A350541

Conjecture (Hardy-Littlewood k-tuple conjecture for OEIS A350541, as stated in the entry and its
linked note Test of the k-tuple conjecture by Gerhard Kirchner):
Every term `x` of A350541 (with `x > 6`) corresponds to one of two admissible prime 6-tuples
starting at `p = x - 1`:
- `H₁ = {0, 2, 6, 8, 18, 20}` (the triple of twins `(x, x + 6, x + 18)`), or
- `H₂ = {0, 2, 12, 14, 18, 20}` (the triple of twins `(x, x + 12, x + 18)`).

Let `N(n)` be the number of terms `x < n` in A350541, and for a finite set `H` of nonnegative
integers let `C(H) = ∏_q (1 - w(q, H) / q) / (1 - 1 / q)^|H|` be its Hardy-Littlewood singular
series constant, where the product runs over all primes `q` and `w(q, H)` is the number of
distinct residue classes of `H` modulo `q`. Then as `n → ∞`,
  `N(n) ~ (C(H₁) + C(H₂)) * ∫ t in 2..n, 1 / (log t)^6`.

Conventions:
- A twin prime pair is represented by its average `x` (OEIS A014574), meaning `x - 1` and `x + 1`
  are both prime.
- `x` is the first and `x + 18` the last of three successive twin primes iff `x` and `x + 18` are
  twin prime averages and there is a unique twin prime average strictly between `x` and `x + 18`.
- First terms of A350541: `12, 180, 810, 5640, 9420, 18042, ...`.
-/

namespace OMA.S_oeis_a350541

/-- `x` is the average of a twin prime pair (OEIS A014574): `x - 1` and `x + 1` are both prime. -/
def isTwinAvg (x : ℕ) : Prop :=
  (x - 1).Prime ∧ (x + 1).Prime

/-- `x` is in OEIS A350541: `x` is the first and `x + 18` is the last of three successive
twin prime pairs (represented by their averages). -/
def isA350541 (x : ℕ) : Prop :=
  isTwinAvg x ∧ isTwinAvg (x + 18) ∧ ∃! y, x < y ∧ y < x + 18 ∧ isTwinAvg y

open Classical in
/-- The number of terms of A350541 strictly less than `n`. -/
noncomputable def countA350541 (n : ℕ) : ℕ :=
  ((Finset.range n).filter isA350541).card

/-- The number of distinct residue classes of `H` modulo `q`. -/
def residueCount (q : ℕ) (H : Finset ℕ) : ℕ :=
  (H.image (· % q)).card

/-- The Hardy-Littlewood singular series constant for a finite set of shifts `H`. -/
noncomputable def hlConstant (H : Finset ℕ) : ℝ :=
  ∏' q : Nat.Primes, (1 - (residueCount (q : ℕ) H : ℝ) / (q : ℕ)) /
    (1 - 1 / ((q : ℕ) : ℝ)) ^ H.card

/-- The prime 6-tuple shifts corresponding to `(x, x + 6, x + 18)`. -/
def H₁ : Finset ℕ := {0, 2, 6, 8, 18, 20}

/-- The prime 6-tuple shifts corresponding to `(x, x + 12, x + 18)`. -/
def H₂ : Finset ℕ := {0, 2, 12, 14, 18, 20}

/-- Hardy-Littlewood k-tuple conjecture for OEIS A350541: the counting function of A350541
is asymptotic to `(C(H₁) + C(H₂)) * ∫_2^n dt / (log t)^6`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (countA350541 n : ℝ))
      (fun n : ℕ => (hlConstant H₁ + hlConstant H₂) *
        ∫ t in (2 : ℝ)..(n : ℝ), 1 / (Real.log t) ^ 6) := by
  sorry

end OMA.S_oeis_a350541
