import Mathlib

/-!
# A356111: ordered posets on [n] with no 3-element antichain, and a conjectured g.f.

Source: https://oeis.org/A356111

Credit: @max-otc

Claim: the o.g.f. of A356111 equals 2 - 2*x/(B(x)-1+x), where B(x) is the o.g.f. of the Baxter numbers A001181.
Conventions: a(n) counts partial orders R on Fin n (offset 0) with x R y implying x < y and no 3 pairwise incomparable elements.
Baxter numbers: B(0)=1, B(n)=sum_{k=1}^n C(n+1,k-1)C(n+1,k)C(n+1,k+1)/(C(n+1,1)C(n+1,2)), taken in ℚ.
Since B(x)-1+x has zero constant term, the identity is stated in the equivalent cleared form G*D = 2*D - 2*x with D = B-1+x (D ≠ 0, and power series over ℚ form a domain).
-/

namespace OMA.S_oeis_a356111

/-- Number of ordered posets on Fin n of width at most 2. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun r =>
    (∀ x y, r x y = true → x < y) ∧
    (∀ x y z, r x y = true → r y z = true → r x z = true) ∧
    (∀ x y z, ¬ ((x ≠ y ∧ r x y = false ∧ r y x = false) ∧
                 (y ≠ z ∧ r y z = false ∧ r z y = false) ∧
                 (x ≠ z ∧ r x z = false ∧ r z x = false)))
  )).card

/-- Baxter numbers (A001181) as rationals. -/
def baxter (n : ℕ) : ℚ :=
  if n = 0 then 1 else
  ∑ k ∈ Finset.Icc 1 n,
    ((((n + 1).choose (k - 1) : ℕ) : ℚ) * (((n + 1).choose k : ℕ) : ℚ) *
      (((n + 1).choose (k + 1) : ℕ) : ℚ)) /
    ((((n + 1).choose 1 : ℕ) : ℚ) * (((n + 1).choose 2 : ℕ) : ℚ))

theorem main :
    (PowerSeries.mk (fun n => (a n : ℚ))) *
        (PowerSeries.mk (fun n => baxter n) - 1 + PowerSeries.X)
      = 2 * (PowerSeries.mk (fun n => baxter n) - 1 + PowerSeries.X)
        - 2 * PowerSeries.X := by
  sorry

end OMA.S_oeis_a356111
