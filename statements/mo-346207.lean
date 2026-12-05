import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.PowerSeries.Basic

namespace OMA.S_mo_346207

open Finset

/-- The source's symmetric sum with `k` parts and base `x`. -/
noncomputable def U {R : Type*} [Semiring R] (k : ℕ) (x : R) (n m : ℕ) : R :=
  ∑ a ∈ finsuppAntidiag (range k) n,
    (Nat.multinomial (range k) a : R) * (∑ i ∈ range k, x ^ (a i)) ^ m

/-- The outer variable marks `n` and the inner variable marks `m`. -/
noncomputable def doubleEGF {R : Type*} [Field R] (u : ℕ → ℕ → R) :
    PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun n => PowerSeries.mk fun m =>
    u n m / ((n.factorial : R) * m.factorial)

/-- The symmetric sums have a bivariate exponential generating function
obtained by raising the one-part series to the `k`th power. -/
theorem main :
    ∀ (R : Type) [Field R] [CharZero R] (k : ℕ) (x : R),
      doubleEGF (U k x) = doubleEGF (fun n m => x^(n*m)) ^ k := by
  sorry

end OMA.S_mo_346207
