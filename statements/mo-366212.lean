import Mathlib

/-!
# Infinite sum in power series ring

Source: https://mathoverflow.net/questions/366212
Credit: @yhay81

Let `R` be a commutative ring with `1`, let `A` be a prime ideal of `R[[x]]` with `x ∉ A`, and let
`f₁, f₂, ...` be elements of `A`. The question asks (1) whether
`f = f₁ + x f₂ + x² f₃ + ⋯` is a well defined element of `R[[x]]`, and (2) whether then `f ∈ A`.

Question (1) is answered by the definition below: the coefficient of `x^n` in `f` is the finite sum
`∑_{i ≤ n} coeff_{n-i}(f_{i+1})`. (Here the sequence is indexed from `0`, so `f i` stands for the
source's `f_{i+1}`.) The statement below is question (2), the claim that `f ∈ A` always holds.
The source writes "(prime) ideal"; the statement assumes that `A` is prime, which only adds a
hypothesis. The follow-up "under what conditions is (2) true" is not stated.
-/

namespace OMA.S_mo_366212

open PowerSeries

/-- The power series `f 0 + x * f 1 + x ^ 2 * f 2 + ⋯`, defined coefficientwise. -/
noncomputable def seriesSum {R : Type} [CommRing R] (f : ℕ → PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => ∑ i ∈ Finset.range (n + 1), coeff (n - i) (f i)

theorem main :
    ∀ (R : Type) [CommRing R] (A : Ideal (PowerSeries R)), A.IsPrime → (X : PowerSeries R) ∉ A →
      ∀ f : ℕ → PowerSeries R, (∀ i, f i ∈ A) → seriesSum f ∈ A := by
  sorry

end OMA.S_mo_366212
