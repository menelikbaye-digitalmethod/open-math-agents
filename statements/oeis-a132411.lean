import Mathlib

namespace OMA.S_oeis_a132411

open Polynomial Finset

/-- Factors numbered j+1,...,M in (q;q)_∞. -/
def tail {R : Type*} [CommRing R] (q : R) (j M : ℕ) : R :=
  ∏ i ∈ range M, if j ≤ i then 1-q^(i+1) else 1

/-- Bala's printed product begins at 2n+2. -/
def partialAt {R : Type*} [CommRing R] (x : R) (N : ℕ) : R :=
  ∑ n ∈ range N, x^(2*n)*tail (-x) (2*n+1) (2*N)

/-- The coefficient of q^d is determined by factors of degree at most d
and summands with 2n≤d, all present in this diagonal truncation. -/
noncomputable def series : PowerSeries ℤ :=
  PowerSeries.mk (fun d => (partialAt (X:ℤ[X]) (d+2)).coeff d)

noncomputable def squareSeries : PowerSeries ℤ := by
  classical exact PowerSeries.mk (fun d => if ∃ k : ℕ, (k+1)^2=d+1 then 1 else 0)

def Statement : Prop :=
  series=squareSeries ∧
  (∀ d N : ℕ, d+2≤N → (partialAt (X:ℤ[X]) N).coeff d=PowerSeries.coeff d squareSeries) ∧
  PowerSeries.coeff 0 series=1 ∧ PowerSeries.coeff 1 series=0

theorem main : Statement := by sorry
end OMA.S_oeis_a132411
