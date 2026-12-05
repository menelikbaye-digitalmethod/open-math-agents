import Mathlib

/-!
# OEIS A133857: the base-eighteen repunit-prime count

Source: https://oeis.org/A133857
Credit: Paul Bourdelais

A133857 records exponents `k` for which `(18^k - 1) / 17` is prime. The entry
links Bourdelais's Generalized Repunit Conjecture. The first counting prediction
in that source is that the number of repunit primes at most `x` is asymptotic
to `exp(γ) * log_b (log_b x)`, where `γ` is the Euler–Mascheroni constant. We
state this for base eighteen. Repunit values increase strictly with `k`, so
counting the corresponding exponents counts each represented prime once.
-/

namespace OMA.S_oeis_a133857

/-- The value of the base-eighteen repunit of length `k`. -/
def repunit (k : ℕ) : ℕ := (18 ^ k - 1) / 17

/-- The number of base-eighteen prime repunits at most `x`. -/
def count (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun k => (repunit k).Prime ∧ repunit k ≤ x).card

/-- The base-eighteen case of the conjectured counting asymptotic. -/
theorem main : Filter.Tendsto (fun x : ℕ =>
    (count x : ℝ) / Real.logb 18 (Real.logb 18 (x : ℝ)))
    Filter.atTop (nhds (Real.exp Real.eulerMascheroniConstant)) := by
  sorry

end OMA.S_oeis_a133857
