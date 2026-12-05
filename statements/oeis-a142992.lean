import Mathlib
namespace OMA.S_oeis_a142992

/-- The power series (1+x)/(1-x), whose positive coefficients are two. -/
noncomputable def kernel : PowerSeries ℝ := PowerSeries.mk fun n => if n=0 then 1 else 2

/-- In dimension n, the coefficient of degree s in kernel^n counts signed
integer vectors of taxicab length s. The C_n ball includes exactly the
even lengths 0,2,...,2k, since x and |x| have the same parity. -/
noncomputable def T (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), PowerSeries.coeff (2*j) (kernel^n)

/-- The term indexed by n=i+1 in the proposed main-diagonal series. -/
noncomputable def diagonal (i : ℕ) : ℝ :=
  (-1)^i * (5*(i+1)+3) / ((i+1)*(i+2)*T (i+1) (i+1)*T (i+2) (i+2))

def Statement : Prop :=
  Filter.Tendsto (fun N:ℕ => 4/3 + ∑ i ∈ Finset.range N, diagonal i)
    Filter.atTop (nhds (2*Real.log 2))

theorem main : Statement := by sorry
end OMA.S_oeis_a142992
