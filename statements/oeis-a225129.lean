import Mathlib

namespace OMA.S_oeis_a225129

open Filter

/-- The increasing primes in the residue class a modulo q, indexed from zero. -/
noncomputable def primesIn (q a n : ℕ) : ℕ :=
  Nat.nth (fun p => p.Prime ∧ p ≡ a [MOD q]) n

noncomputable def primeSeries (p : ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (p n : ℚ))

/-- The rational convolution inverse, before taking reduced numerators. -/
noncomputable def reciprocal (p : ℕ → ℕ) (n : ℕ) : ℚ :=
  PowerSeries.coeff n (primeSeries p)⁻¹

noncomputable def numerator (p : ℕ → ℕ) (n : ℕ) : ℤ := (reciprocal p n).num

/-- Every continuation of the proposed negative decimal prefix lies in
the closed interval with endpoints −(v+1)/10^d and −v/10^d. -/
def prefixLimit (p : ℕ → ℕ) (v d : ℕ) : Prop := ∃ L : ℝ,
  -(((v:ℝ)+1)/10^d) ≤ L ∧ L ≤ -((v:ℝ)/10^d) ∧
  Tendsto (fun n => (numerator p (n+1) : ℝ) / (numerator p n : ℝ)) atTop (nhds L)

/-- Clark Kimberling's conjecture for A225129, −1.59045463062282…. -/
def Statement : Prop := prefixLimit (primesIn 4 1) 159045463062282 14

theorem main : Statement := by sorry

end OMA.S_oeis_a225129
