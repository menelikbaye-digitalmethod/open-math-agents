import Mathlib

/-!
# Entries of a shifted linear birth–death semigroup

Source: https://mathoverflow.net/questions/396846

A column is encoded by its ordinary generating function in the population
variable. The forward generator on such functions is
(1-z)(d-bz) times differentiation in z, minus the scalar shift.
The theorem gives the individual entries by a finite binomial sum, verifies the
forward equation and initial condition, and gives the composition law for the
one-particle generating function. The critical case b=d is included.
-/

namespace OMA.S_mo_396846

noncomputable def clock (b d t : ℝ) : ℝ :=
  if b = d then t else (Real.exp ((b-d)*t)-1)/(b-d)

noncomputable def flow (b d t z : ℝ) : ℝ :=
  1 - Real.exp ((b-d)*t)*(1-z)/(1+b*clock b d t*(1-z))

noncomputable def col (b d l : ℝ) (j : ℕ) (t z : ℝ) : ℝ :=
  Real.exp (-l*t) * flow b d t z ^ j

noncomputable def entry (b d l t : ℝ) (i j : ℕ) : ℝ :=
  let u := clock b d t
  let a := d*u/(1+b*u)
  let q := b*u/(1+b*u)
  let h := Real.exp ((b-d)*t)/(1+b*u)^2
  Real.exp (-l*t) * ∑ k ∈ Finset.range (j+1),
    (j.choose k:ℝ) * a^(j-k) * h^k *
      (if k=0 then if i=0 then 1 else 0 else
        if k ≤ i then ((i-1).choose (k-1):ℝ)*q^(i-k) else 0)

theorem main : ∀ (b d l : ℝ), 0 < b → 0 < d → ∀ (j : ℕ) (s t z : ℝ),
    0 ≤ s → 0 ≤ t → 0 < z → z < 1 →
    HasSum (fun i => entry b d l t i j * z^i) (col b d l j t z) ∧
    col b d l j 0 z = z^j ∧
    flow b d (t+s) z = flow b d t (flow b d s z) ∧
    HasDerivAt (fun x => col b d l j x z)
      ((1-z)*(d-b*z)*deriv (fun w => col b d l j t w) z - l*col b d l j t z) t := by
  sorry

end OMA.S_mo_396846
