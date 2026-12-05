import Mathlib

/-!
# Moments of the limiting squared singular-value law of a shifted iid matrix

Source: https://mathoverflow.net/questions/8558

Let a be the squared modulus of the shift. The usual Stieltjes equation
for the limiting law is 1/m = -w(1+m)+a/(1+m). Writing m(w)=-G(1/w)/w
turns it into the power-series equation below. The coefficient of X^k in G
is the kth moment. The theorem characterizes the solution of this equation
by an explicit single binomial sum valid for every k, including k=0.
-/

namespace OMA.S_mo_8558

open PowerSeries

noncomputable def moment (a : ℝ) (k : ℕ) : ℝ :=
  (∑ l ∈ Finset.range (k+1), ((2*k).choose (k-l):ℝ) * ((k+1).choose l:ℝ) * a^l) / (k+1)

theorem main : ∀ (a : ℝ) (G : PowerSeries ℝ),
    G*(1-X*G)^2 = 1-X*G+C a*(X*G) ↔
      ∀ k : ℕ, coeff k G = moment a k := by
  sorry

end OMA.S_mo_8558
