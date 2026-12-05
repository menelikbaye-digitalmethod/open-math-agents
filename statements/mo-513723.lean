import Mathlib

/-!
# All-order asymptotics of a sum of sine powers

Source: https://mathoverflow.net/questions/513723
Credit: @strickvl

The array A gives the asymptotic coefficients in x after extracting y^j
from the source's gamma quotient. Writing y = u² avoids differentiating
a square root at zero. The Taylor coefficient of order 2j in u is the
coefficient of order j in y. The two sums below are finite truncations.
-/

namespace OMA.S_mo_513723

open Filter

noncomputable def gammaMoment (j : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv (2*j) (fun u : ℝ =>
    Real.sqrt x * Real.Gamma (x/4+1/2) * Real.Gamma (x/4+1) /
      Complex.normSq (Complex.Gamma (((x/4+1 : ℝ) : ℂ) + (u : ℂ)*Complex.I))) 0 /
    ((2*j).factorial : ℝ)

noncomputable def center (A : ℕ → ℕ → ℝ) (m n J : ℕ) : ℝ :=
  let x : ℝ := (m : ℝ) * n
  (n : ℝ) / (Real.sqrt Real.pi * Real.sqrt x) *
    ∑ k ∈ Finset.range (J+1), (1/x^k) *
      ∑ j ∈ Finset.range (k+1),
        (∏ l ∈ Finset.range (2*j), ((k : ℝ)+1/2+l)) *
          A k j / Real.pi^(2*j)

noncomputable def endpoint (m n J : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 J, ∑ j ∈ Finset.range (J+1),
    if m*i+2*j ≤ J then
      iteratedDeriv (2*j) (fun z : ℝ => Real.sinc z ^ (m*i)) 0 /
        ((2*j).factorial : ℝ) * (Real.pi*i/n)^(m*i+2*j)
    else 0

noncomputable def sineSum (m n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, Real.sin (Real.pi*i/n) ^ (m*i)

theorem main : ∃ A : ℕ → ℕ → ℝ,
    (∀ j K : ℕ, Tendsto (fun x : ℝ =>
      x^K * (gammaMoment j x - ∑ k ∈ Finset.range (K+1), A k j / x^k))
      atTop (nhds 0)) ∧
    ∀ m : ℕ, 1 ≤ m → ∀ J : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → |sineSum m n - center A m n J - endpoint m n J| ≤
        C / ((n : ℝ)^J * Real.sqrt n) := by
  sorry

end OMA.S_mo_513723
