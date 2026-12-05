import Mathlib

/-!
# Upper bounds for Gegenbauer functions of non-integer degree

Source: https://mathoverflow.net/questions/496065
Cross-post: https://math.stackexchange.com/questions/5073844
Credit: @matteson

The source uses the normalized Gegenbauer function given explicitly by ₂F₁,
not the usual unnormalized Gegenbauer polynomial. We use Mathlib's ordinary
hypergeometric function with exactly those parameters. On (-1,1] its argument
(1-x)/2 belongs to [0,1), inside the defining series' convergence disk.

The question asks whether sup C = C(1) = 1 for all λ ≥ 0 and degrees in the
union of [2m,2m+1]. `main` expresses the supremum claim as an attained greatest
value and explicitly includes the normalization C(1)=1. There is no absolute
value: for the noninteger degrees the function may diverge to -∞ near -1.
The integer endpoints and m=0 interval are already known in the source; they
remain in the stated union. No claim on the intervening degree intervals is
added. The left endpoint x=-1 is excluded and x=1 is included.

These functions solve the Gegenbauer ODE
(1-x²)y'' - (2λ+1)xy' + ν(2λ+ν)y = 0.
Bounds on its normalized solutions are useful in spectral approximation and
ODE analysis. Related weighted asymptotic bounds in Liu--Wang,
arXiv:1709.06268, do not directly state this unweighted upper bound of 1.
-/

namespace OMA.S_mo_496065

noncomputable def gegenbauer (ℓ ν x : ℝ) : ℝ :=
  ordinaryHypergeometric (-ν) (2 * ℓ + ν) (ℓ + 1 / 2) ((1 - x) / 2)

theorem main :
    ∀ ℓ : ℝ, 0 ≤ ℓ → ∀ m : ℕ, ∀ ν : ℝ,
      ν ∈ Set.Icc (2 * (m : ℝ)) (2 * (m : ℝ) + 1) →
        gegenbauer ℓ ν 1 = 1 ∧
        IsGreatest (gegenbauer ℓ ν '' Set.Ioc (-1 : ℝ) 1) 1 := by
  sorry

end OMA.S_mo_496065
