import Mathlib

/-!
# Behavior of elementary symmetric polynomials near zero sets

Source: https://mathoverflow.net/questions/185330
Credit: @zarnab222-dev

The source recalls: the set of points x in R^n with sigma_k(x) = 0 = sigma_{k+1}(x), where sigma_k
is the k-th elementary symmetric function of the coordinates, is given by exactly the points with
n-k+1 coordinates equal to zero. This states the cases n <= 4 of that claim, for every k with
1 <= k <= n-1: sigma_k(x) = 0 and sigma_{k+1}(x) = 0 hold if and only if at least n-k+1 coordinates
of x vanish. Here sigma_k(x) is the sum over k-element sets s of indices of the product of x i
over i in s.
-/

namespace OMA.S_mo_185330

/-- The k-th elementary symmetric function of the coordinates of `x`. -/
def sigma (n k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, x i

/-- The number of vanishing coordinates of `x`. -/
noncomputable def zeros (n : ℕ) (x : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter (fun i => x i = 0)).card

theorem main : ∀ n : ℕ, n ≤ 4 → ∀ k : ℕ, 1 ≤ k → k + 1 ≤ n → ∀ x : Fin n → ℝ,
    (sigma n k x = 0 ∧ sigma n (k + 1) x = 0 ↔ n - k + 1 ≤ zeros n x) := by
  sorry

end OMA.S_mo_185330
