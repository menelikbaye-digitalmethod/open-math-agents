import Mathlib

/-!
# Fraction of an S_n-orbit on a hyperplane

Source: https://arxiv.org/abs/2001.09123
Credit: @max-otc

Conjecture: for n ≥ 3, the maximum of |H ∩ S_n v|, over hyperplanes H through the origin and
vectors v ∈ ℝ^n with distinct coordinates and coordinate sum nonzero, is (n-1)! for odd n
and n(n-2)! for even n.
Conventions: H = {x | ∑ w i * x i = 0} with w ≠ 0. Since v has distinct coordinates, the orbit
S_n v is in bijection with permutations, so |H ∩ S_n v| is the number of σ with
∑ w i * v (σ i) = 0.
-/

namespace OMA.S_arxiv_2001_09123

/-- Number of points of the orbit of `v` (indexed by permutations) lying on the hyperplane with
normal vector `w`. -/
noncomputable def cnt (n : ℕ) (w v : Fin n → ℝ) : ℕ :=
  {σ : Equiv.Perm (Fin n) | ∑ i, w i * v (σ i) = 0}.ncard

theorem main : ∀ n : ℕ, 3 ≤ n →
    IsGreatest
      {k : ℕ | ∃ w v : Fin n → ℝ, w ≠ 0 ∧ Function.Injective v ∧ ∑ i, v i ≠ 0 ∧
        k = cnt n w v}
      (if Odd n then (n - 1).factorial else n * (n - 2).factorial) := by
  sorry

end OMA.S_arxiv_2001_09123
