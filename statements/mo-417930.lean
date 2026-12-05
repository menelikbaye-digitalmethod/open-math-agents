import Mathlib

/-!
# Coefficients of twice the half-sum of positive roots in type A

For a finite Cartan datum, 2 rho is the sum of the positive roots, written as the sum of n_i alpha_i
over the simple roots. The question asks for the significance of the integers n_i (tabulated in
Bourbaki). We formalize only the type A_(N-1) case for N <= 9, realised in coordinates in
Z^N: the positive roots are e_i - e_j (i < j), the simple roots are alpha_i = e_i - e_(i+1) for
i + 1 < N, and the claim is that the sum of the positive roots equals the sum over i of
(i+1)(N-1-i) alpha_i, i.e. n_i = i(N-i) in 1-based indexing.

Source: https://mathoverflow.net/questions/417930
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_417930

/-- Standard basis vector `e_i` of `ℤ^N`. -/
def e {N : ℕ} (i : Fin N) : Fin N → ℤ := Pi.single i 1

/-- The sum of all positive roots `e_i - e_j` (`i < j`) of type `A_{N-1}`. -/
def twoRho (N : ℕ) : Fin N → ℤ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (e i - e j)

/-- The simple root `α_i = e_i - e_{i+1}` (for `i + 1 < N`). -/
def alpha {N : ℕ} (i : Fin N) (h : i.val + 1 < N) : Fin N → ℤ := e i - e ⟨i.val + 1, h⟩

theorem main : ∀ N : ℕ, 2 ≤ N → N ≤ 9 →
    twoRho N = ∑ i : Fin N, if h : i.val + 1 < N then
      (((i.val + 1) * (N - 1 - i.val) : ℕ) : ℤ) • alpha i h else 0 := by
  sorry

end OMA.S_mo_417930
