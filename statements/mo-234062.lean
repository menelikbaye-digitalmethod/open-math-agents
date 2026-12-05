import Mathlib

/-!
# Vanishing elementary symmetric polynomials from a system of complex equations

Source: https://mathoverflow.net/questions/234062
Credit: @MBMMurad

The question: let `a_1, …, a_N ∈ ℂ` satisfy
`∑_{j=1}^{N} ∑_{q=0}^{N-1-k} C(N-1, q) C(N-1, k+q) |a_j|^{2N-2k-2q-2} a_j^k = 0`
for all `k = 1, …, N-1`. "Prove that e_1(a_1, …, a_N) = ⋯ = e_{N-1}(a_1, …, a_N) = 0", where `e_k`
is the elementary symmetric polynomial of degree `k`.

Conventions: `|a_j|^{2N-2k-2q-2} = (|a_j|²)^{N-1-k-q}` with `|a_j|² = Complex.normSq (a_j)`;
`moment a r k` is the left-hand side with `r j` in place of `|a_j|²`; `elementary a k` is `e_k`.
-/

namespace OMA.S_mo_234062

/-- `∑_j ∑_{q=0}^{N-1-k} C(N-1,q) C(N-1,k+q) (r j)^{N-1-k-q} (a j)^k`. -/
def moment {R : Type*} [CommSemiring R] {N : ℕ} (a r : Fin N → R) (k : ℕ) : R :=
  ∑ j : Fin N, ∑ q ∈ Finset.range (N - k),
    ((N - 1).choose q : R) * ((N - 1).choose (k + q) : R) * r j ^ (N - 1 - k - q) * a j ^ k

/-- The elementary symmetric polynomial `e_k(a_1, …, a_N)`. -/
def elementary {R : Type*} [CommSemiring R] {N : ℕ} (a : Fin N → R) (k : ℕ) : R :=
  ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ j ∈ s, a j

theorem main : ∀ N : ℕ, ∀ a : Fin N → ℂ,
    (∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) →
    ∀ k : ℕ, 1 ≤ k → k < N → elementary a k = 0 := by
  sorry

end OMA.S_mo_234062
