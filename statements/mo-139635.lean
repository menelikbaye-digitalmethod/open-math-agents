import Mathlib

/-!
# Singular values of upper-triangular Toeplitz matrices

Source: https://mathoverflow.net/questions/139635
Credit: @petepp2

Let `S` be the `n × n` nilpotent shift matrix (`S_{i,i+1} = 1`, all other entries `0`). Given
nonnegative reals `m₁, …, m_n`, are there unitary `U, V` and complex numbers `c₀, …, c_{n-1}` with
`U · diag(m₁, …, m_n) · V = ∑_k c_k S^k`? Equivalently, is every multiset of `n` nonnegative reals
the multiset of singular values of an upper-triangular Toeplitz matrix? The poser proves `n = 2`;
numerics suggest yes for `n = 4`.

We state the positive answer.
-/

namespace OMA.S_mo_139635

/-- The nilpotent shift matrix. -/
def shift (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun i j => if j.val = i.val + 1 then 1 else 0

/-- MathOverflow 139635: every multiset of nonnegative reals is the multiset of singular values of
an upper-triangular Toeplitz matrix. -/
theorem main : ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 ≤ m i) →
    ∃ (U V : Matrix.unitaryGroup (Fin n) ℂ) (c : Fin n → ℂ),
      (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i => (m i : ℂ)) *
          (V : Matrix (Fin n) (Fin n) ℂ) = ∑ k : Fin n, c k • shift n ^ (k : ℕ) := by
  sorry

end OMA.S_mo_139635
