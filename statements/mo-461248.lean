import Mathlib

/-!
# Circulant +-1 matrices with 2AA^T + BB^T + CC^T = (4n+4)I - 4J
The question asks for which orders n the matrix equation
2 A A^T + B B^T + C C^T = (4n+4) I - 4 J has a solution in n x n circulant
matrices A, B, C with entries +-1 (I the identity, J the all-ones matrix).
A circulant matrix is given by its first column a : Fin n -> Z via
A i j = a (i - j) (subtraction in Fin n is modular). This statement formalizes
only the finite special case n = 1, ..., 7: for each such order a solution
exists. The entry (i, j) of 2AA^T + BB^T + CC^T is written out as a sum.

Source: https://mathoverflow.net/questions/461248

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_461248

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 7 →
    ∃ a b c : Fin n → ℤ,
      (∀ i, a i = 1 ∨ a i = -1) ∧ (∀ i, b i = 1 ∨ b i = -1) ∧
      (∀ i, c i = 1 ∨ c i = -1) ∧
      ∀ i j : Fin n,
        ∑ k : Fin n, (2 * (a (i - k) * a (j - k)) + b (i - k) * b (j - k)
            + c (i - k) * c (j - k))
          = (4 * (n : ℤ) + 4) * (if i = j then 1 else 0) - 4 := by sorry

end OMA.S_mo_461248
