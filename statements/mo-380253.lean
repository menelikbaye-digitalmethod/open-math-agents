import Mathlib

/-!
# Hankel determinants of the ternary-tree numbers

Source: https://mathoverflow.net/questions/380253
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

With T_n = binom(3n, n) / (2n + 1) (the question's closed form for the sequence
T_0 = 1, T_{n+1} = sum_{i+j+k=n} T_i T_j T_k) and P_n = (T_{i+j}) for 0 <= i, j <= n-1,
the question states
  det(P_n) = prod_{k=0}^{n-1} (3k+1) (6k)! (2k)! / ((4k)! (4k+1)!).
We formalize this determinant formula only for the finite range 1 <= n <= 5. The
general formula and the question's combinatorial problem are not formalized.
-/

namespace OMA.S_mo_380253

/-- `T n = binom(3n, n) / (2n + 1)`, as a rational number. -/
def T (n : ℕ) : ℚ := (Nat.choose (3 * n) n : ℚ) / (2 * n + 1)

theorem main : ∀ n ∈ Finset.Icc (1 : ℕ) 5,
    (Matrix.of fun i j : Fin n => T (i.val + j.val)).det =
      ∏ k ∈ Finset.range n,
        ((3 * k + 1 : ℚ) * (Nat.factorial (6 * k)) * (Nat.factorial (2 * k)) /
          ((Nat.factorial (4 * k)) * (Nat.factorial (4 * k + 1)))) := by
  sorry

end OMA.S_mo_380253
