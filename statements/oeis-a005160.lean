import Mathlib

/-!
# OEIS A005160: Robbins' formula for quarter-turn symmetric alternating sign matrices

Source: https://oeis.org/A005160
`a(n)` is the number of alternating sign `n × n` matrices invariant under a quarter turn
(offset 1; terms 1, 0, 1, 2, 3, 0, 12, 40, 100, 0, 1225, 6860, 28812, 0, 1037232, 9779616).
The entry says "Robbins gives a simple (conjectured) formula" and links D. P. Robbins, Symmetry
classes of alternating sign matrices, arXiv:math/0008045. The formula is in the table of numerical
conjectures there (Section 4.2): with `A_n` the number of `n × n` alternating sign matrices and
`H_n` the number invariant under a half turn, `Q_{4n} = H_{2n} A_n^2`, `Q_{4n+1} = H_{2n+1} A_n^2`,
`Q_{4n-1} = H_{2n-1} A_n^2`.
(The `4n` case was later proved by Kuperberg and the odd cases by Razumov and Stroganov.)

Conventions. An alternating sign matrix has entries in `{-1, 0, 1}`, every row and column sums to
1, and every initial partial sum of a row or column is 0 or 1 (so the nonzero entries alternate in
sign, starting and ending with 1); this is the definition of `statements/oeis-a005158.lean`.
Robbins' symmetry conditions, with rows and columns indexed `0, ..., n-1`: half turn
`a_{ij} = a_{n-1-i, n-1-j}`, quarter turn `a_{ij} = a_{j, n-1-i}`; `Fin.rev i = n-1-i`. The counts
are `Set.ncard` of finite sets of integer matrices. The table gives no range; the identities are
stated for `n ≥ 1`, the range of Robbins' generating-function form of them (Conjecture 3.6).
`Q_{4n+2} = 0` is not part of the formula (Robbins proves it in the text).
Checks: by brute force for sizes up to 7 these definitions give `A` = 1, 2, 7, 42, 429, 7436,
218348, `H` = 1, 2, 3, 10, 25, 140, 588 and `Q` = 1, 0, 1, 2, 3, 0, 12 (the listed terms). With the
values of `A` (up to `A_4`) and `H` (up to `H_8`) in Robbins' numerical table, the three identities
reproduce every listed term of size `4n - 1`, `4n`, `4n + 1` (`n = 1, ..., 4`), including
`a(12) = 140 * 7^2 = 6860` (Robbins' numerical table misprints it as 6460).

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a005160

/-- `M` is an `n × n` alternating sign matrix. -/
def IsASM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧
  (∀ i, ∑ j : Fin n, M i j = 1) ∧
  (∀ j, ∑ i : Fin n, M i j = 1) ∧
  (∀ i k : Fin n,
    let s := ∑ j ∈ Finset.univ.filter (· ≤ k), M i j
    s = 0 ∨ s = 1) ∧
  (∀ j k : Fin n,
    let s := ∑ i ∈ Finset.univ.filter (· ≤ k), M i j
    s = 0 ∨ s = 1)

/-- `A_n`: the number of `n × n` alternating sign matrices (A005130). -/
noncomputable def asmCount (n : ℕ) : ℕ :=
  Set.ncard {M : Matrix (Fin n) (Fin n) ℤ | IsASM M}

/-- `H_n`: the number of half-turn symmetric `n × n` alternating sign matrices (A005158). -/
noncomputable def htCount (n : ℕ) : ℕ :=
  Set.ncard {M : Matrix (Fin n) (Fin n) ℤ | IsASM M ∧ ∀ i j, M i j = M i.rev j.rev}

/-- `Q_n = A005160(n)`: the number of quarter-turn symmetric `n × n` alternating sign matrices. -/
noncomputable def qtCount (n : ℕ) : ℕ :=
  Set.ncard {M : Matrix (Fin n) (Fin n) ℤ | IsASM M ∧ ∀ i j, M i j = M j i.rev}

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      qtCount (4 * n) = htCount (2 * n) * asmCount n ^ 2 ∧
      qtCount (4 * n + 1) = htCount (2 * n + 1) * asmCount n ^ 2 ∧
      qtCount (4 * n - 1) = htCount (2 * n - 1) * asmCount n ^ 2 := by
  sorry

end OMA.S_oeis_a005160
