import Mathlib

/-!
# When are two matrices of SL(2, ℤ) lens-inseparable

Source: https://arxiv.org/abs/2505.21373, the Lemma labelled `lem:insep-cond` (Dušan Đorđević,
Danica Kosanović, Jovana Nikolić and Zoran Petrić, "Restricted (2+1)-TQFTs supported by
thickened and solid tori").

The paper's notation: `D_a = [[1, 1], [0, 1]]`, `D_b = [[1, 0], [-1, 1]]`, `J = [[0, 1], [1, 0]]`.
For `A, A' ∈ SL(2, ℤ)`, `A` and `A'` are 1-step lens-inseparable when `A' = D_b^{-n} A D_a^k`
for some `n, k ∈ ℤ` or `A' = J A⁻¹ J`; they are lens-inseparable when a finite sequence of
matrices connects them with consecutive pairs 1-step lens-inseparable. The lemma: writing
`A = [[p, r], [q, s]]` and `A' = [[p', r'], [q', s']]` with `p, p' ≥ 0` (the section's standing
assumption), `A` and `A'` are lens-inseparable iff `p = p'` and either `q ≡ q' (mod p)` or
`q q' ≡ 1 (mod p)`.

Conventions: matrices are `Matrix (Fin 2) (Fin 2) ℤ` with determinant `1`; `D_b^{-n}` and
`D_a^k` are written out as `[[1, 0], [n, 1]]` and `[[1, k], [0, 1]]`; `A⁻¹` is Mathlib's
matrix inverse (the inverse in `SL(2, ℤ)` for determinant `1`); "a finite sequence" is the
reflexive-transitive closure `Relation.ReflTransGen` (the 1-step relation is symmetric);
`p = A 0 0`, `q = A 1 0`, and congruences are `Int.ModEq` (modulo `0` this is equality).

Credit: @yhay81

Not stated: the paper's results on lens spaces and on the TQFTs (its Theorem on when the
cobordisms built from `A` and `A'` are equivalent).
-/

namespace OMA.S_arxiv_2505_21373

/-- `D_b^{-n}`. -/
def DbNeg (n : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; n, 1]

/-- `D_a^k`. -/
def DaPow (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, k; 0, 1]

/-- The orientation-reversing matrix `J`. -/
def J : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- One-step lens-inseparability. -/
def OneStep (A A' : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  (∃ n k : ℤ, A' = DbNeg n * A * DaPow k) ∨ A' = J * A⁻¹ * J

theorem main : ∀ A A' : Matrix (Fin 2) (Fin 2) ℤ, A.det = 1 → A'.det = 1 →
    0 ≤ A 0 0 → 0 ≤ A' 0 0 →
    (Relation.ReflTransGen OneStep A A' ↔
      A 0 0 = A' 0 0 ∧
        (Int.ModEq (A 0 0) (A 1 0) (A' 1 0) ∨ Int.ModEq (A 0 0) (A 1 0 * A' 1 0) 1)) := by
  sorry

end OMA.S_arxiv_2505_21373
