import Mathlib

/-! Source: https://mathoverflow.net/questions/109175 -/

namespace OMA.S_mo_109175

open Matrix

/-- Indices of n successive blocks, with the foremost block on the left. -/
abbrev Blocks (d : ℕ) : ℕ → Type
  | 0 => Fin 0
  | n + 1 => Fin d ⊕ Blocks d n

instance (d : ℕ) : (n : ℕ) → Fintype (Blocks d n)
  | 0 => inferInstanceAs (Fintype (Fin 0))
  | n + 1 => letI := instFintypeBlocks d n
             inferInstanceAs (Fintype (Fin d ⊕ Blocks d n))

instance (d : ℕ) : (n : ℕ) → DecidableEq (Blocks d n)
  | 0 => inferInstanceAs (DecidableEq (Fin 0))
  | n + 1 => letI := instDecidableEqBlocks d n
             inferInstanceAs (DecidableEq (Fin d ⊕ Blocks d n))

abbrev Block (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def firstRow {d : ℕ} (B : Block d) : (n : ℕ) → Matrix (Fin d) (Blocks d n) ℝ
  | 0 => 0
  | _n + 1 => Matrix.fromCols B 0

def tridiag {d : ℕ} (A B : Block d) : (n : ℕ) → Block d → Matrix (Blocks d n) (Blocks d n) ℝ
  | 0, _ => 0
  | n + 1, D => fromBlocks D (firstRow B n) (firstRow B n)ᵀ (tridiag A B n A)

noncomputable def sweep {d : ℕ} (A B : Block d) : ℕ → Block d → ℝ
  | 0, _ => 1
  | n + 1, D => D.det * sweep A B n (A - Bᵀ * D⁻¹ * B)

/-- A block Schur sweep evaluates the characteristic polynomial of
the repeated block tridiagonal matrix away from finitely many shifts.
Its roots can therefore be obtained by polynomial interpolation.
The off-diagonal block need not be symmetric or invertible. -/
theorem main :
    ∀ (d n : ℕ) (A B : Block d),
      ∃ S : Finset ℝ, ∀ t ∉ S,
        (tridiag A B n A).charpoly.eval t =
          sweep (scalar (Fin d) t - A) (-B) n (scalar (Fin d) t - A) := by sorry

end OMA.S_mo_109175
