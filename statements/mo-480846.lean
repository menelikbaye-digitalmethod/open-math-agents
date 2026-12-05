import Mathlib

/-!
# Preserving invertibility when adding a row

Source: https://mathoverflow.net/questions/480846
Credit: @marcusbuffett

The row is placed first, which changes a maximal minor only by a fixed sign
compared with placing it last. Repeated columns give zero on both sides,
so all column selections can be used in the comparison.
-/

namespace OMA.S_mo_480846

def SameMinors {K : Type*} [Field K] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) K) : Prop :=
  ∀ e : Fin m → Fin n,
    (A.submatrix id e).det = 0 ↔ (B.submatrix id e).det = 0

def addRow {K : Type*} {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (v : Fin n → K) : Matrix (Fin (m + 1)) (Fin n) K :=
  Matrix.of (Fin.cons v A)

theorem main : ∀ (K : Type) [Field K] (m n : ℕ)
    (A B : Matrix (Fin m) (Fin n) K), SameMinors A B →
    ∀ v : Fin n → K, ∃ w : Fin n → K, SameMinors (addRow A v) (addRow B w) := by sorry

end OMA.S_mo_480846
