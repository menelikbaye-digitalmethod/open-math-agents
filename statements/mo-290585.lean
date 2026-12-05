import Mathlib

/-!
MathOverflow 290585, Robert. https://mathoverflow.net/questions/290585
Credit: @marcusbuffett

Characterize the admissible closing matrices C for every positive diagonal
scaling. U is the first fixed factor. Taking U to be the identity gives
the chain starting with a diagonal. With one diagonal the product is U D C.
The sum on the left expands the quadratic form by its intermediate indices.
-/

namespace OMA.S_mo_290585

open Matrix

abbrev Path {k : ℕ} (d : Fin (k+1) → ℕ) := (j : Fin (k+1)) → Fin (d j)

noncomputable def pathMatrix {n k : ℕ} {d : Fin (k+1) → ℕ}
    (U : Matrix (Fin n) (Fin (d 0)) ℝ)
    (W : (j : Fin k) → Matrix (Fin (d j.castSucc)) (Fin (d j.succ)) ℝ)
    (C : Matrix (Fin (d (Fin.last k))) (Fin n) ℝ) (p : Path d) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ U a (p 0) * (∏ j, W j (p j.castSucc) (p j.succ)) * C (p (Fin.last k)) b

theorem main : ∀ (n k : ℕ) (d : Fin (k+1) → ℕ)
    (U : Matrix (Fin n) (Fin (d 0)) ℝ)
    (W : (j : Fin k) → Matrix (Fin (d j.castSucc)) (Fin (d j.succ)) ℝ)
    (C : Matrix (Fin (d (Fin.last k))) (Fin n) ℝ),
    (∀ (D : (j : Fin (k+1)) → Fin (d j) → ℝ), (∀ j i, 0 < D j i) →
      ∀ x : Fin n → ℝ, 0 ≤ ∑ p : Path d,
        (∏ j, D j (p j)) * (x ⬝ᵥ ((pathMatrix U W C p) *ᵥ x))) ↔
    ∀ p : Path d, (pathMatrix U W C p + (pathMatrix U W C p)ᴴ).PosSemidef := by sorry

end OMA.S_mo_290585
