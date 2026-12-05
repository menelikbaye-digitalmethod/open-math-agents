import Mathlib

/-!
# The projected two-level Arnoldi matrix is upper Hessenberg

Mashetti Ravibabu, *Stability analysis of improved Two-level orthogonal Arnoldi procedure*,
Lemma 3 and equation (2.8).
https://arxiv.org/abs/1902.01766

The two blocks of the Arnoldi basis are factored through the same matrix with orthonormal
columns. The Arnoldi relation identifies the projected companion matrix with the leading
square block of the rectangular Hessenberg matrix.
-/

namespace OMA.S_arxiv_1902_01766

open Matrix

theorem main :
    ∀ (n k s : ℕ)
      (A B : Matrix (Fin n) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin s) ℂ)
      (U₁ U₂ : Matrix (Fin s) (Fin k) ℂ)
      (W : Matrix (Fin n ⊕ Fin n) (Fin (k + 1)) ℂ)
      (H : Matrix (Fin (k + 1)) (Fin k) ℂ)
      (hQ : Qᴴ * Q = 1) (hW : Wᴴ * W = 1)
      (hnest : fromRows (Q * U₁) (Q * U₂) = W.submatrix id Fin.castSucc)
      (hArnoldi : fromBlocks A B 1 0 * fromRows (Q * U₁) (Q * U₂) = W * H)
      (hH : ∀ i j, j.val + 1 < i.val → H i j = 0),
      ∀ i j : Fin k, j.val + 1 < i.val →
        (U₁ᴴ * Qᴴ * (A * (Q * U₁) + B * (Q * U₂)) + U₂ᴴ * U₁) i j = 0 := by
  sorry

end OMA.S_arxiv_1902_01766
