import Mathlib

/-!
# On a Type of Permutation Rational Functions over Finite Fields

Source: https://arxiv.org/abs/1910.11989 (Xiang-dong Hou, Christopher Sze, 2019).
Credit: @marcusbuffett

Let `p` be a prime and `f_b(X) = X + (X^p - X + b)^(-1)`, where `b` lies in `𝔽_(p^n)` and
`Tr_(p^n/p)(b) ≠ 0`. The abstract states: for `p > 3` and `n = 2`, `f_b` permutes `𝔽_(p^2)` if and
only if `Tr_(p^2/p)(b) = ±1`. `main` states this theorem of the paper.

The open sentence of the abstract (the authors conjecture that `f_b` does not permute `𝔽_(p^n)` for
`p > 3` and `n = 3, 4`) is not stated here.

Conventions.
* `𝔽_(p^2)` is `GaloisField p 2` and `Tr_(p^2/p)` is `Algebra.trace (ZMod p) (GaloisField p 2)`.
* The hypothesis `Tr(b) ≠ 0` makes `x^p - x + b` nonzero for every `x` (its trace is `Tr(b)`), so
  `f_b` is an honest map of `𝔽_(p^2)`; Lean's `⁻¹` is the field inverse.
* Permutes is `Function.Bijective`.
-/

namespace OMA.S_arxiv_1910_11989

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], 3 < p →
      ∀ b : GaloisField p 2, Algebra.trace (ZMod p) (GaloisField p 2) b ≠ 0 →
        (Function.Bijective (fun x : GaloisField p 2 => x + (x ^ p - x + b)⁻¹) ↔
          (Algebra.trace (ZMod p) (GaloisField p 2) b = 1 ∨
            Algebra.trace (ZMod p) (GaloisField p 2) b = -1)) := by
  sorry

end OMA.S_arxiv_1910_11989
