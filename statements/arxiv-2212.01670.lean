import Mathlib

/-!
# The Diophantine equation 2^x - (2^k·5)^y = z^2

Source: https://arxiv.org/abs/2212.01670, Theorem 3.4 (Yuan Li, Jing Zhang and Baoxing Liu,
"On equations $(-1)^{\alpha}p^x+(-1)^{\beta}(2^k(2p+1))^y=z^2$ with Sophie Germain prime $p$").

For every integer k ≥ 0, the only non-negative integer solutions (x, y, z) of
2^x - (2^k · 5)^y = z^2 are (x, y, z) = (0, 0, 0) and (1, 0, 1).
-/

namespace OMA.S_arxiv_2212_01670

theorem main : ∀ k x y z : ℕ, ((2 : ℤ) ^ x - ((2 : ℤ) ^ k * 5) ^ y = (z : ℤ) ^ 2) ↔
    ((x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 1 ∧ y = 0 ∧ z = 1)) := by
  sorry

end OMA.S_arxiv_2212_01670
