import Mathlib

/-!
# Fermat's two squares theorem

The question asks whether Zagier's one-sentence proof that a prime `p ≡ 1 (mod 4)` is a sum of two
squares can be adapted to cases of Jacobi's four-square theorem. Formalized here: the theorem that
proof establishes: every prime `p` with `p % 4 = 1` is `a² + b²` for some naturals `a`, `b`.

Source: https://mathoverflow.net/questions/469474
-/

namespace OMA.S_mo_469474

theorem main : ∀ p : ℕ, p.Prime → p % 4 = 1 → ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  sorry

end OMA.S_mo_469474
