import Mathlib

/-!
# Euler's theorem

The question asks whether convolution sums of divisor functions say anything about odd perfect numbers,
using Euler's theorem along the way. Formalized here: Euler's theorem: if `a` is coprime to `n` then
`a^φ(n) ≡ 1 (mod n)`.

Source: https://mathoverflow.net/questions/339176
-/

namespace OMA.S_mo_339176

theorem main : ∀ a n : ℕ, Nat.Coprime a n → a ^ Nat.totient n ≡ 1 [MOD n] := by
  sorry

end OMA.S_mo_339176
