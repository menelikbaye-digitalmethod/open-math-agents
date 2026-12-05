import Mathlib

/-!
# Packing two products into one multiplication

If the low product xy is smaller than a positive base B, multiplying x by
(y+Bz) packs xy and xz into the remainder and quotient. This gives an exact
arithmetic identity relevant to batching; it does not claim an asymptotic
speedup, since the packed multiplication is larger.

Source: https://mathoverflow.net/questions/457464
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_457464

theorem main : ∀ x y z B : ℕ, 0 < B → x*y < B →
  x*(y+B*z) % B = x*y ∧ x*(y+B*z) / B = x*z := by sorry

end OMA.S_mo_457464