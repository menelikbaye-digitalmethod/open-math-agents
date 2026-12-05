import Mathlib

/-!
# The degree-one trace case

For the degree-one extension in the question, the trace is the identity.
Hence, for every positive exponent k, the elements with both trace(x)=0 and
trace(xᵏ)=0 are exactly {0}. We state this for the prime field ℤ/pℤ.

Source: https://mathoverflow.net/questions/158836
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_158836

theorem main : ∀ p k : ℕ, p.Prime → 0 < k → ∀ x : ZMod p,
    (Algebra.trace (ZMod p) (ZMod p) x = 0 ∧
      Algebra.trace (ZMod p) (ZMod p) (x ^ k) = 0) ↔ x = 0 := by sorry

end OMA.S_mo_158836