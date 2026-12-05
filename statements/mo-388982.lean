import Mathlib

/-!
# A family of empty quadratic root sets

For the root sets Rₘ,ₘₒd in the question, if the modulus is divisible by 8
then every such root set is empty: no square modulo 8 differs from another
square by 2. Hence the displayed sum in the question vanishes for these
moduli.

Source: https://mathoverflow.net/questions/388982
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_388982

theorem main : ∀ M m x : ℕ, 8 ∣ M →
    x ^ 2 % M ≠ (m ^ 2 + 2) % M := by sorry

end OMA.S_mo_388982