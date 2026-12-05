import Mathlib

/-!
# The factor 2 in n²+1

For odd n, n²+1 is congruent to 2 modulo 4; for even n, it is congruent
to 1 modulo 4. Thus the prime 2 occurs exactly once in the odd case and not
at all in the even case. This local observation does not prove an asymptotic
for the almost-prime counting function.

Source: https://mathoverflow.net/questions/180963
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_180963

theorem main : ∀ n : ℕ,
  (n % 2 = 0 → (n^2+1)%4 = 1) ∧ (n % 2 = 1 → (n^2+1)%4 = 2) := by sorry

end OMA.S_mo_180963