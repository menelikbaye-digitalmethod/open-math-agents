import Mathlib

/-!
# Reciprocity theorem for 2 with n = 3, 4

Question: for p = 1 (mod n), when is 2^((p-1)/n) = 1 (mod p)? The question recalls that for n = 3
(cubic reciprocity) the condition is p = x^2 + 27 y^2, and for n = 4 (biquadratic reciprocity) it is
p = x^2 + 64 y^2.

Source: https://mathoverflow.net/questions/362193
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes: this formalizes only a finite check of the two recalled criteria (not the case
n = 5, and not the general theorem): for every prime p < 500, if p = 1 (mod 3) then
2^((p-1)/3) = 1 (mod p) iff p = x^2 + 27 y^2 for natural numbers x, y; and if p = 1 (mod 4) then
2^((p-1)/4) = 1 (mod p) iff p = x^2 + 64 y^2 for natural numbers x, y. The existential statements
are over all natural numbers (unbounded).
-/

namespace OMA.S_mo_362193

theorem main :
    (∀ p : ℕ, p < 500 → p.Prime → p % 3 = 1 →
      (2 ^ ((p - 1) / 3) % p = 1 ↔ ∃ x y : ℕ, p = x ^ 2 + 27 * y ^ 2)) ∧
    (∀ p : ℕ, p < 500 → p.Prime → p % 4 = 1 →
      (2 ^ ((p - 1) / 4) % p = 1 ↔ ∃ x y : ℕ, p = x ^ 2 + 64 * y ^ 2)) := by sorry

end OMA.S_mo_362193
