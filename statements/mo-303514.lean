import Mathlib

/-!
# Sun's curious identity (finite check)

The question recalls the identity (Z.-W. Sun, 2002)

  (x+m+1) sum_{i=0}^m (-1)^i C(x+y+i, m-i) C(y+2i, i) - sum_{i=0}^m C(x+i, m-i) (-4)^i
      = (x-m) C(x, m)

and asks for q-analogues (which is NOT formalized). This file formalizes only the identity itself
for natural numbers x, y <= 8 and m <= 8, evaluated in the integers.

Source: https://mathoverflow.net/questions/303514
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_303514

theorem main : ∀ x : ℕ, x ≤ 8 → ∀ y : ℕ, y ≤ 8 → ∀ m : ℕ, m ≤ 8 →
    ((x : ℤ) + m + 1) * ∑ i ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ i * ((x + y + i).choose (m - i) : ℤ) * ((y + 2 * i).choose i : ℤ)
      - ∑ i ∈ Finset.range (m + 1), ((x + i).choose (m - i) : ℤ) * (-4 : ℤ) ^ i
    = ((x : ℤ) - m) * (x.choose m : ℤ) := by sorry

end OMA.S_mo_303514
