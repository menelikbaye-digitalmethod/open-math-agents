import Mathlib

/-!
# How often can `(a₁x+1)(a₂x+1)(a₃x+1)` be a square?

Source: https://mathoverflow.net/questions/511399

Question (MathOverflow user duje, MathOverflow 511399, 2026; Problem 1.5 of the open problem list
https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf). Is there any triple `a₁, a₂, a₃` of distinct
positive integers such that `(a₁x+1)(a₂x+1)(a₃x+1)` is a perfect square for at least six positive
integers `x`?

Known: many triples with five such `x`, e.g. `(1, 55, 276)` with `x = 4, 8, 17, 89, 4870844`
(Petričević), and an infinite family with five (Sadowski, 2026). No triple with six is known.
The question is open (no answers). `main` states the property asked about, the existence of such
a triple, exactly as posed; a disproof is the answer no.

Conventions: the triple is `a : Fin 3 → ℕ`, injective (distinct) with positive values. A perfect
square is `IsSquare` in `ℕ`. At least six positive integers `x` is `6 ≤ encard` of the solution
set (`encard`, not `ncard`, so an infinite solution set also counts).
-/

namespace OMA.S_mo_511399

theorem main :
    ∃ a : Fin 3 → ℕ, Function.Injective a ∧ (∀ i, 0 < a i) ∧
      6 ≤ {x : ℕ | 0 < x ∧ IsSquare (∏ i, (a i * x + 1))}.encard := by
  sorry

end OMA.S_mo_511399
