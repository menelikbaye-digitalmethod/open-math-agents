import OMAStatements.S_mo_71491
import Mathlib

-- Problem: Another Question About Powers mod p (MathOverflow 71491)
-- Disproof: n = 3, p = 23. The only splittings are 1 + 2 and 2 + 1, and
-- 1 ^ 1 * 2 ^ 2 = 4 ≡ 27 = 3 ^ 3 (mod 23) (G. Paseman's comment: p = 23 is a counterexample).

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71491.main) := by
  intro h
  obtain ⟨a, b, ha, hb, hab, hne⟩ := h 3 (by norm_num) 23 (by norm_num)
  have ha3 : a ≤ 3 := by omega
  interval_cases a
  · obtain rfl : b = 2 := by omega
    exact hne (by decide)
  · obtain rfl : b = 1 := by omega
    exact hne (by decide)
  · omega
