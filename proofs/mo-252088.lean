import OMAStatements.S_mo_252088
import Mathlib

open OMA.S_mo_252088 in
theorem OMA.solution : type_of% @OMA.S_mo_252088.main := by
  have h : ∀ n, 1 ≤ n → n ≤ 8 →
      OMA.S_mo_252088.a 2 n = (if n = 1 then 2 else 2 * OMA.S_mo_252088.a 2 (n - 1) -
        (if n % 2 = 0 then OMA.S_mo_252088.a 2 (n / 2) else 0)) := by
    intro n h1 h2
    interval_cases n
    all_goals decide +kernel
  have h3 : ∀ n, 1 ≤ n → n ≤ 5 →
      OMA.S_mo_252088.a 3 n = (if n = 1 then 3 else 3 * OMA.S_mo_252088.a 3 (n - 1) -
        (if n % 2 = 0 then OMA.S_mo_252088.a 3 (n / 2) else 0)) := by
    intro n h1 h2
    interval_cases n
    all_goals decide +kernel
  exact ⟨h, h3⟩
