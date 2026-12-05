import OMAStatements.S_oeis_a298211
open OMA.S_oeis_a298211
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a298211.main) := fun h => by
  have e := h 3 (by norm_num) 19 (by norm_num)
  have u := Nat.nth_count (p := fun p : ℕ => p.Prime ∧ ((p - 1) / 2).Prime) (n := 11) (by decide)
  have v := Nat.nth_count (p := fun p : ℕ => p.Prime ∧ (2 * p + 1).Prime) (n := 5) (by decide)
  rw [show Nat.count (fun p : ℕ => p.Prime ∧ ((p - 1) / 2).Prime) 11 = 2 by decide] at u
  rw [show Nat.count (fun p : ℕ => p.Prime ∧ (2 * p + 1).Prime) 5 = 2 by decide] at v
  rw [show safe 3 = 11 from u, show sophie 3 = 5 from v] at e
  have : a 209 = a 19 * 5 := e
  have : a 209 ≤ 5 := Nat.sInf_le ⟨by norm_num, by decide⟩
  have : 2 ≤ a 19 := le_csInf ⟨5, by norm_num, by decide⟩ fun i ⟨x, b⟩ => by
    by_contra! c
    interval_cases i
    revert b
    decide
  omega
