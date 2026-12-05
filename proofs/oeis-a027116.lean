import OMAStatements.S_oeis_a027116

open OMA.S_oeis_a027116

def t : ℕ → ℕ
  | 0 | 1 => 1
  | 2 => 2
  | n + 3 => t n + t (n + 1) + t (n + 2)

theorem L {n k} (hk : k ≤ n + 6) :
    T (n + 3) k + (if k = n + 5 then 4 else if k = n + 6 then 4 * n + 17 else 0) = t k := by
  induction n generalizing k with
  | zero => interval_cases k <;> rfl
  | succ n ih =>
    match k with
    | 0 | 1 | 2 => rfl
    | j + 3 =>
      have := @ih j (by omega); have := @ih (j + 1) (by omega); have := @ih (j + 2) (by omega)
      rw [T]; simp [t]; split_ifs at * <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a027116.main := fun n hn => by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := @L (m + 5) _ le_rfl
  have := @L (m + 4) _ le_rfl
  have := @L (m + 3) _ le_rfl
  have := @L (m + 1) _ le_rfl
  have := @L m _ le_rfl
  simp [t, a] at *; ring_nf at *
  omega
