import OMAStatements.S_oeis_a335407

open OMA.S_oeis_a335407 Nat

-- An anti-run list has at most (length+1)/2 ones; the prime indices of 16! have 15 ones among 28 entries.
theorem c : ∀ l : List ℕ, IsAntiRun l → 2 * l.count 1 ≤ l.length + 1
  | [], _ | [_], _ => by simp [List.count_singleton] <;> split <;> omega
  | a :: b :: l, h => by
    have := c l fun i hi => by simpa using h (i+2) (by simp; omega)
    have : a ≠ b := h 0 (by simp)
    simp [List.count_cons]
    split_ifs <;> omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a335407.main) := fun h => by
  have t : ¬ 2 * (primeIndices (16)!).count 1 ≤ (primeIndices (16)!).length + 1 := by decide +kernel
  simpa using (h 16).1 (by simp [a]; exact fun l hp hc => t (hp.count_eq 1 ▸ hp.length_eq ▸ c l hc))
