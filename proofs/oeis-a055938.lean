import OMAStatements.S_oeis_a055938

namespace OMA.S_oeis_a055938

private theorem c_eq (n : ℕ) : c n = c (n / 2) + n := by
  cases n with
  | zero => rfl
  | succ n => rw [c.eq_2]

private theorem c_even (k : ℕ) : c (2 * k) = c k + 2 * k := by
  rw [c_eq (2 * k), show 2 * k / 2 = k by omega]

private theorem c_odd (k : ℕ) : c (2 * k + 1) = c k + 2 * k + 1 := by
  rw [c_eq (2 * k + 1), show (2 * k + 1) / 2 = k by omega]
  omega

private theorem c_strictMono : StrictMono c := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [c_eq n, c_eq (n + 1)]
    by_cases same : n / 2 = (n + 1) / 2
    · rw [same]
      omega
    · rw [show (n + 1) / 2 = n / 2 + 1 by omega]
      have := ih (n / 2) (by omega)
      omega

private theorem index_le_c (k : ℕ) : k ≤ c k := by
  rw [c_eq k]
  omega

private theorem gap_outside_range {k r : ℕ} (hlo : c k < r) (hhi : r < c (k + 1)) :
    r ∉ Set.range c := by
  rintro ⟨j, rfl⟩
  exact (c_strictMono.lt_iff_lt.mp hlo).not_ge
    (Nat.lt_succ_iff.mp (c_strictMono.lt_iff_lt.mp hhi))

private theorem b_gap (n : ℕ) :
    ∃ k : ℕ, c k < n + 1 ∧ n + 1 ≤ c (k + 1) ∧ b (n + 1) = (n + 1) + 2 * k + 1 := by
  classical
  induction n with
  | zero => exact ⟨0, by simp [c.eq_1], index_le_c 1, by simp [b]⟩
  | succ n ih =>
    obtain ⟨k, hlo, hhi, hb⟩ := ih
    by_cases he : n + 1 = c (k + 1)
    · have hn : n + 1 ∉ S := fun h => h.2 ⟨k + 1, he.symm⟩
      have hnext : c (k + 1) < c (k + 1 + 1) := c_strictMono (by omega)
      refine ⟨k + 1, by omega, by omega, ?_⟩
      rw [b.eq_3, if_neg hn, hb]
      omega
    · have hn : n + 1 ∈ S := ⟨by omega, gap_outside_range hlo (by omega)⟩
      refine ⟨k, by omega, by omega, ?_⟩
      rw [b.eq_3, if_pos hn, hb]
      omega

private theorem b_mem (n : ℕ) : b (n + 1) ∈ S := by
  obtain ⟨k, hlo, hhi, hb⟩ := b_gap n
  refine ⟨by omega, gap_outside_range (k := 2 * k + 1) ?_ ?_⟩
  · rw [c_odd]; omega
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, c_even]; omega

-- A jump by three skips two consecutive values of c. A jump by one
-- leaves no integer between its endpoints.
private theorem skips_only_c (n r : ℕ) (lo : b (n + 1) < r) (hi : r < b (n + 1 + 1)) :
    r ∉ S := by
  classical
  rw [b.eq_3] at hi
  split at hi
  · omega
  · rename_i notIn
    obtain ⟨k, hlo, hhi, hb⟩ := b_gap n
    have boundary : n + 1 = c (k + 1) := by
      by_contra hne
      exact notIn ⟨by omega, gap_outside_range hlo (by omega)⟩
    intro hr
    rcases (show r = b (n + 1) + 1 ∨ r = b (n + 1) + 2 by omega) with rfl | rfl
    · exact hr.2 ⟨2 * (k + 1), by rw [c_even]; omega⟩
    · exact hr.2 ⟨2 * (k + 1) + 1, by rw [c_odd]; omega⟩

private theorem b_range : Set.range (fun n : ℕ => b (n + 1)) = S := by
  apply Set.Subset.antisymm
  · rintro r ⟨n, rfl⟩
    exact b_mem n
  · intro r hr
    have covered (n : ℕ) (bound : r ≤ b (n + 1)) :
        r ∈ Set.range (fun j : ℕ => b (j + 1)) := by
      induction n with
      | zero =>
        have pos := hr.1
        have notOne : r ≠ 1 := fun h => hr.2 ⟨1, by rw [h]; simp [c.eq_2, c.eq_1]⟩
        rw [b.eq_2] at bound
        exact ⟨0, by simp [b]; omega⟩
      | succ n ih =>
        by_cases small : r ≤ b (n + 1)
        · exact ih small
        · rcases bound.eq_or_lt with eq | lt
          · exact ⟨n + 1, eq.symm⟩
          · exact (skips_only_c n r (by omega) lt hr).elim
    obtain ⟨k, _, _, hb⟩ := b_gap r
    exact covered r (by omega)

end OMA.S_oeis_a055938

open OMA.S_oeis_a055938 in
theorem OMA.solution : type_of% @OMA.S_oeis_a055938.main := by
  classical
  let f : ℕ → ℕ := fun n => b (n + 1)
  have mono : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro n
    change b (n + 1) < b (n + 1 + 1)
    rw [b.eq_3]
    split <;> omega
  have rangeEq : Set.range f = S := b_range
  have infinite : S.Infinite := rangeEq ▸ Set.infinite_range_of_injective mono.injective
  have eq : f = Nat.nth (· ∈ S) := (mono.range_inj (Nat.nth_strictMono infinite)).mp
    (rangeEq.trans (Nat.range_nth_of_infinite infinite).symm)
  intro n hn
  simpa [f, Nat.sub_add_cancel hn] using congrFun eq (n - 1)
