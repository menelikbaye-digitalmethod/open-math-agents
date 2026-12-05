import OMAReductions.R_oeis_a373443_R1

open OMA.S_oeis_a373443 Finset

theorem OMA.solution : OMA.R_oeis_a373443_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨p, k, ⟨-, hp⟩, hn⟩
  have hk : k < 817 := by
    by_contra h
    have := Nat.mul_le_mul (not_lt.1 h) (by omega : 1633 ≤ 2 * k - 1)
    omega
  have c : ∀ k < 817, let x := 1332329 - k * (2 * k - 1); let m := (x ^^^ (x - 1)) + 1
      m < x ∧ ∑ d ∈ (range (m + 1)).filter (· ∣ x), d < m := by decide +kernel
  obtain ⟨hm, hs⟩ := c k hk
  rw [show 1332329 - k * (2 * k - 1) = p by omega] at hm hs
  generalize (p ^^^ (p - 1)) + 1 = m at hm hs
  obtain ⟨s, hsub, rfl⟩ := hp _ hm
  have h : s ⊆ (range (∑ d ∈ s, d + 1)).filter (· ∣ p) := fun d hd => by
    have := single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hd
    simp only [mem_filter, mem_range]
    exact ⟨by omega, Nat.dvd_of_mem_divisors (hsub hd)⟩
  have := sum_le_sum_of_subset (f := fun d => d) h
  omega
