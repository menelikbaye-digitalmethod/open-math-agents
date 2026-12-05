import OMAReductions.R_oeis_a065515_R1

-- Reduction oeis-a065515.R1.H2.R1 of step oeis-a065515.R1.H2
-- Credit: @ACabrejas

/-! We discharge `1 ≤ n ≤ 31` directly by classifying all perfect powers `≤ 31` into
`{1, 4, 8, 9, 16, 25, 27}` and checking `Nat.primeCounting` on each interval.
For `n ≥ 32`, we split the bound into two independent subproblems:
- `H1`: an elementary counting bound `A069623 n ≤ ⌊√n⌋ + ⌊∛n⌋ + ⌊∛n⌋ / 4`,
- `H2`: a short-interval prime-counting inequality `π(s + c + c / 4) ≤ π(s) + π(c)`
  for `c ≥ 3` with `c ^ 3 < (s + 1) ^ 2` and `s ^ 2 < (c + 1) ^ 3`. -/

namespace OMA.R_oeis_a065515_R1_H2_R1

private lemma exists_cbrt (n : ℕ) : ∃ c : ℕ, c ^ 3 ≤ n ∧ n < (c + 1) ^ 3 := by
  induction n with
  | zero => exact ⟨0, by decide⟩
  | succ n ih =>
    obtain ⟨c, hc1, hc2⟩ := ih
    by_cases h : (c + 1) ^ 3 ≤ n + 1
    · refine ⟨c + 1, h, ?_⟩
      have hlt : (c + 1) ^ 3 < ((c + 1) + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      omega
    · exact ⟨c, by omega, by omega⟩

private lemma A069623_le_card_filter (n : ℕ) (S : Finset ℕ)
    (hS : ∀ m, 1 ≤ m → m ≤ n → OMA.S_oeis_a065515.IsPerfectPower m → m ∈ S) :
    OMA.S_oeis_a065515.A069623 n ≤ S.card := by
  rw [OMA.S_oeis_a065515.A069623, ← Set.ncard_coe_finset S]
  apply Set.ncard_le_ncard
  · intro m ⟨hm1, hmn, hmp⟩
    exact hS m hm1 hmn hmp
  · exact S.finite_toSet

private lemma perfectPower_le_31 {m : ℕ} (hm31 : m ≤ 31)
    (hp : OMA.S_oeis_a065515.IsPerfectPower m) :
    m ∈ ({1, 4, 8, 9, 16, 25, 27} : Finset ℕ) := by
  rcases hp with rfl | ⟨b, k, hb, hk, rfl⟩
  · decide
  · have hk4 : k ≤ 4 := by
      by_contra hk5
      have hk_ge : 5 ≤ k := by omega
      have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_ge
      have h2 : 2 ^ k ≤ b ^ k := Nat.pow_le_pow_left hb k
      omega
    interval_cases k
    · have hb5 : b ≤ 5 := by
        by_contra hb6
        have h1 : 6 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      interval_cases b <;> decide
    · have hb3 : b ≤ 3 := by
        by_contra hb4
        have h1 : 4 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
      interval_cases b <;> decide
    · have hb2 : b ≤ 2 := by
        by_contra hb3
        have h1 : 3 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left (by omega) 4
        omega
      interval_cases b; decide

private lemma small_n_case (n : ℕ) (hn1 : 1 ≤ n) (hn31 : n ≤ 31) :
    ∃ s c : ℕ, s ^ 2 ≤ n ∧ c ^ 3 ≤ n ∧
      Nat.primeCounting (OMA.S_oeis_a065515.A069623 n) ≤
        Nat.primeCounting s + Nat.primeCounting c := by
  have hsub : ∀ S : Finset ℕ,
      (∀ m ∈ ({1, 4, 8, 9, 16, 25, 27} : Finset ℕ), m ≤ n → m ∈ S) →
      OMA.S_oeis_a065515.A069623 n ≤ S.card := by
    intro S hS
    exact A069623_le_card_filter n S (fun m _ hmn hmp => hS m (perfectPower_le_31 (by omega) hmp) hmn)
  by_cases h3 : n ≤ 3
  · refine ⟨1, 1, by omega, by omega, ?_⟩
    have hA : OMA.S_oeis_a065515.A069623 n ≤ ({1} : Finset ℕ).card := by
      apply hsub
      intro m hm hmn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    exact le_trans (Nat.monotone_primeCounting hA) (by decide)
  · by_cases h7 : n ≤ 7
    · refine ⟨2, 1, by omega, by omega, ?_⟩
      have hA : OMA.S_oeis_a065515.A069623 n ≤ ({1, 4} : Finset ℕ).card := by
        apply hsub
        intro m hm hmn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
      exact le_trans (Nat.monotone_primeCounting hA) (by decide)
    · by_cases h15 : n ≤ 15
      · refine ⟨2, 2, by omega, by omega, ?_⟩
        have hA : OMA.S_oeis_a065515.A069623 n ≤ ({1, 4, 8, 9} : Finset ℕ).card := by
          apply hsub
          intro m hm hmn
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
        exact le_trans (Nat.monotone_primeCounting hA) (by decide)
      · by_cases h24 : n ≤ 24
        · refine ⟨4, 2, by omega, by omega, ?_⟩
          have hA : OMA.S_oeis_a065515.A069623 n ≤ ({1, 4, 8, 9, 16} : Finset ℕ).card := by
            apply hsub
            intro m hm hmn
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
          exact le_trans (Nat.monotone_primeCounting hA) (by decide)
        · by_cases h26 : n ≤ 26
          · refine ⟨5, 2, by omega, by omega, ?_⟩
            have hA : OMA.S_oeis_a065515.A069623 n ≤ ({1, 4, 8, 9, 16, 25} : Finset ℕ).card := by
              apply hsub
              intro m hm hmn
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
            exact le_trans (Nat.monotone_primeCounting hA) (by decide)
          · refine ⟨5, 3, by omega, by omega, ?_⟩
            have hA : OMA.S_oeis_a065515.A069623 n ≤ ({1, 4, 8, 9, 16, 25, 27} : Finset ℕ).card := by
              apply hsub
              intro m hm _
              exact hm
            exact le_trans (Nat.monotone_primeCounting hA) (by decide)

def H1 : Prop := ∀ n c : ℕ, 32 ≤ n → c ^ 3 ≤ n → n < (c + 1) ^ 3 →
  OMA.S_oeis_a065515.A069623 n ≤ Nat.sqrt n + c + c / 4

def H2 : Prop := ∀ s c : ℕ, 3 ≤ c → c ^ 3 < (s + 1) ^ 2 → s ^ 2 < (c + 1) ^ 3 →
  Nat.primeCounting (s + c + c / 4) ≤ Nat.primeCounting s + Nat.primeCounting c

theorem main : H1 → H2 → OMA.R_oeis_a065515_R1.H2 := by
  intro h1 h2 n hn1
  by_cases hn31 : n ≤ 31
  · exact small_n_case n hn1 hn31
  · have hn32 : 32 ≤ n := by omega
    obtain ⟨c, hc1, hc2⟩ := exists_cbrt n
    have hs1 : (Nat.sqrt n) ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
    have hs2 : n < (Nat.sqrt n + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt n
    refine ⟨Nat.sqrt n, c, hs1, hc1, ?_⟩
    have hc3 : 3 ≤ c := by
      by_contra hc_lt
      have hle : c + 1 ≤ 3 := by omega
      have hpow : (c + 1) ^ 3 ≤ 3 ^ 3 := Nat.pow_le_pow_left hle 3
      omega
    have hcs : c ^ 3 < (Nat.sqrt n + 1) ^ 2 := lt_of_le_of_lt hc1 hs2
    have hsc : (Nat.sqrt n) ^ 2 < (c + 1) ^ 3 := lt_of_le_of_lt hs1 hc2
    have hA : OMA.S_oeis_a065515.A069623 n ≤ Nat.sqrt n + c + c / 4 := h1 n c hn32 hc1 hc2
    exact le_trans (Nat.monotone_primeCounting hA) (h2 (Nat.sqrt n) c hc3 hcs hsc)

end OMA.R_oeis_a065515_R1_H2_R1
