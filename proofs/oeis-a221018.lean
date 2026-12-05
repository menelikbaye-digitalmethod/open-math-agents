import OMAStatements.S_oeis_a221018

namespace A221018

private theorem rank_dvd (b d k : ℕ) (hb : 0 < b) (hdb : d ∣ Nat.fib b)
    (small : ∀ g : Fin (b + 1), (g : ℕ) ∣ b → d ∣ Nat.fib g → (g : ℕ) = b)
    (h : d ∣ Nat.fib k) : b ∣ k := by
  have h₁ := Nat.gcd_dvd_left b k
  have h₂ : d ∣ Nat.fib (Nat.gcd b k) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hdb h
  have h₃ : Nat.gcd b k < b + 1 := Nat.lt_succ_of_le (Nat.gcd_le_left k hb)
  have e : Nat.gcd b k = b := small ⟨Nat.gcd b k, h₃⟩ h₁ h₂
  rw [← e]
  exact Nat.gcd_dvd_right b k

end A221018

theorem OMA.solution : type_of% @OMA.S_oeis_a221018.main := by
  rintro k ⟨hk, _, hplus, hminus⟩
  have even : 2 ∣ k := by
    by_contra h
    by_cases h₃ : 3 ∣ k
    · have hd : 4 ∣ Nat.fib k := by
        rcases (show 4 ∣ k + 1 ∨ 4 ∣ k - 1 by omega) with hd | hd
        · exact hd.trans hplus
        · exact hd.trans hminus
      have := A221018.rank_dvd 6 4 k (by decide) (by decide) (by decide) hd
      omega
    · have hd : 3 ∣ Nat.fib k := by
        rcases (show k % 3 = 1 ∨ k % 3 = 2 by omega) with hr | hr
        · exact dvd_trans ⟨k / 3, by omega⟩ hminus
        · exact dvd_trans ⟨k / 3 + 1, by omega⟩ hplus
      have := A221018.rank_dvd 4 3 k (by decide) (by decide) (by decide) hd
      omega
  by_contra h
  have hd : 5 ∣ Nat.fib k := by
    rcases (show k % 10 = 4 ∨ k % 10 = 6 by omega) with hr | hr
    · exact dvd_trans ⟨2 * (k / 10) + 1, by omega⟩ hplus
    · exact dvd_trans ⟨2 * (k / 10) + 1, by omega⟩ hminus
  obtain ⟨q, hq⟩ := A221018.rank_dvd 5 5 k (by decide) (by decide) (by decide) hd
  omega
