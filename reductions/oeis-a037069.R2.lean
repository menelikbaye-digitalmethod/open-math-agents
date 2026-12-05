import OMAStatements.S_oeis_a037069

-- Reduction oeis-a037069.R2 of A037069: Smallest prime containing exactly n 8's.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a037069_R2

open OMA.S_oeis_a037069 (countDigit)

private lemma two_count : countDigit 8 2 = 0 := by
  rw [countDigit, Nat.digits_of_lt 10 2 (by norm_num) (by norm_num)]
  simp

/-- If some prime has the required count, one lies below the all-eights cutoff. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (∃ p : ℕ, Nat.Prime p ∧ countDigit 8 p = n) →
    ∃ q : ℕ, Nat.Prime q ∧ countDigit 8 q = n ∧ q ≤ (10 ^ (n + 1) / 9) * 80 + 9

/-- Exactly one digit in the bounded prefix is smaller than eight, allowing a leading zero. -/
def H2 : Prop :=
  ∀ n r : ℕ, countDigit 8 r = n → r ≤ 8 * (10 ^ (n + 1) / 9) →
    ∃ i c : ℕ, i ≤ n ∧ c < 8 ∧
      r + (8 - c) * 10 ^ i = 8 * (10 ^ (n + 1) / 9)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037069.main := by
  intro hbound hdigits n p hp
  by_cases hn : n = 0
  · subst n
    have htwo : p = 2 := by
      have hle := hp.1.two_le
      by_contra hne
      exact hp.2.2 2 (by omega) Nat.prime_two two_count
    subst p
    exact ⟨2, 1, 0, by norm_num⟩
  · obtain ⟨q, hq, hqn, hqbound⟩ := hbound n (by omega) ⟨p, hp.1, hp.2.1⟩
    have hpq : p ≤ q := le_of_not_gt (fun hqp => hp.2.2 q hqp hq hqn)
    have hne : p ≠ 2 := by
      rintro rfl
      exact hn (hp.2.1.symm.trans two_count)
    have hodd := hp.1.eq_two_or_odd.resolve_left hne
    have hlast : p % 10 ≠ 8 := by omega
    have hp0 : p ≠ 0 := hp.1.ne_zero
    have hcount : countDigit 8 (p / 10) = n := by
      simpa [countDigit, Nat.digits_eq_cons_digits_div (by norm_num : 1 < (10 : ℕ)) hp0,
        List.count_cons, hlast] using hp.2.1
    have hcutoff := hpq.trans hqbound
    obtain ⟨i, c, hi, hc, heq⟩ := hdigits n (p / 10) hcount (by omega)
    refine ⟨p % 10, i + 1, c, by omega, by omega, by omega, by omega, hc, ?_⟩
    calc
      _ = p % 10 + 10 * (p / 10 + (8 - c) * 10 ^ i) := by
        nth_rw 1 [← Nat.mod_add_div p 10]
        rw [pow_succ]
        ring
      _ = _ := by rw [heq]; ring

end OMA.R_oeis_a037069_R2
