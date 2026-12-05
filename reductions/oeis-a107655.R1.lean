import OMAStatements.S_oeis_a107655

/-!
A witness smaller than 14^n bounds the divisor count of the least
solution by 13. Equality with 13 contradicts parity of the totient. For n ≥ 17,
any witness with at most 12 divisors is already small enough, by summing φ over
its divisors. This removes minimization from the infinite search.
-/
namespace OMA.R_oeis_a107655_R1

open OMA.S_oeis_a107655

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n < 17 →
  ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n ∧ m < 14 ^ n

def H2 : Prop := ∀ n : ℕ, 17 ≤ n →
  (∃ t : ℕ, 1 < t ∧ t.totient = t.divisors.card ^ n) →
  ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n ∧ m.divisors.card ≤ 12

theorem size_bound {m : ℕ} (hm : 0 < m) :
    m ≤ m.divisors.card * m.totient := calc
  m = ∑ d ∈ m.divisors, d.totient := (Nat.sum_totient m).symm
  _ ≤ ∑ _d ∈ m.divisors, m.totient := Finset.sum_le_sum fun d hd =>
    Nat.le_of_dvd (Nat.totient_pos.mpr hm)
      (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
  _ = _ := by simp

theorem power_bound (n : ℕ) (hn : 17 ≤ n) : 12 * 12 ^ n < 14 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ, pow_succ, ← Nat.mul_assoc]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 12))
      (Nat.mul_le_mul_left _ (by decide : 12 ≤ 14))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a107655.main := by
  classical
  intro hf hi n hn
  by_cases hex : ∃ t : ℕ, 1 < t ∧ t.totient = t.divisors.card ^ n
  · have hw : ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n ∧ m < 14 ^ n := by
      by_cases hs : n < 17
      · exact hf n hn hs
      · obtain ⟨m, hm, he, hd⟩ := hi n (by omega) hex
        refine ⟨m, hm, he, lt_of_le_of_lt (size_bound (by omega)) ?_⟩
        rw [he]
        exact lt_of_le_of_lt (Nat.mul_le_mul hd (Nat.pow_le_pow_left hd n))
          (power_bound n (by omega))
    obtain ⟨m, hm, he, hsmall⟩ := hw
    let x := Nat.find hex
    have hx : 1 < x ∧ x.totient = x.divisors.card ^ n := Nat.find_spec hex
    have hxm : x ≤ m := Nat.find_min' hex ⟨hm, he⟩
    have hpow : x.divisors.card ^ n < 14 ^ n := by
      rw [← hx.2]
      exact lt_of_le_of_lt ((Nat.totient_le x).trans hxm) hsmall
    have hd : x.divisors.card < 14 := by
      by_contra! h
      exact (Nat.not_le_of_lt hpow) (Nat.pow_le_pow_left h n)
    have hne : x.divisors.card ≠ 13 := by
      intro heq
      have hself := Nat.card_divisors_le_self x
      have hev := Nat.totient_even (show 2 < x by omega)
      rw [hx.2, heq] at hev
      obtain ⟨j, hj⟩ := hev
      obtain ⟨k, hk⟩ := ((by decide : Odd (13 : ℕ)).pow : Odd (13 ^ n : ℕ))
      omega
    change (a n).divisors.card ≤ 12
    simpa only [a, dif_pos hex] using (show x.divisors.card ≤ 12 by omega)
  · simp [a, hex]

end OMA.R_oeis_a107655_R1
