import OMAStatements.S_oeis_a087556

namespace OMA.P_oeis_a087556

open OMA.S_oeis_a087556

private theorem decimalLength {b k : ℕ} (hlo : 10 ^ k ≤ b) (hhi : b < 10 ^ (k + 1)) :
    (Nat.digits 10 b).length = k + 1 := by
  have hlo' := (Nat.lt_digits_length_iff (b := 10) (k := k) (by decide) b).2 hlo
  have hhi' := (Nat.digits_length_le_iff (b := 10) (k := k + 1) (by decide) b).2 hhi
  omega

private theorem notPrime_of_factor {d m : ℕ} (hd : 1 < d) (hm : d < m) (hdm : d ∣ m) :
    ¬ m.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdm with h | h <;> omega

-- When the suffix has k digits, the concatenation equals 4477 + (10^k - 1) * a.
private theorem composite_of_length {a b k d : ℕ} (hs : a + b = 4477)
    (hlen : (Nat.digits 10 b).length = k) (hd : 1 < d) (hlt : d < 4477)
    (hbase : 0 < 10 ^ k) (hsum : d ∣ 4477) (hpow : d ∣ 10 ^ k - 1) :
    ¬ (concat a b).Prime := by
  have heq : concat a b = 4477 + (10 ^ k - 1) * a := by
    unfold concat
    rw [Nat.ofDigits_digits_append_digits, hlen, ← hs]
    have hmul : 10 ^ k * a = a + (10 ^ k - 1) * a := by
      calc
        10 ^ k * a = (1 + (10 ^ k - 1)) * a := by
          congr 1
          omega
        _ = _ := by rw [Nat.add_mul, one_mul]
    omega
  rw [heq]
  exact notPrime_of_factor hd (by omega) (dvd_add hsum (dvd_mul_of_dvd_left hpow a))

private theorem counterexample (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hs : a + b = 4477) :
    ¬ (concat a b).Prime := by
  by_cases h10 : b < 10
  · have hlen : (Nat.digits 10 b).length = 1 := decimalLength (k := 0) (by simpa) h10
    unfold concat
    rw [Nat.ofDigits_digits_append_digits, hlen]
    have heq : a = 4477 - b := by omega
    rw [heq]
    interval_cases b
    · exact notPrime_of_factor (d := 17) (by decide) (by decide) (by decide)
    · exact notPrime_of_factor (d := 2) (by decide) (by decide) (by decide)
    · exact notPrime_of_factor (d := 101) (by decide) (by decide) (by decide)
    · exact notPrime_of_factor (d := 2) (by decide) (by decide) (by decide)
    · exact notPrime_of_factor (d := 5) (by decide) (by decide) (by decide)
    · exact notPrime_of_factor (d := 2) (by decide) (by decide) (by decide)
    · exact notPrime_of_factor (d := 13) (by decide) (by decide) (by decide)
    · exact notPrime_of_factor (d := 2) (by decide) (by decide) (by decide)
    · exact notPrime_of_factor (d := 23) (by decide) (by decide) (by decide)
  by_cases h100 : b < 100
  · exact composite_of_length hs (decimalLength (k := 1) (by omega) h100)
      (d := 11) (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h1000 : b < 1000
  · exact composite_of_length hs (decimalLength (k := 2) (by omega) h1000)
      (d := 37) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact composite_of_length hs (decimalLength (k := 3) (by omega) (by omega))
      (d := 11) (by decide) (by decide) (by decide) (by decide) (by decide)

end OMA.P_oeis_a087556

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a087556.main) := by
  intro h
  obtain ⟨a, b, ha, hb, hs, hp⟩ := h 4477 (by decide) (by decide)
  exact OMA.P_oeis_a087556.counterexample a b ha hb hs hp
