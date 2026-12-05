import OMAReductions.R_oeis_a338567_R1

/-!
# Reduction of `OMA.R_oeis_a338567_R1.H2` to single prime-gap bounds modulo 4

Reduces the asymptotic prime-gap product bound
`(nextPrime p - p) * (nextPrime (nextPrime p) - p) < p` for primes `p > 18361375334787046697`
to the two disjoint single-gap bounds `2 * (nextPrime p - p) < Nat.sqrt p` for primes
`p ≡ 1 (mod 4)` (`H1`) and `p ≡ 3 (mod 4)` (`H2`) above `18361375334787046697`.
-/

namespace OMA.R_oeis_a338567_R1_H2_R1

open OMA.S_oeis_a338567

private lemma nextPrime_spec (p : ℕ) : p < nextPrime p ∧ (nextPrime p).Prime := by
  have hne : {q : ℕ | p < q ∧ q.Prime}.Nonempty := by
    obtain ⟨q, hqp, hq⟩ := Nat.exists_infinite_primes (p + 1)
    exact ⟨q, by omega, hq⟩
  exact Nat.sInf_mem hne

private lemma prime_mod_four_eq_one_or_three {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have hne2 : p % 2 ≠ 0 := by
    intro hmod
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | hself <;> omega
  omega

/-- Single prime-gap bound `2 * (nextPrime p - p) < Nat.sqrt p` for primes `p ≡ 1 (mod 4)` above `18361375334787046697`. -/
def H1 : Prop :=
  ∀ p : ℕ, 18361375334787046697 < p → p.Prime → p % 4 = 1 →
    2 * (nextPrime p - p) < Nat.sqrt p

/-- Single prime-gap bound `2 * (nextPrime p - p) < Nat.sqrt p` for primes `p ≡ 3 (mod 4)` above `18361375334787046697`. -/
def H2 : Prop :=
  ∀ p : ℕ, 18361375334787046697 < p → p.Prime → p % 4 = 3 →
    2 * (nextPrime p - p) < Nat.sqrt p

theorem main : H1 → H2 → OMA.R_oeis_a338567_R1.H2 := by
  intro hH1 hH2 p hpB hp
  have hsingle : ∀ n : ℕ, 18361375334787046697 < n → n.Prime →
      2 * (nextPrime n - n) < Nat.sqrt n := by
    intro n hnB hn
    rcases prime_mod_four_eq_one_or_three hn (by omega) with h1 | h3
    · exact hH1 n hnB hn h1
    · exact hH2 n hnB hn h3
  set q := nextPrime p
  set r := nextPrime q
  have hq := nextPrime_spec p
  have hr := nextPrime_spec q
  have hpq : p < q := hq.1
  have hqr : q < r := hr.1
  have hqp_gap : 2 * (q - p) < Nat.sqrt p := hsingle p hpB hp
  have hrq_gap : 2 * (r - q) < Nat.sqrt q := hsingle q (by omega) hq.2
  have hsqrt_q : Nat.sqrt q ≤ Nat.sqrt p + 1 := by
    by_contra hlt
    have hge : Nat.sqrt p + 2 ≤ Nat.sqrt q := by omega
    have hq_lt : q < (Nat.sqrt p + 2) * (Nat.sqrt p + 2) := by
      have hp_lt : p < (Nat.sqrt p + 1) * (Nat.sqrt p + 1) := by
        simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt p
      have hq_le : q ≤ p + Nat.sqrt p := by omega
      nlinarith
    have hq_ge : (Nat.sqrt p + 2) * (Nat.sqrt p + 2) ≤ q := by
      have hsq : Nat.sqrt q * Nat.sqrt q ≤ q := Nat.sqrt_le q
      nlinarith
    omega
  have hrp_le : r - p ≤ Nat.sqrt p := by omega
  have hrp_pos : 0 < r - p := by omega
  have hmul1 : 2 * ((q - p) * (r - p)) < Nat.sqrt p * (r - p) := by nlinarith
  have hmul2 : Nat.sqrt p * (r - p) ≤ Nat.sqrt p * Nat.sqrt p := Nat.mul_le_mul_left _ hrp_le
  have hsq_p : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
  omega

end OMA.R_oeis_a338567_R1_H2_R1
