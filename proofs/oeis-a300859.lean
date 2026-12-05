import OMAStatements.S_oeis_a300859
import Mathlib

/-! Proof. With `f n = 1 + n - φ(n) - d(n)` we have `f (p^e) = p^(e-1) - e`. A smaller witness
`j < p^e` with `f j ≥ f (p^e)` rules out a record:
* `p^e ∈ {p, 4, 8, 16}`: `j = 0` (where `f 0 = 1`), or `j = 15` for `16`;
* `p` odd, `e ≥ 2`: `j = 2p^(e-1)`, with `f j = 1 + p^(e-1) + p^(e-2) - 2e`, and
  `p^(e-2) ≥ e - 1`;
* `p = 2`, `e ≥ 5`: `j = 15·2^(e-4)`, with `f j = 11·2^(e-4) + 13 - 4e` against
  `f (2^e) = 8·2^(e-4) - e`, and `2^(e-4) ≥ e - 4`. -/

namespace OMA.P_a300859
open OMA.S_oeis_a300859

lemma card_div_pp (p k : ℕ) (hp : p.Prime) : (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp]; simp

lemma tot_pp (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) : (p ^ k).totient = p ^ k - p ^ (k - 1) := by
  rw [Nat.totient_prime_pow hp hk, Nat.mul_sub, mul_one, ← pow_succ, Nat.sub_add_cancel hk]

lemma f_zero : f 0 = 1 := by simp [f]

lemma f_pp (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) : f (p ^ e) = p ^ (e - 1) - e := by
  have h1 : p ^ (e - 1) ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega)
  unfold f
  rw [tot_pp p e hp he, card_div_pp p e hp]
  omega

theorem result : type_of% @OMA.S_oeis_a300859.main := by
  rintro k ⟨p, e, hp, he, rfl⟩ hrec
  -- it suffices to exhibit `j < p ^ e` with `f (p ^ e) ≤ f j`
  suffices h : ∃ j, j < p ^ e ∧ f (p ^ e) ≤ f j by
    obtain ⟨j, hj, hle⟩ := h
    exact absurd (hrec j hj) (not_lt.mpr hle)
  have hpos : 0 < p ^ e := pow_pos hp.pos e
  rcases Nat.eq_or_lt_of_le he with rfl | he2
  · -- e = 1
    refine ⟨0, by simpa using hp.pos, ?_⟩
    rw [f_pp p 1 hp le_rfl, f_zero]
    simp
  rcases hp.eq_two_or_odd' with rfl | hodd
  · -- p = 2
    by_cases hsmall : e ≤ 4
    · interval_cases e
      · exact ⟨0, by norm_num, by decide⟩
      · exact ⟨0, by norm_num, by decide⟩
      · exact ⟨15, by norm_num, by decide⟩
    · obtain ⟨m, rfl⟩ : ∃ m, e = m + 5 := ⟨e - 5, by omega⟩
      refine ⟨15 * 2 ^ (m + 1), ?_, ?_⟩
      · have : 2 ^ (m + 5) = 16 * 2 ^ (m + 1) := by ring
        have : 0 < 2 ^ (m + 1) := by positivity
        omega
      · have hcop : Nat.Coprime 15 (2 ^ (m + 1)) :=
          Nat.Coprime.pow_right _ (by norm_num)
        have htot : (15 * 2 ^ (m + 1)).totient = 8 * 2 ^ m := by
          rw [Nat.totient_mul hcop, tot_pp 2 (m + 1) Nat.prime_two (by omega)]
          rw [show (15 : ℕ).totient = 8 by decide, show m + 1 - 1 = m by omega, pow_succ]
          omega
        have hdiv : (15 * 2 ^ (m + 1)).divisors.card = 4 * (m + 2) := by
          rw [Nat.Coprime.card_divisors_mul hcop, card_div_pp 2 (m + 1) Nat.prime_two,
            show (15 : ℕ).divisors.card = 4 by decide]
        rw [f_pp 2 (m + 5) Nat.prime_two (by omega)]
        unfold f
        rw [htot, hdiv]
        have hQ : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
        have e1 : 2 ^ (m + 5 - 1) = 8 * 2 ^ (m + 1) := by
          rw [show m + 5 - 1 = m + 1 + 3 by omega, pow_add]; norm_num; ring
        have e2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
  · -- p odd, e ≥ 2
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      rcases hodd with ⟨t, rfl⟩
      omega
    obtain ⟨m, rfl⟩ : ∃ m, e = m + 2 := ⟨e - 2, by omega⟩
    refine ⟨2 * p ^ (m + 1), ?_, ?_⟩
    · have : p ^ (m + 2) = p * p ^ (m + 1) := by ring
      have : 0 < p ^ (m + 1) := pow_pos hp.pos _
      nlinarith
    · have hcop : Nat.Coprime 2 (p ^ (m + 1)) :=
        Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))
      have htot : (2 * p ^ (m + 1)).totient = p ^ (m + 1) - p ^ m := by
        rw [Nat.totient_mul hcop, tot_pp p (m + 1) hp (by omega), Nat.totient_two, one_mul,
          show m + 1 - 1 = m by omega]
      have hdiv : (2 * p ^ (m + 1)).divisors.card = 2 * (m + 2) := by
        rw [Nat.Coprime.card_divisors_mul hcop, card_div_pp p (m + 1) hp, Nat.Prime.divisors
          Nat.prime_two]
        rfl
      rw [f_pp p (m + 2) hp (by omega)]
      unfold f
      rw [htot, hdiv, show m + 2 - 1 = m + 1 by omega]
      have hQ : m + 1 ≤ p ^ m := by
        have h1 : m < 2 ^ m := Nat.lt_two_pow_self
        have h2 : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
        omega
      have hPQ : p ^ m ≤ p ^ (m + 1) := Nat.pow_le_pow_right hp.pos (by omega)
      omega

end OMA.P_a300859

theorem OMA.solution : type_of% @OMA.S_oeis_a300859.main := OMA.P_a300859.result
