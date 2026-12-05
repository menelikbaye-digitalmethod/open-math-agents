import OMAStatements.S_oeis_a068890

-- Reduction oeis-a068890.R1 of A068890: Smallest nontrivial n-th power whose digits alternate in parity.
-- Credit: @TunaTuskW
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A068890 (`Set.Finite S`) via last-two-digit parity constraints

For every exponent `n ≥ 4` and base `m ≥ 2`, `m ^ n ≥ 16 ≥ 10` has at least two base-10 digits
`[m ^ n % 10, (m ^ n / 10) % 10, ...]`. Alternating digit parity forces
`(m ^ n % 10) % 2 ≠ ((m ^ n / 10) % 10) % 2`:
* When `m` is even, `4 ∣ m ^ n` and the tens digit is odd, which forces `m ^ n % 20 ∈ {12, 16}`
  and in particular `¬ 10 ∣ m` (`H1`).
* When `m` is odd, `m ≥ 3` and the tens digit is even, which forces `m ^ n % 20 < 10` (`H2`).

Since `{n | n < 4}` is finite, finiteness of `S` reduces to finiteness of these two constrained
sets.
-/

namespace OMA.R_oeis_a068890_R1

open OMA.S_oeis_a068890

/-- Even-base branch: `n ≥ 4`, `m ≥ 2` even with `¬ 10 ∣ m` and `m ^ n % 20 ∈ {12, 16}`. -/
def H1 : Prop :=
  Set.Finite {n : ℕ | 4 ≤ n ∧ ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ¬ 10 ∣ m ∧
    (m ^ n % 20 = 12 ∨ m ^ n % 20 = 16) ∧ DigitsAlternateParity (m ^ n)}

/-- Odd-base branch: `n ≥ 4`, `m ≥ 3` odd with `m ^ n % 20 < 10`. -/
def H2 : Prop :=
  Set.Finite {n : ℕ | 4 ≤ n ∧ ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧
    m ^ n % 20 < 10 ∧ DigitsAlternateParity (m ^ n)}

lemma last_two_digits_alt {x : ℕ} (hx : 10 ≤ x) (h : DigitsAlternateParity x) :
    x % 2 ≠ (x / 10) % 2 := by
  have hd : Nat.digits 10 x = [] ++ [x % 10, (x / 10) % 10] ++ Nat.digits 10 (x / 10 / 10) := by
    rw [Nat.digits_def' (by norm_num) (by omega),
      Nat.digits_def' (by norm_num) (by omega)]
    rfl
  have hne := h [] (Nat.digits 10 (x / 10 / 10)) (x % 10) ((x / 10) % 10) hd
  rwa [Nat.mod_mod_of_dvd x (by norm_num : 2 ∣ 10),
    Nat.mod_mod_of_dvd (x / 10) (by norm_num : 2 ∣ 10)] at hne

lemma mod20_of_even_alt {x : ℕ} (h4 : x % 4 = 0) (hne : x % 2 ≠ (x / 10) % 2) :
    x % 20 = 12 ∨ x % 20 = 16 := by
  have hq : x = 20 * (x / 20) + x % 20 := (Nat.div_add_mod x 20).symm
  have hr : x % 20 < 20 := Nat.mod_lt x (by norm_num)
  set r := x % 20
  rw [hq] at h4 hne
  interval_cases r <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a068890.main := by
  intro h1 h2
  have hsub : S ⊆ {n : ℕ | n < 4} ∪
      {n : ℕ | 4 ≤ n ∧ ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ¬ 10 ∣ m ∧
        (m ^ n % 20 = 12 ∨ m ^ n % 20 = 16) ∧ DigitsAlternateParity (m ^ n)} ∪
      {n : ℕ | 4 ≤ n ∧ ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧
        m ^ n % 20 < 10 ∧ DigitsAlternateParity (m ^ n)} := by
    intro n hn
    by_cases hn4 : n < 4
    · left; left; exact hn4
    · obtain ⟨_, m, hm2, halt⟩ := hn
      have hn4' : 4 ≤ n := by omega
      have hge16 : 16 ≤ m ^ n := by
        calc
          16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn4'
          _ ≤ m ^ n := Nat.pow_le_pow_left hm2 n
      have hne := last_two_digits_alt (by omega) halt
      rcases Nat.even_or_odd m with hev | hodd
      · left; right
        have hd4 : 4 ∣ m ^ n := by
          obtain ⟨k, rfl⟩ := hev
          have hpow : (k + k) ^ n = 2 ^ n * k ^ n := by
            rw [show k + k = 2 * k by omega, mul_pow]
          rw [hpow]
          have h4n : 2 ^ 2 ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
          exact dvd_mul_of_dvd_left (by simpa using h4n) _
        have hm4 : m ^ n % 4 = 0 := Nat.mod_eq_zero_of_dvd hd4
        have hmod20 : m ^ n % 20 = 12 ∨ m ^ n % 20 = 16 := mod20_of_even_alt hm4 hne
        have hnd10 : ¬ 10 ∣ m := by
          intro h10
          have h100 : 10 ^ 2 ∣ m ^ n := dvd_trans (Nat.pow_dvd_pow 10 (by omega : 2 ≤ n)) (pow_dvd_pow_of_dvd h10 n)
          norm_num at h100
          omega
        exact ⟨hn4', m, hm2, hev, hnd10, hmod20, halt⟩
      · right
        have hm3 : 3 ≤ m := by
          obtain ⟨k, rfl⟩ := hodd
          omega
        have hodd_pow : Odd (m ^ n) := hodd.pow
        have hmod2 : m ^ n % 2 = 1 := Nat.odd_iff.mp hodd_pow
        have hlt10 : m ^ n % 20 < 10 := by omega
        exact ⟨hn4', m, hm3, hodd, hlt10, halt⟩
  exact (((Set.finite_lt_nat 4).union h1).union h2).subset hsub

end OMA.R_oeis_a068890_R1
