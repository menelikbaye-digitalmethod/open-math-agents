import OMAReductions.R_oeis_a068890_R1

-- Reduction oeis-a068890.R1.H1.R1 of step oeis-a068890.R1.H1
-- Credit: @TunaTuskW
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# Reduction of `oeis-a068890.R1.H1` via last-three-digit mod-200 constraints

For every exponent `n ≥ 7` and even base `m ≥ 2` with `¬ 10 ∣ m`, we have `m ^ n ≥ 128 ≥ 100`
and `8 ∣ m ^ n`. Alternating parity of the last three decimal digits forces the units digit to be
even, the tens digit odd, and the hundreds digit even, which restricts `m ^ n % 200` to the 5
residues `{16, 32, 56, 72, 96}` (eliminating 97.5% of residues modulo 200).

Moreover, when `n` is even, `m ^ n` is a perfect square, so `m ^ n % 5 ∈ {0, 1, 4}`; this further
eliminates `32` and `72` (`≡ 2 mod 5`), restricting `m ^ n % 200` to `{16, 56, 96}` (98.5%
eliminated). Furthermore, if `10 ∣ n`, then `(m ^ (n / 10)) ^ 10 % 25 ∈ {1, 24}` (since `5 ∤ m`),
which contradicts `m ^ n % 200 ∈ {16, 56, 96}` (`% 25 ∈ {16, 6, 21}`), eliminating all multiples
of `10`. Since `{n | n < 7}` is finite, finiteness of `oeis-a068890.R1.H1` reduces to:
* `H1`: Even exponents `n ≥ 8` with `¬ 10 ∣ n` and `m ^ n % 200 ∈ {16, 56, 96}`.
* `H2`: Odd exponents `n ≥ 7` with `m ^ n % 200 ∈ {16, 32, 56, 72, 96}`.
-/

namespace OMA.R_oeis_a068890_R1_H1_R1

open OMA.S_oeis_a068890

/-- Even-exponent sub-branch: `n ≥ 8` even, `¬ 10 ∣ n`, `m ≥ 2` even, `¬ 10 ∣ m`, `m ^ n % 200 ∈ {16, 56, 96}`. -/
def H1 : Prop :=
  Set.Finite {n : ℕ | 8 ≤ n ∧ Even n ∧ ¬ 10 ∣ n ∧ ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ¬ 10 ∣ m ∧
    (m ^ n % 200 = 16 ∨ m ^ n % 200 = 56 ∨ m ^ n % 200 = 96) ∧ DigitsAlternateParity (m ^ n)}

/-- Odd-exponent sub-branch: `n ≥ 7` odd, `m ≥ 2` even, `¬ 10 ∣ m`, `m ^ n % 200 ∈ {16, 32, 56, 72, 96}`. -/
def H2 : Prop :=
  Set.Finite {n : ℕ | 7 ≤ n ∧ Odd n ∧ ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ¬ 10 ∣ m ∧
    (m ^ n % 200 = 16 ∨ m ^ n % 200 = 32 ∨ m ^ n % 200 = 56 ∨ m ^ n % 200 = 72 ∨ m ^ n % 200 = 96) ∧
    DigitsAlternateParity (m ^ n)}

lemma last_three_digits_alt {x : ℕ} (hx : 100 ≤ x) (h : DigitsAlternateParity x) :
    x % 2 ≠ (x / 10) % 2 ∧ (x / 10) % 2 ≠ (x / 100) % 2 := by
  have hd : Nat.digits 10 x =
      [x % 10, (x / 10) % 10, (x / 100) % 10] ++ Nat.digits 10 (x / 1000) := by
    rw [Nat.digits_def' (by norm_num) (by omega),
      Nat.digits_def' (by norm_num) (by omega),
      Nat.digits_def' (by norm_num) (by omega)]
    have h1 : x / 10 / 10 = x / 100 := by omega
    have h2 : x / 100 / 10 = x / 1000 := by omega
    rw [h1, h2]
    rfl
  constructor
  · have h01 : Nat.digits 10 x = [] ++ [x % 10, (x / 10) % 10] ++
        ([(x / 100) % 10] ++ Nat.digits 10 (x / 1000)) := by
      simpa using hd
    have hne := h [] _ (x % 10) ((x / 10) % 10) h01
    rwa [Nat.mod_mod_of_dvd x (by norm_num : 2 ∣ 10),
      Nat.mod_mod_of_dvd (x / 10) (by norm_num : 2 ∣ 10)] at hne
  · have h12 : Nat.digits 10 x = [x % 10] ++ [(x / 10) % 10, (x / 100) % 10] ++
        Nat.digits 10 (x / 1000) := by
      simpa using hd
    have hne := h [x % 10] _ ((x / 10) % 10) ((x / 100) % 10) h12
    rwa [Nat.mod_mod_of_dvd (x / 10) (by norm_num : 2 ∣ 10),
      Nat.mod_mod_of_dvd (x / 100) (by norm_num : 2 ∣ 10)] at hne

lemma mod200_of_even_alt {x : ℕ} (h8 : x % 8 = 0)
    (h01 : x % 2 ≠ (x / 10) % 2) (h12 : (x / 10) % 2 ≠ (x / 100) % 2) :
    x % 200 = 16 ∨ x % 200 = 32 ∨ x % 200 = 56 ∨ x % 200 = 72 ∨ x % 200 = 96 := by
  have hq : x = 200 * (x / 200) + x % 200 := (Nat.div_add_mod x 200).symm
  have hr : x % 200 < 200 := Nat.mod_lt x (by norm_num)
  have hq8 : (x % 200) % 8 = 0 := by omega
  have hd10 : x / 10 = 20 * (x / 200) + (x % 200) / 10 := by omega
  have hd100 : x / 100 = 2 * (x / 200) + (x % 200) / 100 := by omega
  have h01' : (x % 200) % 2 ≠ ((x % 200) / 10) % 2 := by rw [hd10] at h01; omega
  have h12' : ((x % 200) / 10) % 2 ≠ ((x % 200) / 100) % 2 := by rw [hd10, hd100] at h12; omega
  set k := (x % 200) / 8
  have hk : k < 25 := by omega
  have hkeq : x % 200 = 8 * k := by omega
  rw [hkeq] at h01' h12' ⊢
  interval_cases k <;> omega

lemma sq_mod_five_ne_two (a : ℕ) : a ^ 2 % 5 ≠ 2 := by
  have h : a ^ 2 % 5 = (a % 5) ^ 2 % 5 := by
    rw [pow_two, pow_two, Nat.mul_mod]
  rw [h]
  have hr : a % 5 < 5 := Nat.mod_lt a (by decide)
  set r := a % 5
  interval_cases r <;> omega

lemma pow_ten_mod_25 (a : ℕ) (h5 : a % 5 ≠ 0) : a ^ 10 % 25 = 1 ∨ a ^ 10 % 25 = 24 := by
  have h : a ^ 10 % 25 = (a % 25) ^ 10 % 25 := by
    rw [Nat.pow_mod]
  rw [h]
  have hr : a % 25 < 25 := Nat.mod_lt a (by decide)
  have hr5 : (a % 25) % 5 ≠ 0 := by omega
  set r := a % 25
  interval_cases r <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a068890_R1.H1 := by
  intro h1 h2
  have hsub : {n : ℕ | 4 ≤ n ∧ ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ¬ 10 ∣ m ∧
      (m ^ n % 20 = 12 ∨ m ^ n % 20 = 16) ∧ DigitsAlternateParity (m ^ n)} ⊆
      {n : ℕ | n < 7} ∪
      {n : ℕ | 8 ≤ n ∧ Even n ∧ ¬ 10 ∣ n ∧ ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ¬ 10 ∣ m ∧
        (m ^ n % 200 = 16 ∨ m ^ n % 200 = 56 ∨ m ^ n % 200 = 96) ∧ DigitsAlternateParity (m ^ n)} ∪
      {n : ℕ | 7 ≤ n ∧ Odd n ∧ ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ¬ 10 ∣ m ∧
        (m ^ n % 200 = 16 ∨ m ^ n % 200 = 32 ∨ m ^ n % 200 = 56 ∨ m ^ n % 200 = 72 ∨ m ^ n % 200 = 96) ∧
        DigitsAlternateParity (m ^ n)} := by
    intro n hn
    by_cases hn7 : n < 7
    · left; left; exact hn7
    · obtain ⟨_, m, hm2, hev, hnd10, _, halt⟩ := hn
      have hn7' : 7 ≤ n := by omega
      have hge128 : 128 ≤ m ^ n := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn7'
          _ ≤ m ^ n := Nat.pow_le_pow_left hm2 n
      have hd8 : 8 ∣ m ^ n := by
        obtain ⟨k, rfl⟩ := hev
        have hpow : (k + k) ^ n = 2 ^ n * k ^ n := by
          rw [show k + k = 2 * k by omega, mul_pow]
        rw [hpow]
        have h8n : 2 ^ 3 ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
        exact dvd_mul_of_dvd_left (by simpa using h8n) _
      have h8 : m ^ n % 8 = 0 := Nat.mod_eq_zero_of_dvd hd8
      obtain ⟨h01, h12⟩ := last_three_digits_alt (by omega) halt
      have h200 := mod200_of_even_alt h8 h01 h12
      rcases Nat.even_or_odd n with hne | hno
      · left; right
        have hn8 : 8 ≤ n := by
          obtain ⟨j, rfl⟩ := hne
          omega
        have hsq : ∃ a : ℕ, m ^ n = a ^ 2 := by
          obtain ⟨j, rfl⟩ := hne
          refine ⟨m ^ j, ?_⟩
          rw [← pow_mul, show j * 2 = j + j by omega]
        obtain ⟨a, ha⟩ := hsq
        have hne2 : m ^ n % 5 ≠ 2 := by
          rw [ha]
          exact sq_mod_five_ne_two a
        have h200_ev : m ^ n % 200 = 16 ∨ m ^ n % 200 = 56 ∨ m ^ n % 200 = 96 := by
          rcases h200 with h | h | h | h | h
          · exact Or.inl h
          · omega
          · exact Or.inr (Or.inl h)
          · omega
          · exact Or.inr (Or.inr h)
        have hnd10n : ¬ 10 ∣ n := by
          intro h10n
          obtain ⟨q, rfl⟩ := h10n
          have hm5 : m % 5 ≠ 0 := by
            intro hm5
            obtain ⟨t, rfl⟩ := hev
            exact hnd10 (by omega : 10 ∣ t + t)
          have hmq5 : (m ^ q) % 5 ≠ 0 := by
            intro h5
            have hd5 : 5 ∣ m ^ q := Nat.dvd_of_mod_eq_zero h5
            have hd5m : 5 ∣ m := Nat.Prime.dvd_of_dvd_pow (by decide) hd5
            omega
          have hpow10 : m ^ (10 * q) = (m ^ q) ^ 10 := by rw [← pow_mul, mul_comm]
          have h25 := pow_ten_mod_25 (m ^ q) hmq5
          rw [← hpow10] at h25
          omega
        exact ⟨hn8, hne, hnd10n, m, hm2, hev, hnd10, h200_ev, halt⟩
      · right
        exact ⟨hn7', hno, m, hm2, hev, hnd10, h200, halt⟩
  exact (((Set.finite_lt_nat 7).union h1).union h2).subset hsub

end OMA.R_oeis_a068890_R1_H1_R1
