import OMAStatements.S_oeis_a379603
import Mathlib

namespace OMA.R_oeis_a379603_R1

open OMA.S_oeis_a379603

/-- Both candidate families satisfy the digit-count bounds and have squares
whose base-10 digits are all at least 6. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    eligible (2 * n) (evenValue n) ∧ eligible (2 * n + 1) (10 * evenValue n + 6)

/-- Even-length maximality reduced to the `q = 2` complement equation:
for `y = 10^(2n) - k > evenValue n`, we must have `q = k^2 / 10^(2n) = 2`,
`8 * 10^(2n) ≤ 3 * k^2 + 2`, all digits of `2k - 3` at most `3`, and all
lower `2n` digits of `k^2` at least `6`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 5 ≤ n → 1 ≤ k → 3 * k < 5 * 10 ^ n + 1 →
    8 * 10 ^ (2 * n) ≤ 3 * k ^ 2 + 2 →
    (∀ i : ℕ, i < 2 * n → 6 ≤ k ^ 2 % 10 ^ (2 * n) / 10 ^ i % 10) →
    (∀ i : ℕ, (2 * k - 3) / 10 ^ i % 10 ≤ 3) → False

/-- Odd-length maximality reduced to the complement equation:
for `y = 10^(2n+1) - k > 10 * evenValue n + 6`, letting `q = k^2 / 10^(2n+1)`,
all digits of `2k - q - 1` must be at most `3` and all lower `2n+1` digits of
`k^2` must be at least `6`. -/
def H3 : Prop :=
  ∀ n k : ℕ, 5 ≤ n → 1 ≤ k → k < 10 ^ (2 * n + 1) - (10 * evenValue n + 6) →
    (∀ i : ℕ, i < 2 * n + 1 → 6 ≤ k ^ 2 % 10 ^ (2 * n + 1) / 10 ^ i % 10) →
    (∀ i : ℕ, (2 * k - k ^ 2 / 10 ^ (2 * n + 1) - 1) / 10 ^ i % 10 ≤ 3) → False

lemma div_ten_pow_add_of_lt {A r d i : ℕ} (_hr : r < 10 ^ d) (hi : i < d) :
    (A * 10 ^ d + r) / 10 ^ i % 10 = r / 10 ^ i % 10 := by
  have hd : d = i + (d - i) := by omega
  have h1 : 1 ≤ d - i := by omega
  have hpow : 10 ^ d = 10 ^ i * 10 ^ (d - i) := by rw [← pow_add, ← hd]
  have hten : 10 ∣ 10 ^ (d - i) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h1
    rw [hm, pow_add, pow_one]
    exact dvd_mul_left 10 (10 ^ m)
  obtain ⟨t, ht⟩ := hten
  have hpos : 0 < 10 ^ i := by positivity
  have hdiv : (A * 10 ^ d + r) / 10 ^ i = A * 10 ^ (d - i) + r / 10 ^ i := by
    rw [show A * 10 ^ d + r = r + 10 ^ i * (A * 10 ^ (d - i)) by rw [hpow]; ring,
      Nat.add_mul_div_left _ _ hpos]
    ring
  rw [hdiv, ht, ← mul_assoc, mul_comm A 10, mul_assoc, add_comm,
    Nat.add_mul_mod_self_left]

lemma div_ten_pow_add_hi {A r d i : ℕ} (hr : r < 10 ^ d) :
    (A * 10 ^ d + r) / 10 ^ (d + i) % 10 = A / 10 ^ i % 10 := by
  have hpos : 0 < 10 ^ d := by positivity
  rw [pow_add, ← Nat.div_div_eq_div_mul]
  have hdiv : (A * 10 ^ d + r) / 10 ^ d = A := by
    rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr, zero_add]
  rw [hdiv]

lemma lower_bound_of_digits_ge_six :
    ∀ m r : ℕ, (∀ i : ℕ, i < m → 6 ≤ r / 10 ^ i % 10) → 2 * 10 ^ m ≤ 3 * r + 2 := by
  intro m
  induction m with
  | zero =>
    intro r _
    simp
  | succ m ih =>
    intro r hr
    have h0 : 6 ≤ r % 10 := by
      have := hr 0 (Nat.zero_lt_succ m)
      simpa using this
    have hrest : ∀ i : ℕ, i < m → 6 ≤ (r / 10) / 10 ^ i % 10 := by
      intro i hi
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hr (i + 1) (by omega)
    have hih := ih (r / 10) hrest
    have hsplit : r = 10 * (r / 10) + r % 10 := (Nat.div_add_mod r 10).symm
    rw [pow_succ']
    omega

lemma complement_digits_le_three :
    ∀ m A M : ℕ, A + M = 10 ^ m - 1 →
      (∀ i : ℕ, i < m → 6 ≤ A / 10 ^ i % 10) →
      ∀ i : ℕ, M / 10 ^ i % 10 ≤ 3 := by
  intro m
  induction m with
  | zero =>
    intro A M hsum _ i
    simp at hsum
    have hM : M = 0 := by omega
    subst hM
    simp
  | succ m ih =>
    intro A M hsum hA i
    have hpow : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by omega)
    have hsum' : A + M = 10 * (10 ^ m - 1) + 9 := by
      rw [hsum, pow_succ']
      omega
    have h0 : 6 ≤ A % 10 := by
      have := hA 0 (Nat.zero_lt_succ m)
      simpa using this
    have hmod : (A % 10 + M % 10) % 10 = 9 := by
      have h1 : (A + M) % 10 = 9 := by omega
      rwa [Nat.add_mod] at h1
    have hA10 : A % 10 < 10 := Nat.mod_lt A (by omega)
    have hM10 : M % 10 < 10 := Nat.mod_lt M (by omega)
    have h9 : A % 10 + M % 10 = 9 := by omega
    have hM0 : M % 10 ≤ 3 := by omega
    have hdivsum : A / 10 + M / 10 = 10 ^ m - 1 := by omega
    have hArest : ∀ j : ℕ, j < m → 6 ≤ (A / 10) / 10 ^ j % 10 := by
      intro j hj
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hA (j + 1) (by omega)
    have hih := ih (A / 10) (M / 10) hdivsum hArest
    cases i with
    | zero => simpa using hM0
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact hih j

lemma three_dvd_five_pow_add_one (n : ℕ) : 3 ∣ 5 * 10 ^ n + 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : 5 * 10 ^ (n + 1) + 1 = 10 * (5 * 10 ^ n + 1) - 9 := by
      rw [pow_succ']
      omega
    omega

lemma sq_sub_decomp {d k : ℕ} (hk : k ≤ 10 ^ d) (hkq : 2 * k - k ^ 2 / 10 ^ d ≤ 10 ^ d)
    (hqk : k ^ 2 / 10 ^ d ≤ 2 * k) :
    (10 ^ d - k) ^ 2 = (10 ^ d - (2 * k - k ^ 2 / 10 ^ d)) * 10 ^ d + k ^ 2 % 10 ^ d := by
  set q := k ^ 2 / 10 ^ d
  set r := k ^ 2 % 10 ^ d
  have hqr : q * 10 ^ d + r = k ^ 2 := by
    rw [mul_comm]
    exact Nat.div_add_mod (k ^ 2) (10 ^ d)
  zify [hk, hkq, hqk]
  have hqrZ : (q : ℤ) * (10 : ℤ) ^ d + (r : ℤ) = (k : ℤ) ^ 2 := by exact_mod_cast hqr
  nlinarith

lemma digits_of_complement_good {d k : ℕ} (hd : 10 ≤ d) (hk1 : 1 ≤ k)
    (hkhi : 2 * k < 10 ^ d) (hbound : 9 * 10 ^ (d - 1) ≤ 10 ^ d - k)
    (hq2k : k ^ 2 / 10 ^ d ≤ 2 * k - 1)
    (hgood : good ((10 ^ d - k) ^ 2)) :
    (∀ i : ℕ, i < d → 6 ≤ k ^ 2 % 10 ^ d / 10 ^ i % 10) ∧
      (∀ i : ℕ, (2 * k - k ^ 2 / 10 ^ d - 1) / 10 ^ i % 10 ≤ 3) := by
  set q := k ^ 2 / 10 ^ d
  set r := k ^ 2 % 10 ^ d
  have hq2k' : q ≤ 2 * k - 1 := hq2k
  have hkq_lt : 2 * k - q < 10 ^ d := lt_of_le_of_lt (Nat.sub_le _ _) hkhi
  have hk : k ≤ 10 ^ d := by omega
  have hkq : 2 * k - q ≤ 10 ^ d := hkq_lt.le
  have hqk : q ≤ 2 * k := by omega
  have hdecomp := sq_sub_decomp hk hkq hqk
  set A := 10 ^ d - (2 * k - q)
  set M := 2 * k - q - 1
  have hApos : 1 ≤ A := Nat.sub_pos_of_lt hkq_lt
  have hAM : A + M = 10 ^ d - 1 := by omega
  have hrlt : r < 10 ^ d := Nat.mod_lt _ (by positivity)
  have hlow : ∀ i : ℕ, i < d → 6 ≤ r / 10 ^ i % 10 := by
    intro i hi
    have hpow : 10 ^ i ≤ (10 ^ d - k) ^ 2 := by
      have h1 : 10 ^ i ≤ 10 ^ d := Nat.pow_le_pow_right (by omega) hi.le
      have h2 : 10 ^ d ≤ A * 10 ^ d := Nat.le_mul_of_pos_left (10 ^ d) hApos
      omega
    have hg := hgood i hpow
    rw [hdecomp, div_ten_pow_add_of_lt hrlt hi] at hg
    exact hg
  have hhi : ∀ i : ℕ, i < d → 6 ≤ A / 10 ^ i % 10 := by
    intro i hi
    have hpow : 10 ^ (d + i) ≤ (10 ^ d - k) ^ 2 := by
      have hy2 : 81 * 10 ^ (2 * (d - 1)) ≤ (10 ^ d - k) ^ 2 := by
        have := Nat.mul_le_mul hbound hbound
        simpa [← pow_two, mul_pow, ← pow_mul, mul_comm (d - 1) 2] using this
      have h1 : d + i ≤ 2 * d - 1 := by omega
      have h2 : 10 ^ (d + i) ≤ 10 ^ (2 * d - 1) := Nat.pow_le_pow_right (by omega) h1
      have h3 : 10 ^ (2 * d - 1) ≤ 81 * 10 ^ (2 * (d - 1)) := by
        have : 2 * d - 1 = 2 * (d - 1) + 1 := by omega
        rw [this, pow_succ]
        omega
      omega
    have hg := hgood (d + i) hpow
    rw [hdecomp, div_ten_pow_add_hi hrlt] at hg
    exact hg
  exact ⟨hlow, complement_digits_le_three d A M hAM hhi⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a379603.main := by
  intro h1 h2 h3 n hn
  have hcand := h1 n hn
  refine ⟨⟨hcand.1, ?_⟩, ⟨hcand.2, ?_⟩⟩
  · intro y hy
    by_contra hlt
    have hgt : evenValue n < y := Nat.lt_of_not_ge hlt
    have hylt : y < 10 ^ (2 * n) := hy.2.1
    set d := 2 * n
    set k := 10 ^ d - y
    have hk1 : 1 ≤ k := by omega
    have hdvd := three_dvd_five_pow_add_one n
    have h100 : (100 : ℕ) ^ n = 10 ^ (2 * n) := by
      rw [show (100 : ℕ) = 10 ^ 2 by norm_num, ← pow_mul]
    have hev : evenValue n = 10 ^ d - (5 * 10 ^ n + 1) / 3 := by
      dsimp [evenValue, d]
      rw [h100]
    have h5n : (5 * 10 ^ n + 1) / 3 < 10 ^ d := by
      have hle : 10 ^ (n + 1) ≤ 10 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_succ'] at hle
      have h10n : 10 ^ 5 ≤ 10 ^ n := Nat.pow_le_pow_right (by omega) hn
      norm_num at h10n
      omega
    have hklt : k < (5 * 10 ^ n + 1) / 3 := by omega
    have h3k : 3 * k < 5 * 10 ^ n + 1 := by omega
    have h10n : 10 ^ 5 ≤ 10 ^ n := Nat.pow_le_pow_right (by omega) hn
    have hk2n : 2 * k < 10 ^ d := by
      have hle : 4 * 10 ^ n < 10 ^ d := by
        have : d = n + n := by omega
        rw [this, pow_add]
        nlinarith
      omega
    have hqle : k ^ 2 / 10 ^ d ≤ 2 := by
      have hk2 : 9 * k ^ 2 ≤ 25 * 10 ^ d := by
        have h3k' : 3 * k ≤ 5 * 10 ^ n := by omega
        have := Nat.mul_le_mul h3k' h3k'
        rw [show (3 * k) * (3 * k) = 9 * k ^ 2 by ring,
          show (5 * 10 ^ n) * (5 * 10 ^ n) = 25 * 10 ^ d by rw [← pow_two, mul_pow, ← pow_mul]; ring] at this
        exact this
      have hpos : 1 ≤ 10 ^ d := Nat.one_le_pow _ _ (by omega)
      have hlt3 : k ^ 2 < 10 ^ d * 3 := by linarith
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt3)
    have hq2k : k ^ 2 / 10 ^ d ≤ 2 * k - 1 := by
      by_cases hk_one : k = 1
      · have hlt1 : 1 ^ 2 < 10 ^ d := by
          have : 1 < 10 ^ d := Nat.one_lt_pow (by omega) (by omega)
          omega
        have h0 : k ^ 2 / 10 ^ d = 0 := by
          rw [hk_one]
          exact Nat.div_eq_of_lt hlt1
        omega
      · omega
    have hbound : 9 * 10 ^ (d - 1) ≤ 10 ^ d - k := by
      have h10d : 10 ^ d = 10 * 10 ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      have hle : 2 * 10 ^ n ≤ 10 ^ (d - 1) := by
        have hp : 10 ^ (n + 1) ≤ 10 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ'] at hp
        linarith
      have hk_lt_hm1 : k < 10 ^ (d - 1) := by
        have : 3 * (2 * 10 ^ n) = 6 * 10 ^ n := by ring
        linarith
      have h9 : 9 * 10 ^ (d - 1) ≤ 10 * 10 ^ (d - 1) - k :=
        Nat.le_sub_of_add_le (by linarith)
      rwa [← h10d] at h9
    have hyk : 10 ^ d - k = y := by omega
    have hgoody : good ((10 ^ d - k) ^ 2) := by
      rw [hyk]
      exact hy.2.2
    obtain ⟨hlow, hcomp⟩ := digits_of_complement_good (by omega) hk1 hk2n hbound hq2k hgoody
    have hrlb := lower_bound_of_digits_ge_six d (k ^ 2 % 10 ^ d) hlow
    set q := k ^ 2 / 10 ^ d
    have hqr : q * 10 ^ d + k ^ 2 % 10 ^ d = k ^ 2 := by
      rw [mul_comm]
      exact Nat.div_add_mod (k ^ 2) (10 ^ d)
    have hqle' : q ≤ 2 := hqle
    have hqcases : q = 0 ∨ q = 1 ∨ q = 2 := by
      rcases Nat.eq_zero_or_pos q with h0 | hpos
      · exact Or.inl h0
      · rcases Nat.eq_or_lt_of_le hqle' with h2 | hlt2
        · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl (by omega))
    rcases hqcases with hq0 | hq1 | hq2
    · have h2k2 : 2 * 10 ^ d ≤ 3 * k ^ 2 + 2 := by
        rw [hq0] at hqr
        omega
      have hklt10n : k < 10 ^ n := by
        have hlt2 : k ^ 2 < 10 ^ d := by
          rw [hq0] at hqr
          have : k ^ 2 % 10 ^ d < 10 ^ d := Nat.mod_lt _ (by positivity)
          omega
        by_contra hc
        have hge : 10 ^ n ≤ k := Nat.le_of_not_lt hc
        have hsq := Nat.mul_le_mul hge hge
        simp_rw [← pow_two] at hsq
        rw [← pow_mul, mul_comm n 2] at hsq
        linarith
      have hkgt8 : 8 * 10 ^ (n - 1) < k := by
        by_contra hc
        have hle : k ≤ 8 * 10 ^ (n - 1) := Nat.le_of_not_lt hc
        have hsq := Nat.mul_le_mul hle hle
        simp_rw [← pow_two] at hsq
        have hd2 : d = 2 * (n - 1) + 2 := by omega
        rw [hd2, pow_add, show (10 : ℕ) ^ 2 = 100 by norm_num] at h2k2
        have h64 : (8 * 10 ^ (n - 1)) ^ 2 = 64 * 10 ^ (2 * (n - 1)) := by
          rw [mul_pow, ← pow_mul]; ring
        have h100_le : 100 ≤ 10 ^ (2 * (n - 1)) := by
          have : 10 ^ 2 ≤ 10 ^ (2 * (n - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
          norm_num at this
          exact this
        linarith
      have hMrange : 16 * 10 ^ (n - 1) ≤ 2 * k - q - 1 ∧ 2 * k - q - 1 < 20 * 10 ^ (n - 1) := by
        have hn1 : 10 ^ n = 10 * 10 ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        omega
      have hMdiv : (2 * k - q - 1) / 10 ^ (n - 1) % 10 ≥ 6 := by
        have hpos : 0 < 10 ^ (n - 1) := by positivity
        have h1 : 16 ≤ (2 * k - q - 1) / 10 ^ (n - 1) := (Nat.le_div_iff_mul_le hpos).mpr (by linarith)
        have h2 : (2 * k - q - 1) / 10 ^ (n - 1) < 20 := Nat.div_lt_of_lt_mul (by linarith)
        omega
      have hMle := hcomp (n - 1)
      omega
    · have h5k2 : 5 * 10 ^ d ≤ 3 * k ^ 2 + 2 := by
        rw [hq1] at hqr
        omega
      have hklt2 : k ^ 2 < 2 * 10 ^ d := by
        rw [hq1] at hqr
        have : k ^ 2 % 10 ^ d < 10 ^ d := Nat.mod_lt _ (by positivity)
        omega
      have hkgt128 : 128 * 10 ^ (n - 2) < k := by
        by_contra hc
        have hle : k ≤ 128 * 10 ^ (n - 2) := Nat.le_of_not_lt hc
        have hsq := Nat.mul_le_mul hle hle
        simp_rw [← pow_two] at hsq
        have hd4 : d = 2 * (n - 2) + 4 := by omega
        rw [hd4, pow_add, show (10 : ℕ) ^ 4 = 10000 by norm_num] at h5k2
        have h16 : (128 * 10 ^ (n - 2)) ^ 2 = 16384 * 10 ^ (2 * (n - 2)) := by
          rw [mul_pow, ← pow_mul]; ring
        have h10_6 : 1000000 ≤ 10 ^ (2 * (n - 2)) := by
          have : 10 ^ 6 ≤ 10 ^ (2 * (n - 2)) := Nat.pow_le_pow_right (by omega) (by omega)
          norm_num at this
          exact this
        linarith
      have hklt142 : k < 142 * 10 ^ (n - 2) := by
        by_contra hc
        have hge : 142 * 10 ^ (n - 2) ≤ k := Nat.le_of_not_lt hc
        have hsq := Nat.mul_le_mul hge hge
        simp_rw [← pow_two] at hsq
        have hd4 : d = 2 * (n - 2) + 4 := by omega
        rw [hd4, pow_add, show (10 : ℕ) ^ 4 = 10000 by norm_num] at hklt2
        have h20 : (142 * 10 ^ (n - 2)) ^ 2 = 20164 * 10 ^ (2 * (n - 2)) := by
          rw [mul_pow, ← pow_mul]; ring
        linarith
      have hMrange : 25 * 10 ^ (n - 1) ≤ 2 * k - q - 1 ∧ 2 * k - q - 1 < 29 * 10 ^ (n - 1) := by
        have hn1 : 10 ^ (n - 1) = 10 * 10 ^ (n - 2) := by
          conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
        omega
      have hMdiv : 5 ≤ (2 * k - q - 1) / 10 ^ (n - 1) % 10 := by
        have hpos : 0 < 10 ^ (n - 1) := by positivity
        have h1 : 25 ≤ (2 * k - q - 1) / 10 ^ (n - 1) := (Nat.le_div_iff_mul_le hpos).mpr (by linarith)
        have h2 : (2 * k - q - 1) / 10 ^ (n - 1) < 29 := Nat.div_lt_of_lt_mul (by linarith)
        omega
      have hMle := hcomp (n - 1)
      omega
    · have h8k2 : 8 * 10 ^ d ≤ 3 * k ^ 2 + 2 := by
        rw [hq2] at hqr
        omega
      have hcomp' : ∀ i : ℕ, (2 * k - 3) / 10 ^ i % 10 ≤ 3 := by
        intro i
        have := hcomp i
        rwa [show 2 * k - q - 1 = 2 * k - 3 by omega] at this
      exact h2 n k hn hk1 h3k h8k2 hlow hcomp'
  · intro y hy
    by_contra hlt
    have hgt : 10 * evenValue n + 6 < y := Nat.lt_of_not_ge hlt
    have hylt : y < 10 ^ (2 * n + 1) := hy.2.1
    set d := 2 * n + 1
    set k := 10 ^ d - y
    have hk1 : 1 ≤ k := by omega
    have hklt : k < 10 ^ d - (10 * evenValue n + 6) := by omega
    have h100 : (100 : ℕ) ^ n = 10 ^ (2 * n) := by
      rw [show (100 : ℕ) = 10 ^ 2 by norm_num, ← pow_mul]
    have h10n : 10 ^ 5 ≤ 10 ^ n := Nat.pow_le_pow_right (by omega) hn
    have hev_lb : 10 ^ (2 * n) - 2 * 10 ^ n ≤ evenValue n := by
      dsimp [evenValue]
      rw [h100]
      omega
    have hk_ub : k < 2 * 10 ^ (n + 1) := by
      have h10d : 10 ^ d = 10 * 10 ^ (2 * n) := by
        rw [show d = 2 * n + 1 by rfl, pow_succ']
      have h10np : 10 ^ (n + 1) = 10 * 10 ^ n := by rw [pow_succ']
      omega
    have hk2n : 2 * k < 10 ^ d := by
      have hpos : 1 ≤ 10 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
      have hle : 4 * 10 ^ (n + 1) < 10 ^ d := by
        have hp : 10 ^ (n + 2) ≤ 10 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ'] at hp
        linarith
      linarith
    have hqle : k ^ 2 / 10 ^ d ≤ 39 := by
      have hsq : k ^ 2 < 40 * 10 ^ d := by
        have hlt1 : k ^ 2 < (2 * 10 ^ (n + 1)) ^ 2 := Nat.pow_lt_pow_left hk_ub (by omega)
        have hpow : (2 * 10 ^ (n + 1)) ^ 2 = 4 * 10 ^ (2 * n + 2) := by
          rw [mul_pow, ← pow_mul]; ring
        have h10d1 : 10 ^ (2 * n + 2) = 10 * 10 ^ d := by
          rw [show 2 * n + 2 = d + 1 by omega, pow_succ']
        linarith
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
    have hq2k : k ^ 2 / 10 ^ d ≤ 2 * k - 1 := by
      by_cases hq0 : k ^ 2 / 10 ^ d = 0
      · omega
      · have hge : 10 ^ d ≤ k ^ 2 := by
          by_contra hc
          have hlt2 : k ^ 2 < 10 ^ d := Nat.lt_of_not_ge hc
          rw [Nat.div_eq_of_lt hlt2] at hq0
          exact hq0 rfl
        have h10_11 : 10 ^ 11 ≤ 10 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
        have hkge : 10 ^ 5 ≤ k := by
          by_contra hc
          have hlt2 : k < 10 ^ 5 := Nat.lt_of_not_ge hc
          have : k ^ 2 < (10 ^ 5) ^ 2 := Nat.pow_lt_pow_left hlt2 (by omega)
          norm_num at this
          omega
        norm_num at hkge
        omega
    have hbound : 9 * 10 ^ (d - 1) ≤ 10 ^ d - k := by
      have h10d : 10 ^ d = 10 * 10 ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      have hle : 2 * 10 ^ (n + 1) ≤ 10 ^ (d - 1) := by
        have hp : 10 ^ (n + 2) ≤ 10 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ'] at hp
        linarith
      have hk_lt_hm1 : k < 10 ^ (d - 1) := lt_of_lt_of_le hk_ub hle
      have h9 : 9 * 10 ^ (d - 1) ≤ 10 * 10 ^ (d - 1) - k :=
        Nat.le_sub_of_add_le (by linarith)
      rwa [← h10d] at h9
    have hyk : 10 ^ d - k = y := by omega
    have hgoody : good ((10 ^ d - k) ^ 2) := by
      rw [hyk]
      exact hy.2.2
    obtain ⟨hlow, hcomp⟩ := digits_of_complement_good (by omega) hk1 hk2n hbound hq2k hgoody
    exact h3 n k hn hk1 hklt hlow hcomp

end OMA.R_oeis_a379603_R1
