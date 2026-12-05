import OMAStatements.S_oeis_a177768

/-!
# A177768: a Fermat-number covering for `2^k - 2` ones
Credit: @goncalomsdias

Write `n = 2^k - 1` with `k ≥ 3`. Every number below `2^(2^k)` with exactly `n - 1 = 2^k - 2`
ones in binary is composite (`covering` below, proved here). Its complement in `2^k` bits has
two ones, so the number is `2^(2^k) - 1 - 2^i - 2^j` with `i < j < 2^k`. Write
`j - i = 2^v · o`, with `o` odd and `v < k`. Then the Fermat number `F = 2^(2^v) + 1` divides
both `2^(j-i) + 1` and `2^(2^k) - 1`, hence divides the number. A prime would equal `F`, which has two ones.

So `A061712 (n - 1) ≥ 2^(2^k)` whenever some prime has `n - 1` ones. The conjecture then
follows from two open prime-existence statements:
* H1: some prime with exactly `2^k - 1` ones lies below `2^(2^k)`, i.e. `2^n - 1` or some
  `2^(n+1) - 1 - 2^i` is prime. Checked for `3 ≤ k ≤ 12`.
* H2: some prime has exactly `2^k - 2` ones. This is needed because `A061712` is `0` on an
  empty set.
-/

namespace OMA.R_oeis_a177768_R1

open OMA.S_oeis_a177768

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ p : ℕ, p.Prime ∧ (Nat.digits 2 p).sum = 2 ^ k - 1 ∧ p < 2 ^ (2 ^ k)

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ p : ℕ, p.Prime ∧ (Nat.digits 2 p).sum = 2 ^ k - 2


lemma bs_zero : (Nat.digits 2 0).sum = 0 := by simp

lemma bs_two_mul_add (x c : ℕ) (hc : c < 2) : (Nat.digits 2 (2 * x + c)).sum = (Nat.digits 2 x).sum + c := by
  by_cases h : 2 * x + c = 0
  · have hx : x = 0 := by omega
    have : c = 0 := by omega
    subst hx; subst this; simp
  · rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h)]
    have h1 : (2 * x + c) % 2 = c := by omega
    have h2 : (2 * x + c) / 2 = x := by omega
    rw [h1, h2, List.sum_cons]; ring

lemma bs_split (Z : ℕ) : (Nat.digits 2 Z).sum = (Nat.digits 2 (Z / 2)).sum + Z % 2 := by
  conv_lhs => rw [← Nat.div_add_mod Z 2]
  exact bs_two_mul_add _ _ (Nat.mod_lt _ (by norm_num))

lemma bs_pos : ∀ n : ℕ, 0 < n → 0 < (Nat.digits 2 n).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [bs_split]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have := ih (n / 2) (by omega) (by omega); omega
    · omega

lemma bs_compl : ∀ L p : ℕ, p < 2 ^ L → (Nat.digits 2 p).sum + (Nat.digits 2 (2 ^ L - 1 - p)).sum = L := by
  intro L
  induction L with
  | zero => intro p hp; simp at hp; subst hp; simp [bs_zero]
  | succ L ih =>
    intro p hp
    have hq : p / 2 < 2 ^ L := by rw [pow_succ] at hp; omega
    have e2 : 2 ^ (L + 1) - 1 - p = 2 * (2 ^ L - 1 - p / 2) + (1 - p % 2) := by
      rw [pow_succ]; omega
    rw [e2, bs_two_mul_add _ _ (by omega), bs_split p]
    have := ih (p / 2) hq
    omega

lemma bs_eq_one : ∀ Z : ℕ, (Nat.digits 2 Z).sum = 1 → ∃ i, Z = 2 ^ i := by
  intro Z
  induction Z using Nat.strong_induction_on with
  | _ Z ih =>
    intro hZ
    rcases Nat.eq_zero_or_pos Z with h | h
    · subst h; simp [bs_zero] at hZ
    rw [bs_split] at hZ
    rcases Nat.mod_two_eq_zero_or_one Z with hb | hb
    · obtain ⟨i, hi⟩ := ih (Z / 2) (by omega) (by omega)
      exact ⟨i + 1, by rw [pow_succ]; omega⟩
    · have h0 : Z / 2 = 0 := by
        by_contra hne
        have := bs_pos (Z / 2) (by omega); omega
      exact ⟨0, by omega⟩

lemma bs_eq_two : ∀ Z : ℕ, (Nat.digits 2 Z).sum = 2 → ∃ i j, i < j ∧ Z = 2 ^ i + 2 ^ j := by
  intro Z
  induction Z using Nat.strong_induction_on with
  | _ Z ih =>
    intro hZ
    rcases Nat.eq_zero_or_pos Z with h | h
    · subst h; simp [bs_zero] at hZ
    rw [bs_split] at hZ
    rcases Nat.mod_two_eq_zero_or_one Z with hb | hb
    · obtain ⟨i, j, hij, hi⟩ := ih (Z / 2) (by omega) (by omega)
      exact ⟨i + 1, j + 1, by omega, by rw [pow_succ, pow_succ]; omega⟩
    · obtain ⟨j, hj⟩ := bs_eq_one (Z / 2) (by omega)
      refine ⟨0, j + 1, by omega, ?_⟩
      rw [pow_succ]; simp; omega

lemma bs_two_pow (m : ℕ) : (Nat.digits 2 (2 ^ m)).sum = 1 := by
  induction m with
  | zero => simp
  | succ m ihm =>
    have : 2 ^ (m + 1) = 2 * 2 ^ m + 0 := by ring
    rw [this, bs_two_mul_add _ _ (by norm_num), ihm]

lemma bs_fermat (m : ℕ) (hm : 0 < m) : (Nat.digits 2 (2 ^ m + 1)).sum = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have : 2 ^ (m + 1) + 1 = 2 * 2 ^ m + 1 := by ring
  rw [this, bs_two_mul_add _ _ (by norm_num), bs_two_pow]

/-- Fermat-number covering: for `k ≥ 3`, no prime below `2^(2^k)` has exactly `2^k - 2` ones. -/
theorem covering (k : ℕ) (hk : 3 ≤ k) (p : ℕ) (hp : p.Prime) (hs : (Nat.digits 2 p).sum = 2 ^ k - 2) :
    2 ^ (2 ^ k) ≤ p := by
  by_contra hlt
  push Not at hlt
  have hc := bs_compl (2 ^ k) p hlt
  have h2k : 8 ≤ 2 ^ k := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  obtain ⟨i, j, hij, hZ⟩ := bs_eq_two (2 ^ (2 ^ k) - 1 - p) (by omega)
  -- j < 2^k
  have hZle : 2 ^ i + 2 ^ j < 2 ^ (2 ^ k) := by
    have := Nat.one_le_two_pow (n := 2 ^ k); rw [← hZ]; omega
  have hjlt : j < 2 ^ k := by
    by_contra hj
    push Not at hj
    have : 2 ^ (2 ^ k) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    exact absurd (lt_of_le_of_lt (le_trans this (Nat.le_add_left _ _)) hZle) (lt_irrefl _)
  set d := j - i with hd
  have hd0 : d ≠ 0 := by omega
  obtain ⟨v, o, ho, hdo⟩ := Nat.exists_eq_two_pow_mul_odd hd0
  have hvk : v < k := by
    have h1 : 2 ^ v ≤ d := by
      rw [hdo]; exact Nat.le_mul_of_pos_right _ ho.pos
    have h2 : 2 ^ v < 2 ^ k := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
  set F := 2 ^ (2 ^ v) + 1 with hF
  -- F ∣ 2^d + 1
  have hFd : F ∣ 2 ^ d + 1 := by
    have : 2 ^ d + 1 = (2 ^ (2 ^ v)) ^ o + 1 ^ o := by
      rw [one_pow, ← pow_mul, hdo]
    rw [this]
    exact Odd.nat_add_dvd_pow_add_pow _ _ ho
  -- F ∣ 2^(2^k) - 1
  have hFk : F ∣ 2 ^ (2 ^ k) - 1 := by
    have h1 : F ∣ 2 ^ (2 ^ (v + 1)) - 1 := by
      have : 2 ^ (2 ^ (v + 1)) - 1 = (2 ^ 2 ^ v + 1) * (2 ^ 2 ^ v - 1) := by
        have h3 : 2 ^ 2 ^ (v + 1) = 2 ^ 2 ^ v * 2 ^ 2 ^ v := by rw [pow_succ, pow_mul, sq]
        rw [h3]; simpa using Nat.mul_self_sub_mul_self_eq (2 ^ 2 ^ v) 1
      rw [this]; exact dvd_mul_right _ _
    exact dvd_trans h1 (Nat.pow_sub_one_dvd_pow_sub_one 2 (pow_dvd_pow 2 (show v + 1 ≤ k by omega)))
  have hsum : p + 2 ^ i * (2 ^ d + 1) = 2 ^ (2 ^ k) - 1 := by
    have : 2 ^ i * (2 ^ d + 1) = 2 ^ j + 2 ^ i := by
      rw [mul_add, ← pow_add, mul_one]; congr 2; omega
    rw [this]; omega
  have hFp : F ∣ p := by
    have h := hFk
    rw [← hsum] at h
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right hFd (2 ^ i))).mp h
  rcases (Nat.dvd_prime hp).mp hFp with h1 | h1
  · have : 2 ≤ 2 ^ (2 ^ v) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 ^ v) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    omega
  · have := bs_fermat (2 ^ v) (by positivity)
    rw [← hF, h1, hs] at this
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a177768.main := by
  intro h1 h2 k hk
  have h2k : 8 ≤ 2 ^ k := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  refine ⟨by omega, ?_⟩
  obtain ⟨p, hp, hps, hplt⟩ := h1 k hk
  obtain ⟨q, hq, hqs⟩ := h2 k hk
  have hle : A061712 (2 ^ k - 1) ≤ p := Nat.sInf_le ⟨hp, hps⟩
  have hne : ({p : ℕ | p.Prime ∧ (Nat.digits 2 p).sum = 2 ^ k - 1 - 1} : Set ℕ).Nonempty :=
    ⟨q, hq, by rw [hqs]; omega⟩
  obtain ⟨hmp, hms⟩ := Nat.sInf_mem hne
  have hmp' : (A061712 (2 ^ k - 1 - 1)).Prime := hmp
  have hms' : (Nat.digits 2 (A061712 (2 ^ k - 1 - 1))).sum = 2 ^ k - 2 := by
    unfold A061712; rw [hms]; omega
  have hcov : 2 ^ (2 ^ k) ≤ A061712 (2 ^ k - 1 - 1) := covering k hk _ hmp' hms'
  show A061712 (2 ^ k - 1) < A061712 (2 ^ k - 1 - 1)
  omega

end OMA.R_oeis_a177768_R1
