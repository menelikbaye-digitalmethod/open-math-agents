import FormalConjectures.Wikipedia.SmithNumber

/-!
Let `m = 10 ^ n - 1` with `n = φ (3 ^ j)`, so Euler gives `m = 3 ^ j * r`. For primes `p` the
digit sum satisfies `10 ^ S p ≤ p ^ 9` (`F`: drop the last digit; the exceptional numbers, such as
`99`, are handled by allowing `x + 1` in place of `x` when `9 ∣ x`, which no prime satisfies).
Multiplying over the primes of `r` (`L`), and using `10 ^ 4 ≤ 3 ^ 9` for the factor `3 ^ j`, gives
`4 * j + Q r < 9 * n`, hence the slack `9 * n - Q m` exceeds `j`. Write it as `2 * i + 7 * b`
with `i ≤ 6`; then `10 ^ b * 2 ^ i * m` is a Smith number, since `S (2 ^ i * m) = 9 * n` (`C`).

Reused from the incumbent proof: the overall strategy (multiples `2 ^ i * 10 ^ b` of `10 ^ n - 1`,
the residue argument modulo 7, and `2 ^ i ≤ 2 ^ 6`), the abbreviations `S` and `Q`, lemma `A`
(dropping the last digit) with its proof, lemma `C` (complementary digits) with essentially its
proof, the idea of comparing `10 ^ S x` with `x ^ 9` by induction on digits, the multiplicative
passage to the prime factorization, additivity of `Q` through `perm_primeFactorsList_mul` and
`primeFactorsList_pow`, the fact that a prime is not divisible by 9, and the closing
`simp [digitSum] at *; omega`. New: the slack comes from the factor `3 ^ j` (Euler) instead of from
counting prime factors of `10 ^ 2 ^ j - 1`, the induction `F` with the correction term for
multiples of 9, and the single lemma `K` in place of the separate product and power lemmas.
-/

open SmithNumber Nat

abbrev S := digitSum 10

abbrev Q := primeFactorsDigitSum 10

lemma A (x : ℕ) : S x = S (x / 10) + x % 10 := by
  cases x <;> simp [digitSum, add_comm]

lemma C (d : ℕ) : ∀ n a c, c < 10 ^ n → a + c + 1 = 10 ^ n * (d + 1) → S a + S c = S d + 9 * n
  | 0, a, c, h, g => by simp_all [digitSum]
  | n + 1, a, c, h, g => by
    have := C d n (a / 10) (c / 10)
    rw [_root_.pow_succ', mul_assoc] at g
    rw [A a, A c]
    omega

lemma F (x : ℕ) (h : x ≠ 1) : 10 ^ S x ≤ (x + if 9 ∣ x then 1 else 0) ^ 9 := by
  by_cases x < 20
  · interval_cases x <;> simp_all [digitSum]
  have : x % 10 < 10 := by omega
  grw [A, pow_add, F (x / 10) (by omega),
    show 10 ^ (x % 10) ≤ (x % 10 + 1) ^ 9 by interval_cases x % 10 <;> simp, ← mul_pow]
  gcongr
  interval_cases _ : x % 10 <;> grind

lemma K {p x : ℕ} (e : ℕ) (hp : p.Prime) (h : x ≠ 0) : Q (p ^ e * x) = e * S p + Q x := by
  simp [Q, primeFactorsDigitSum, hp.primeFactorsList_pow,
    ((perm_primeFactorsList_mul (pow_ne_zero e hp.ne_zero) h).map _).sum_eq]

lemma L (r : ℕ) : r ≠ 0 → 10 ^ Q r ≤ r ^ 9 := by
  induction r using induction_on_primes with
  | prime_mul p a hp =>
    have := hp.eq_one_or_self_of_dvd 3
    have := F p hp.ne_one
    have := @K p a 1 hp
    rw [if_neg (by omega)] at *
    simp_all [pow_add, mul_pow, Nat.mul_le_mul]
  | _ => simp [primeFactorsDigitSum]

theorem OMA.solution : type_of% @SmithNumber.mcdaniel_infinitely_many_smith_numbers := by
  refine Set.infinite_of_forall_exists_gt fun k => ?_
  obtain ⟨r, e⟩ := (@ModEq.pow_totient 10 (3 ^ (k + 64)) (by norm_num)).symm.dvd'
  have hr : r ≠ 0 := by rintro rfl; simp [Nat.sub_eq_zero_iff_le] at e
  generalize totient _ = n at e
  have hk := @Nat.lt_pow_self (k + 64) 3
  generalize hj : k + 64 = j at *
  have hp := Nat.le_mul_of_pos_right (3 ^ j) hr.bot_lt
  have : 4 * j + Q r < 9 * n := by
    grw [← Nat.pow_lt_pow_iff_right (by simp : 1 < 10), pow_add, L r hr, pow_mul, pow_mul, show 10 ^ 4 ≤ 3 ^ 9 by simp, pow_right_comm, ← mul_pow, pow_right_comm]
    gcongr
    omega
  let D := 9 * n - 3 * j - Q r
  obtain ⟨i, b, hi, hb⟩ : ∃ i b, 2 ^ i ≤ 2 ^ 6 ∧ 3 * j + Q r + 2 * i + 7 * b = 9 * n :=
    ⟨D * 4 % 7, D * 4 / 7 * 2 - D, Nat.pow_le_pow_right (by simp) (by omega), by omega⟩
  rcases hc : 2 ^ i with _ | c
  · simp at hc
  have hN := Nat.le_mul_of_pos_right (3 ^ j) (show 0 < 5 ^ b * (2 ^ (b + i) * r) by positivity)
  refine ⟨_, ⟨by simp, ⟨by omega, not_prime_mul (by omega) (by simp; omega)⟩, ?_⟩, hN.trans_lt' (by omega)⟩
  have := C c n (2 ^ i * (3 ^ j * r)) c (by omega) (by
    rw [← e, hc]; zify [Nat.one_le_pow']; ring)
  change S _ = Q _
  rw [K _ prime_three, K _ prime_five, K _ prime_two,
    show 3 ^ j * (5 ^ b * (2 ^ (b + i) * r)) = 10 ^ b * (2 ^ i * (3 ^ j * r)) by
      rw [show 10 = 5 * 2 by rfl, mul_pow]; ring,
    S, digitSum, digits_base_pow_mul (by simp)] <;> try positivity
  simp [digitSum] at *
  omega
