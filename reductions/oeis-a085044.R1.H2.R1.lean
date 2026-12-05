import OMAReductions.R_oeis_a085044_R1

-- Reduction oeis-a085044.R1.H2.R1 of step H2 of oeis-a085044.R1 (A085044, n = 4 mod 8, 3 | n).
-- Credit: @rhgndf

/-!
Write `τ` for the number of divisors and `n = 4 m` with `m` odd. If `τ 4 + τ c = τ (4 + c)` and
`m` is coprime to `c` and to `4 + c`, then `k = c m` works for `n` (the `lift` lemma of the parent
reduction). Three seeds `c` are used; none of them involves the prime `3`, so the exponent of `3`
in `n` plays no role:

* `c = 256 = 2^8`, `4 + c = 260 = 2^2 * 5 * 13` (`3 + 9 = 12`): `k = 64 n` if `5 ∤ n`, `13 ∤ n`;
* `c = 196 = 2^2 * 7^2`, `4 + c = 200 = 2^3 * 5^2` (`3 + 9 = 12`): `k = 49 n` if `5 ∤ n`, `7 ∤ n`;
* `c = 6724 = 2^2 * 41^2`, `4 + c = 6728 = 2^3 * 29^2` (`3 + 9 = 12`): `k = 1681 n` if `29 ∤ n`,
  `41 ∤ n`.

The last two come from the Pell equation `p^2 + 1 = 2 q^2` with `p`, `q` prime (`(7, 5)` and
`(41, 29)`). What is left is `n` divisible by `5` or by `7 * 13`, and also by `29` or by `41`:
the four hypotheses below.
-/

namespace OMA.R_oeis_a085044_R1_H2_R1

/-- `n ≡ 4 (mod 8)` divisible by `3`, `5` and `29`. -/
def H1 : Prop := ∀ n : ℕ, n % 8 = 4 → 3 ∣ n → 5 ∣ n → 29 ∣ n →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

/-- `n ≡ 4 (mod 8)` divisible by `3`, `5` and `41`. -/
def H2 : Prop := ∀ n : ℕ, n % 8 = 4 → 3 ∣ n → 5 ∣ n → 41 ∣ n →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

/-- `n ≡ 4 (mod 8)` divisible by `3`, `7`, `13` and `29`. -/
def H3 : Prop := ∀ n : ℕ, n % 8 = 4 → 3 ∣ n → 7 ∣ n → 13 ∣ n → 29 ∣ n →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

/-- `n ≡ 4 (mod 8)` divisible by `3`, `7`, `13` and `41`. -/
def H4 : Prop := ∀ n : ℕ, n % 8 = 4 → 3 ∣ n → 7 ∣ n → 13 ∣ n → 41 ∣ n →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

/-- `τ (p ^ k) = k + 1`. -/
lemma tpp (p k : ℕ) (hp : p.Prime) : (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp]
  simp

/-- `τ (p ^ a * q ^ b) = (a + 1) (b + 1)` for distinct primes `p`, `q`. -/
lemma tpq (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p ^ a * q ^ b).divisors.card = (a + 1) * (b + 1) := by
  rw [Nat.Coprime.card_divisors_mul (Nat.Coprime.pow a b ((Nat.coprime_primes hp hq).2 hpq)),
    tpp p a hp, tpp q b hq]

lemma p7 : Nat.Prime 7 := by norm_num
lemma p13 : Nat.Prime 13 := by norm_num
lemma p29 : Nat.Prime 29 := by norm_num
lemma p41 : Nat.Prime 41 := by norm_num

lemma tau4 : (4 : ℕ).divisors.card = 3 := tpp 2 2 Nat.prime_two

lemma tau256 : (256 : ℕ).divisors.card = 9 := tpp 2 8 Nat.prime_two

lemma tau260 : (260 : ℕ).divisors.card = 12 := by
  have h : Nat.Coprime (2 ^ 2) (5 ^ 1 * 13 ^ 1) := by norm_num
  have e : (260 : ℕ) = 2 ^ 2 * (5 ^ 1 * 13 ^ 1) := by norm_num
  rw [e, Nat.Coprime.card_divisors_mul h, tpp 2 2 Nat.prime_two,
    tpq 5 13 1 1 Nat.prime_five p13 (by norm_num)]

lemma tau196 : (196 : ℕ).divisors.card = 9 := tpq 2 7 2 2 Nat.prime_two p7 (by norm_num)

lemma tau200 : (200 : ℕ).divisors.card = 12 :=
  tpq 2 5 3 2 Nat.prime_two Nat.prime_five (by norm_num)

lemma tau6724 : (6724 : ℕ).divisors.card = 9 := tpq 2 41 2 2 Nat.prime_two p41 (by norm_num)

lemma tau6728 : (6728 : ℕ).divisors.card = 12 := tpq 2 29 3 2 Nat.prime_two p29 (by norm_num)

/-- The lift from the seed `(4, c)`, with `s = 4 + c`. -/
lemma lift4 (c s m : ℕ) (hc0 : c ≠ 0) (hs : 4 + c = s) (h4 : Nat.Coprime 4 m)
    (hc : Nat.Coprime c m) (hsm : Nat.Coprime s m) (h : 3 + c.divisors.card = s.divisors.card) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 * m).divisors.card + k.divisors.card = (4 * m + k).divisors.card := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at h4
  refine ⟨c * m, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hc0 hm), ?_⟩
  rw [← add_mul, hs, Nat.Coprime.card_divisors_mul h4, Nat.Coprime.card_divisors_mul hc,
    Nat.Coprime.card_divisors_mul hsm, ← add_mul, tau4, h]

/-- Seed `c = 256`: `k = 64 n` when `n` is prime to `5 * 13`. -/
lemma caseA (m : ℕ) (h2 : Nat.Coprime 2 m) (h5 : Nat.Coprime 5 m) (h13 : Nat.Coprime 13 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 * m).divisors.card + k.divisors.card = (4 * m + k).divisors.card := by
  have c4 : Nat.Coprime (2 ^ 2) m := Nat.Coprime.pow_left 2 h2
  have c256 : Nat.Coprime (2 ^ 8) m := Nat.Coprime.pow_left 8 h2
  have c260 : Nat.Coprime (2 ^ 2 * (5 * 13)) m :=
    Nat.Coprime.mul_left c4 (Nat.Coprime.mul_left h5 h13)
  have e4 : (2 : ℕ) ^ 2 = 4 := by norm_num
  have e256 : (2 : ℕ) ^ 8 = 256 := by norm_num
  have e260 : (2 : ℕ) ^ 2 * (5 * 13) = 260 := by norm_num
  rw [e4] at c4
  rw [e256] at c256
  rw [e260] at c260
  exact lift4 256 260 m (by norm_num) (by norm_num) c4 c256 c260 (by rw [tau256, tau260])

/-- Seed `c = 196`: `k = 49 n` when `n` is prime to `5 * 7`. -/
lemma caseB (m : ℕ) (h2 : Nat.Coprime 2 m) (h5 : Nat.Coprime 5 m) (h7 : Nat.Coprime 7 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 * m).divisors.card + k.divisors.card = (4 * m + k).divisors.card := by
  have c4 : Nat.Coprime (2 ^ 2) m := Nat.Coprime.pow_left 2 h2
  have c196 : Nat.Coprime (2 ^ 2 * 7 ^ 2) m :=
    Nat.Coprime.mul_left c4 (Nat.Coprime.pow_left 2 h7)
  have c200 : Nat.Coprime (2 ^ 3 * 5 ^ 2) m :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left 3 h2) (Nat.Coprime.pow_left 2 h5)
  have e4 : (2 : ℕ) ^ 2 = 4 := by norm_num
  have e196 : (2 : ℕ) ^ 2 * 7 ^ 2 = 196 := by norm_num
  have e200 : (2 : ℕ) ^ 3 * 5 ^ 2 = 200 := by norm_num
  rw [e196] at c196
  rw [e200] at c200
  rw [e4] at c4
  exact lift4 196 200 m (by norm_num) (by norm_num) c4 c196 c200 (by rw [tau196, tau200])

/-- Seed `c = 6724`: `k = 1681 n` when `n` is prime to `29 * 41`. -/
lemma caseC (m : ℕ) (h2 : Nat.Coprime 2 m) (h29 : Nat.Coprime 29 m) (h41 : Nat.Coprime 41 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 * m).divisors.card + k.divisors.card = (4 * m + k).divisors.card := by
  have c4 : Nat.Coprime (2 ^ 2) m := Nat.Coprime.pow_left 2 h2
  have c6724 : Nat.Coprime (2 ^ 2 * 41 ^ 2) m :=
    Nat.Coprime.mul_left c4 (Nat.Coprime.pow_left 2 h41)
  have c6728 : Nat.Coprime (2 ^ 3 * 29 ^ 2) m :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left 3 h2) (Nat.Coprime.pow_left 2 h29)
  have e4 : (2 : ℕ) ^ 2 = 4 := by norm_num
  have e6724 : (2 : ℕ) ^ 2 * 41 ^ 2 = 6724 := by norm_num
  have e6728 : (2 : ℕ) ^ 3 * 29 ^ 2 = 6728 := by norm_num
  rw [e6724] at c6724
  rw [e6728] at c6728
  rw [e4] at c4
  exact lift4 6724 6728 m (by norm_num) (by norm_num) c4 c6724 c6728 (by rw [tau6724, tau6728])

/-- A prime not dividing `4 m` is coprime to `m`. -/
lemma cop4 (p m : ℕ) (hp : p.Prime) (h : ¬ p ∣ 4 * m) : Nat.Coprime p m :=
  (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h' => h (Dvd.dvd.mul_left h' 4))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085044_R1.H2 := by
  intro h1 h2 h3 h4 n hn h3n
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
  have c2 : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
  by_cases d5 : 5 ∣ 4 * m
  · by_cases d29 : 29 ∣ 4 * m
    · exact h1 (4 * m) hn h3n d5 d29
    · by_cases d41 : 41 ∣ 4 * m
      · exact h2 (4 * m) hn h3n d5 d41
      · exact caseC m c2 (cop4 29 m p29 d29) (cop4 41 m p41 d41)
  · by_cases d13 : 13 ∣ 4 * m
    · by_cases d7 : 7 ∣ 4 * m
      · by_cases d29 : 29 ∣ 4 * m
        · exact h3 (4 * m) hn h3n d7 d13 d29
        · by_cases d41 : 41 ∣ 4 * m
          · exact h4 (4 * m) hn h3n d7 d13 d41
          · exact caseC m c2 (cop4 29 m p29 d29) (cop4 41 m p41 d41)
      · exact caseB m c2 (cop4 5 m Nat.prime_five d5) (cop4 7 m p7 d7)
    · exact caseA m c2 (cop4 5 m Nat.prime_five d5) (cop4 13 m p13 d13)

end OMA.R_oeis_a085044_R1_H2_R1
