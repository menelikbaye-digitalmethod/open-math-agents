import OMAStatements.S_mse_3897185

-- Credit: @Venkat-RJ
-- Source: https://math.stackexchange.com/questions/3897185
-- Eric Snyder also observed squares of centered hexagonal numbers.
-- The binomial expansion below proves the square divisibility for all k.
-- Eric Snyder observed the factor 2n - 1 and suggested that it
-- characterizes primes in two residue classes. The prime implication is
-- exact; 561 gives a counterexample to the converse. Both residual problems
-- remain open.

namespace OMA.R_mse_3897185_R2

/-- When 2n - 1 is prime, the two residue classes not settled by that divisor. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 3 ≠ 2 → (2 * n - 1).Prime → (n % 4 = 0 ∨ n % 4 = 3) →
    ¬ Nat.Prime ((n - 1) ^ n + n)

/-- When 2n - 1 is composite, a prime divisor q of it rules out n whenever
the multiplicative order of -2 modulo q divides n - 1. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 3 ≠ 2 → ¬ (2 * n - 1).Prime →
    (∀ q : ℕ, q.Prime → q ∣ 2 * n - 1 → ¬ orderOf (-2 : ZMod q) ∣ n - 1) →
    ¬ Nat.Prime ((n - 1) ^ n + n)

lemma binomial_linear (t : ℤ) (m : ℕ) :
    ∃ z : ℤ, (1 + t) ^ m = 1 + m * t + t ^ 2 * z := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨m + z * (1 + t), ?_⟩
    rw [pow_succ, hz]
    push_cast
    ring

/-- The square - divisibility pattern Eric Snyder checked through k = 500000
holds for every k, with the additional factor 3. -/
theorem hexagonal_square (k : ℕ) :
    3 * (3 * k ^ 2 + 3 * k + 1) ^ 2 ∣ (3 * k + 1) ^ (3 * k + 2) + (3 * k + 2) := by
  let c : ℤ := 3 * k ^ 2 + 3 * k + 1
  let a : ℤ := 3 * k + 1
  have hc : a ^ 3 = 1 + 9 * k * c := by dsimp [a, c]; ring
  obtain ⟨z, hz⟩ := binomial_linear (9 * k * c) k
  have hd : 3 * c ^ 2 ∣ a ^ (3 * k + 2) + (3 * (k : ℤ) + 2) := by
    refine ⟨9 * (k : ℤ) ^ 2 - 3 * k + 1 + 27 * k ^ 2 * a ^ 2 * z, ?_⟩
    rw [pow_add, pow_mul, hc, hz]
    dsimp [a, c]
    ring
  dsimp [a, c] at hd
  exact_mod_cast hd

/-- For every divisor d of 2n - 1, n - 1 and -2 are mutual inverses modulo d. -/
lemma factor_iff (n d : ℕ) (hn : 1 ≤ n) (hd : d ∣ 2 * n - 1) :
    d ∣ (n - 1) ^ n + n ↔ (-2 : ZMod d) ^ (n - 1) = 1 := by
  have hz : ((2 * n - 1 : ℕ) : ZMod d) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod d) d _).2 hd
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)] at hz
  push_cast at hz
  let a : ZMod d := n - 1
  have ha : a * (-2) = 1 := by dsimp [a]; linear_combination -hz
  have han : a + n = 0 := by dsimp [a]; linear_combination hz
  have hpow : a ^ (n - 1) * (-2) ^ (n - 1) = 1 := by rw [← mul_pow, ha, one_pow]
  rw [← CharP.cast_eq_zero_iff (ZMod d) d, Nat.cast_add, Nat.cast_pow,
    Nat.cast_sub hn, Nat.cast_one]
  change a ^ n + n = 0 ↔ _
  have hsplit : a ^ n = a ^ (n - 1) * a := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]
  rw [hsplit]
  constructor
  · intro h
    have hone : a ^ (n - 1) = 1 := by
      calc a ^ (n - 1) = (a ^ (n - 1) * a) * (-2) := by rw [mul_assoc, ha, mul_one]
           _ = a * (-2) := by congr 1; linear_combination h - han
           _ = 1 := ha
    simpa [hone] using hpow
  · intro h
    have hone : a ^ (n - 1) = 1 := by simpa [h] using hpow
    simpa [hone] using han

/-- Euler's criterion and the supplementary law for -2 give exactly the
two classes suggested in the original question when 2n - 1 is prime. -/
lemma prime_factor_iff (n : ℕ) (hn : 4 ≤ n) (hp : (2 * n - 1).Prime) :
    2 * n - 1 ∣ (n - 1) ^ n + n ↔ n % 4 = 1 ∨ n % 4 = 2 := by
  let p := 2 * n - 1
  have : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by dsimp [p]; omega
  have hodd : p % 2 ≠ 0 := by dsimp [p]; omega
  have hhalf : p / 2 = n - 1 := by dsimp [p]; omega
  have euler := legendreSym.eq_pow p (-2)
  rw [hhalf, legendreSym.at_neg_two h2, ZMod.χ₈'_nat_eq_if_mod_eight, if_neg hodd] at euler
  push_cast at euler
  rw [factor_iff n p (by omega) (dvd_refl _)]
  by_cases h : p % 8 = 1 ∨ p % 8 = 3
  · rw [if_pos h] at euler
    have hr : n % 4 = 1 ∨ n % 4 = 2 := by dsimp [p] at h; omega
    exact ⟨fun _ => hr, fun _ => by simpa using euler.symm⟩
  · rw [if_neg h] at euler
    have hr : ¬(n % 4 = 1 ∨ n % 4 = 2) := by dsimp [p] at h; omega
    have hne : (-1 : ZMod p) ≠ 1 := by
      intro he
      have hh : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -he
      have hd := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 hh
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    constructor
    · intro hv
      exact (hne (by simpa [hv] using euler)).elim
    · exact fun hv => (hr hv).elim

/-- The converse proposed for n congruent to 1 or 2 modulo 4 fails even for the whole divisor. -/
theorem composite_example :
    281 % 4 = 1 ∧ ¬ Nat.Prime (2 * 281 - 1) ∧
      2 * 281 - 1 ∣ (281 - 1) ^ 281 + 281 := by decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_mse_3897185.main := by
  intro h1 h2 n hn
  have hb : (n - 1) ^ 1 < (n - 1) ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
  simp only [pow_one] at hb
  have kill (q : ℕ) (hq : q.Prime) (hd : q ∣ 2 * n - 1) (hf : q ∣ (n - 1) ^ n + n) :
      ¬ Nat.Prime ((n - 1) ^ n + n) := by
    have := Nat.le_of_dvd (by omega : 0 < 2 * n - 1) hd
    exact Nat.not_prime_of_dvd_of_lt hf hq.two_le (by omega)
  by_cases h3 : n % 3 = 2
  · let k := n / 3
    have he : n = 3 * k + 2 := by dsimp [k]; omega
    have hdiv : 3 ∣ (n - 1) ^ n + n := by
      rw [he, show 3 * k + 2 - 1 = 3 * k + 1 by omega]
      exact (dvd_mul_right 3 _).trans (hexagonal_square k)
    exact Nat.not_prime_of_dvd_of_lt hdiv (by decide) (by omega)
  by_cases hp : (2 * n - 1).Prime
  · by_cases h : n % 4 = 1 ∨ n % 4 = 2
    · exact kill _ hp (dvd_refl _) ((prime_factor_iff n hn hp).2 h)
    · exact h1 n hn h3 hp (by omega)
  · by_cases h : ∃ q : ℕ, q.Prime ∧ q ∣ 2 * n - 1 ∧ orderOf (-2 : ZMod q) ∣ n - 1
    · obtain ⟨q, hq, hd, ho⟩ := h
      exact kill q hq hd ((factor_iff n q (by omega) hd).2 (orderOf_dvd_iff_pow_eq_one.mp ho))
    · exact h2 n hn h3 hp (by simpa only [not_exists, not_and] using h)

end OMA.R_mse_3897185_R2
