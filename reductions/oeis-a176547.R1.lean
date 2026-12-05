import OMAStatements.S_oeis_a176547

-- Reduction oeis-a176547.R1 of A176547: Numbers n such that 2*n^2 + 6*n + 1 is prime.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a176547_R1

private theorem exponent_constraints {n p : ℕ}
    (hp : p = 2 * n ^ 2 + 6 * n + 1) (hprime : p.Prime) :
    6 ≤ p ∧ p % 36 = 1 ∧ IsSquare (2 * p + 7) := by
  have hn : 1 ≤ n := by
    by_contra h
    have hz : n = 0 := by omega
    have hone : p = 1 := by simp [hp, hz]
    exact Nat.not_prime_one (hone ▸ hprime)
  have hp6 : 6 ≤ p := by omega
  have h3 : 3 ∣ n := by
    by_contra h
    have hr : n % 3 = 1 ∨ n % 3 = 2 := by omega
    have hdvd : 3 ∣ p := by
      rw [hp]
      rcases hr with hr | hr
      · have he : n = 3 * (n / 3) + 1 := by omega
        rw [he]
        ring_nf
        omega
      · have he : n = 3 * (n / 3) + 2 := by omega
        rw [he]
        ring_nf
        omega
    rcases hprime.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
  obtain ⟨k, rfl⟩ := h3
  obtain ⟨m, hm⟩ := (Nat.even_mul_succ_self k).two_dvd
  have h36 : p = 36 * m + 1 := by nlinarith [hp, hm]
  refine ⟨hp6, by omega, 2 * (3 * k) + 3, ?_⟩
  rw [hp]
  ring

private theorem not_square_between {m k : ℕ}
    (hlo : k * k < m) (hhi : m < (k + 1) * (k + 1)) : ¬ IsSquare m := by
  rintro ⟨x, hx⟩
  by_cases h : x ≤ k
  · have hxx := Nat.mul_le_mul h h
    omega
  · have hxx : (k + 1) * (k + 1) ≤ x * x := Nat.mul_le_mul (by omega) (by omega)
    omega

private theorem small_exponents_excluded {p : ℕ}
    (h : p = 44497 ∨ p = 132049 ∨ p = 13466917 ∨ p = 42643801) :
    ¬ IsSquare (2 * p + 7) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact not_square_between (k := 298) (by norm_num) (by norm_num)
  · exact not_square_between (k := 513) (by norm_num) (by norm_num)
  · exact not_square_between (k := 5189) (by norm_num) (by norm_num)
  · exact not_square_between (k := 9235) (by norm_num) (by norm_num)

private theorem six_mul_add_two_lt_pow {p : ℕ} (hp : 6 ≤ p) : 6 * p + 2 < 2 ^ p := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    rw [pow_succ]
    omega

/-- When 2 is both a square and a cube modulo the prime 6p + 1, this prime is a divisor. -/
private theorem six_mul_add_one_dvd_mersenne {p : ℕ} (hp : 6 ≤ p) (hm : p % 36 = 1)
    (hq : (6 * p + 1).Prime) (hc : ∃ u : ZMod (6 * p + 1), u ^ 3 = 2) :
    ¬ (mersenne p).Prime := by
  let q := 6 * p + 1
  have : Fact q.Prime := ⟨hq⟩
  have hq7 : q % 8 = 7 := by dsimp [q]; omega
  have hq2 : q ≠ 2 := by dsimp [q]; omega
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)
    dsimp [q] at hdvd
    have := Nat.le_of_dvd (by norm_num : 0 < 2) hdvd
    omega
  have hsq : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff hq2).2 (Or.inr hq7)
  have hthree := (ZMod.euler_criterion q htwo).mp hsq
  rw [show q / 2 = p * 3 by dsimp [q]; omega, pow_mul] at hthree
  obtain ⟨u, hu⟩ := hc
  change u ^ 3 = (2 : ZMod q) at hu
  have hu0 : u ≠ 0 := by
    intro h
    exact htwo (by simpa [h] using hu.symm)
  have htwoPow : ((2 : ZMod q) ^ p) ^ 2 = 1 := by
    rw [← pow_mul, ← hu, ← pow_mul, show 3 * (p * 2) = q - 1 by dsimp [q]; omega]
    exact ZMod.pow_card_sub_one_eq_one hu0
  have hpPow : (2 : ZMod q) ^ p = 1 := calc
    (2 : ZMod q) ^ p = ((2 : ZMod q) ^ p) ^ 3 := by
      rw [show 3 = 2 + 1 by rfl, pow_succ, htwoPow, one_mul]
    _ = 1 := hthree
  have hdvd : q ∣ mersenne p := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [mersenne, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, hpPow, sub_self]
  have hlt := six_mul_add_two_lt_pow hp
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd q hdvd with h | h <;> simp only [q, mersenne] at h <;> omega

/-- Gauss's cubic-residue criterion for 2, specialized to primes of the form 6p + 1.
See Ireland and Rosen, A Classical Introduction to Modern Number Theory, Ch. 9. -/
def H1 : Prop :=
  ∀ p a b : ℕ, (6 * p + 1).Prime → 6 * p + 1 = a ^ 2 + 27 * b ^ 2 →
    ∃ u : ZMod (6 * p + 1), u ^ 3 = 2

/-- The part of the GIMPS verified Mersenne prime table with exponent 1 modulo 36.
Source: https://www.mersenne.org/primes/ -/
def H2 : Prop :=
  ∀ p : ℕ, p ≤ 77232917 → p % 36 = 1 → (mersenne p).Prime →
    p = 44497 ∨ p = 132049 ∨ p = 13466917 ∨ p = 42643801

/-- The open case beyond the verified range, with the cubic-residue divisor cases removed.
The test is the Lucas–Lehmer recurrence modulo the Mersenne number. -/
def H3 : Prop :=
  ∀ p : ℕ, 77232917 < p → p.Prime → p % 36 = 1 → IsSquare (2 * p + 7) →
    ¬ ((6 * p + 1).Prime ∧ ∃ a b : ℕ, 6 * p + 1 = a ^ 2 + 27 * b ^ 2) →
    ¬ LucasLehmerTest p

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a176547.main := by
  intro cubic table tail n p hp hpPrime hMersenne
  change (mersenne p).Prime at hMersenne
  obtain ⟨hp6, hmod, hsquare⟩ := exponent_constraints hp hpPrime
  by_cases hbound : p ≤ 77232917
  · exact small_exponents_excluded (table p hbound hmod hMersenne) hsquare
  · by_cases hfactor : (6 * p + 1).Prime ∧ ∃ a b : ℕ, 6 * p + 1 = a ^ 2 + 27 * b ^ 2
    · obtain ⟨hq, a, b, hab⟩ := hfactor
      exact six_mul_add_one_dvd_mersenne hp6 hmod hq (cubic p a b hq hab) hMersenne
    · exact tail p (by omega) hpPrime hmod hsquare hfactor
        (lucas_lehmer_necessity p (by omega) hMersenne)

end OMA.R_oeis_a176547_R1
