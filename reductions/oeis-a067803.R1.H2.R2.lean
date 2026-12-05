import OMAReductions.R_oeis_a067803_R1

/-!
Divisor-sum parity forces n+1 to be an even square or twice an even square.
The divisor sum is 1 mod 4, so n+1 also has a squared prime factor 1 mod 4.
The twice-square case excludes multiples of 3 for n.
-/

open ArithmeticFunction Finset

namespace OMA.R_oeis_a067803_R1_H2_R2

private theorem geom_dvd_even_length (p : ℕ) :
    ∀ k : ℕ, p + 1 ∣ ∑ i ∈ range (2 * k), p ^ i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, sum_range_succ, sum_range_succ, add_assoc]
    apply dvd_add ih
    rw [pow_succ, show p ^ (2 * k) + p ^ (2 * k) * p = (p + 1) * p ^ (2 * k) by ring]
    exact dvd_mul_right _ _

private theorem sigma_component_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    (∑ i ∈ range (n.factorization p + 1), p ^ i) ∣ sigma 1 n := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [mul_one]
  exact Finset.dvd_prod_of_mem _ hp

private theorem add_one_dvd_sigma {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors)
    (he : Odd (n.factorization p)) : p + 1 ∣ sigma 1 n := by
  obtain ⟨k, hk⟩ := odd_iff_exists_bit1.mp he
  apply dvd_trans _ (sigma_component_dvd hn hp)
  rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
  exact geom_dvd_even_length p (k + 1)

private theorem odd_component_even_exponent {n p : ℕ} (hn : n ≠ 0)
    (hs : Odd (sigma 1 n)) (hp : p ∈ n.primeFactors) (hpne : p ≠ 2) :
    Even (n.factorization p) := by
  by_contra he
  have hpo := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hpne)
  have hd : 2 ∣ p + 1 := by omega
  have hsig := hd.trans (add_one_dvd_sigma hn hp (Nat.not_even_iff_odd.mp he))
  have := Nat.odd_iff.mp hs
  omega

/-- If the divisor sum is odd, the input is a square or twice a square. -/
theorem odd_sigma_square_or_twice {n : ℕ} (hn : n ≠ 0) (hs : Odd (sigma 1 n)) :
    ∃ t : ℕ, n = t ^ 2 ∨ n = 2 * t ^ 2 := by
  let r := ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2)
  let t := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hf : n = r * t ^ 2 := by
    dsimp only [r, t]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    calc
      _ = n.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self hn).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [← pow_mul, ← pow_add, show n.factorization p % 2 + n.factorization p / 2 * 2 =
          n.factorization p by omega]
  have term_one (p : ℕ) (hp : p ∈ n.primeFactors) (hpne : p ≠ 2) :
      p ^ (n.factorization p % 2) = 1 := by
    rw [Nat.even_iff.mp (odd_component_even_exponent hn hs hp hpne), pow_zero]
  refine ⟨t, ?_⟩
  by_cases htwo : 2 ∈ n.primeFactors
  · have he : r = 2 ^ (n.factorization 2 % 2) := by
      dsimp only [r]
      rw [← Finset.mul_prod_erase _ _ htwo]
      have hrest : (∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p % 2)) = 1 :=
        Finset.prod_eq_one fun p hp =>
          term_one p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
      rw [hrest, mul_one]
    rcases Nat.mod_two_eq_zero_or_one (n.factorization 2) with h | h
    · exact Or.inl (by rw [hf, he, h, pow_zero, one_mul])
    · exact Or.inr (by rw [hf, he, h, pow_one])
  · have he : r = 1 := Finset.prod_eq_one fun p hp =>
      term_one p hp (fun h => htwo (h ▸ hp))
    exact Or.inl (by rw [hf, he, one_mul])

/-- For n congruent to 3 mod 4, its divisor sum is divisible by 4. -/
theorem sigma_multiple_of_four {n : ℕ} (h : n % 4 = 3) : 4 ∣ sigma 1 n := by
  have hn : n ≠ 0 := by omega
  have choice : ∃ p ∈ n.primeFactors, p % 4 = 3 ∧ Odd (n.factorization p) := by
    by_contra H
    have hfact : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self hn).symm
    have castFact : (n : ZMod 4) = ∏ p ∈ n.primeFactors, (p : ZMod 4) ^ n.factorization p := by
      simpa only [Nat.cast_prod, Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod 4)) hfact
    have hprod : (n : ZMod 4) = 1 := by
      rw [castFact]
      apply Finset.prod_eq_one
      intro p hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      have hodd : ¬ 2 ∣ p := fun hp2 => by
        have hn2 := hp2.trans hd
        omega
      have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod with hp1 | hp3
      · have hcast : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod p 4, hp1]; decide
        simp [hcast]
      · have he : Even (n.factorization p) := by
          by_contra hne
          exact H ⟨p, hp, hp3, Nat.not_even_iff_odd.mp hne⟩
        have hcast : (p : ZMod 4) = -1 := by rw [← ZMod.natCast_mod p 4, hp3]; decide
        rw [hcast]
        exact he.neg_one_pow
    rw [← ZMod.natCast_mod n 4, h] at hprod
    exact (by decide : ((3 : ℕ) : ZMod 4) ≠ 1) hprod
  obtain ⟨p, hp, hm, he⟩ := choice
  exact (by omega : 4 ∣ p + 1).trans (add_one_dvd_sigma hn hp he)

private theorem even_square_root_of_four_dvd {s : ℕ} (h : 4 ∣ s ^ 2) : Even s := by
  apply Nat.not_odd_iff_even.mp
  intro hodd
  have hm := Nat.odd_iff.mp hodd
  have hs : s % 4 = 1 ∨ s % 4 = 3 := by omega
  have hz := Nat.mod_eq_zero_of_dvd h
  rw [pow_two, Nat.mul_mod] at hz
  rcases hs with h1 | h3
  · rw [h1] at hz
    omega
  · rw [h3] at hz
    omega

private theorem even_twice_square_root_of_four_dvd {s : ℕ} (h : 4 ∣ 2 * s ^ 2) : Even s := by
  apply Nat.not_odd_iff_even.mp
  intro hodd
  have hm := Nat.odd_iff.mp hodd
  have hs : s % 4 = 1 ∨ s % 4 = 3 := by omega
  have hz := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod 2, pow_two, Nat.mul_mod s s] at hz
  rcases hs with h1 | h3
  · rw [h1] at hz
    omega
  · rw [h3] at hz
    omega

private theorem three_not_dvd_of_twice_square {n s : ℕ} (h : n + 1 = 2 * s ^ 2) : ¬ 3 ∣ n := by
  intro hd
  have hm : (n + 1) % 3 = 1 := by omega
  rw [h, Nat.mul_mod 2, pow_two, Nat.mul_mod s s] at hm
  have hlist : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by have := Nat.mod_lt s (by decide : 0 < 3); omega
  rcases hlist with h0 | h1 | h2
  · rw [h0] at hm
    omega
  · rw [h1] at hm
    omega
  · rw [h2] at hm
    omega

/-- The two square shapes forced on n+1 by the odd sigma equality. -/
theorem solution_shape {n : ℕ} (hm : n % 4 = 3)
    (heq : sigma 1 n = sigma 1 (n + 1) + n) :
    sigma 1 (n + 1) % 4 = 1 ∧
      ∃ s : ℕ, Even s ∧ (n + 1 = s ^ 2 ∨ n + 1 = 2 * s ^ 2 ∧ ¬ 3 ∣ n) := by
  have hd := sigma_multiple_of_four hm
  have hsig : sigma 1 (n + 1) % 4 = 1 := by omega
  refine ⟨hsig, ?_⟩
  have oddSigma : Odd (sigma 1 (n + 1)) := Nat.odd_iff.mpr (by omega)
  obtain ⟨s, h⟩ := odd_sigma_square_or_twice (by omega : n + 1 ≠ 0) oddSigma
  have h4 : 4 ∣ n + 1 := by omega
  rcases h with hs | hs
  · exact ⟨s, even_square_root_of_four_dvd (hs ▸ h4), Or.inl hs⟩
  · exact ⟨s, even_twice_square_root_of_four_dvd (hs ▸ h4),
      Or.inr ⟨hs, three_not_dvd_of_twice_square hs⟩⟩

private theorem neg_one_geom_mod_four (k : ℕ) :
    (∑ i ∈ range (2 * k + 1), (-1 : ZMod 4) ^ i) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, ih, add_assoc]
    have hpair : (-1 : ZMod 4) ^ (2 * k + 1) + (-1 : ZMod 4) ^ (2 * k + 1 + 1) = 0 := by
      rw [show (-1 : ZMod 4) ^ (2 * k + 1 + 1) =
        (-1 : ZMod 4) ^ (2 * k + 1) * (-1) by rw [pow_succ]]
      ring
    rw [hpair, add_zero]

private theorem two_geom_mod_four (k : ℕ) :
    (∑ i ∈ range (k + 2), (2 : ZMod 4) ^ i) = 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 2 = k + 2 + 1 by omega, sum_range_succ, ih, pow_add,
      show (2 : ZMod 4) ^ 2 = 0 by decide, mul_zero, add_zero]

/-- An even input whose divisor sum is 1 mod 4 has a squared prime factor 1 mod 4. -/
theorem prime_square_of_sigma_one {m : ℕ} (hm : m ≠ 0) (he : 2 ∣ m)
    (hmod : sigma 1 m % 4 = 1) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ p ^ 2 ∣ m := by
  have hsodd : Odd (sigma 1 m) := Nat.odd_iff.mpr (by omega)
  have htwo : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he, hm⟩
  have choice : ∃ p ∈ m.primeFactors, p % 4 = 1 := by
    by_contra! hnone
    have castSigma : (sigma 1 m : ZMod 4) =
        ∏ p ∈ m.primeFactors, ∑ i ∈ range (m.factorization p + 1), (p : ZMod 4) ^ i := by
      simpa only [Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, mul_one] using
        congrArg (fun z : ℕ => (z : ZMod 4)) (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
          (k := 1) hm)
    have rest : (∏ p ∈ m.primeFactors.erase 2,
        ∑ i ∈ range (m.factorization p + 1), (p : ZMod 4) ^ i) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      have hpMem := Finset.mem_of_mem_erase hp
      have hpne : p ≠ 2 := Finset.ne_of_mem_erase hp
      have hpOdd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hpMem).odd_of_ne_two hpne)
      have hpmod : p % 4 = 3 := by have := hnone p hpMem; omega
      have pCast : (p : ZMod 4) = -1 := by rw [← ZMod.natCast_mod p 4, hpmod]; decide
      have hEven := Nat.even_iff.mp (odd_component_even_exponent hm hsodd hpMem hpne)
      rw [pCast, show m.factorization p = 2 * (m.factorization p / 2) by omega]
      exact neg_one_geom_mod_four _
    have h2exp : 1 ≤ m.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization hm).mp he
    have two : (∑ i ∈ range (m.factorization 2 + 1), (2 : ZMod 4) ^ i) = 3 := by
      rw [show m.factorization 2 + 1 = (m.factorization 2 - 1) + 2 by omega]
      exact two_geom_mod_four _
    rw [← Finset.mul_prod_erase _ _ htwo, Nat.cast_two, two, rest, mul_one] at castSigma
    rw [← ZMod.natCast_mod (sigma 1 m) 4, hmod] at castSigma
    exact (by decide : ((1 : ℕ) : ZMod 4) ≠ 3) castSigma
  obtain ⟨p, hp, hpmod⟩ := choice
  have prime := Nat.prime_of_mem_primeFactors hp
  have hne : p ≠ 2 := by omega
  have heven := Nat.even_iff.mp (odd_component_even_exponent hm hsodd hp hne)
  have hpos := Finsupp.mem_support_iff.mp (show p ∈ m.factorization.support from hp)
  exact ⟨p, prime, hpmod, (prime.pow_dvd_iff_le_factorization hm).mpr (by omega)⟩

/-- Exclude the even-square candidates. -/
def H1 : Prop :=
  ∀ n s p : ℕ, n % 4 = 3 → Even s → n + 1 = s ^ 2 →
    p.Prime → p % 4 = 1 → p ^ 2 ∣ n + 1 → sigma 1 (n + 1) % 4 = 1 →
    11 * n + 7 ≤ 4 * sigma 1 n → sigma 1 n ≠ sigma 1 (n + 1) + n

/-- Exclude the twice-even-square candidates, where 3 cannot divide n. -/
def H2 : Prop :=
  ∀ n s p : ℕ, n % 4 = 3 → Even s → n + 1 = 2 * s ^ 2 → ¬ 3 ∣ n →
    p.Prime → p % 4 = 1 → p ^ 2 ∣ n + 1 → sigma 1 (n + 1) % 4 = 1 →
    11 * n + 7 ≤ 4 * sigma 1 n → sigma 1 n ≠ sigma 1 (n + 1) + n

theorem main : H1 → H2 → OMA.R_oeis_a067803_R1.H2 := by
  intro square twice n _ hm hlarge heq
  obtain ⟨hsig, s, heven, hs | ⟨hs, h3⟩⟩ := solution_shape hm heq
  · obtain ⟨p, hp, hpm, hd⟩ :=
      prime_square_of_sigma_one (by omega : n + 1 ≠ 0) (by omega : 2 ∣ n + 1) hsig
    exact square n s p hm heven hs hp hpm hd hsig hlarge heq
  · obtain ⟨p, hp, hpm, hd⟩ :=
      prime_square_of_sigma_one (by omega : n + 1 ≠ 0) (by omega : 2 ∣ n + 1) hsig
    exact twice n s p hm heven hs h3 hp hpm hd hsig hlarge heq

end OMA.R_oeis_a067803_R1_H2_R2
