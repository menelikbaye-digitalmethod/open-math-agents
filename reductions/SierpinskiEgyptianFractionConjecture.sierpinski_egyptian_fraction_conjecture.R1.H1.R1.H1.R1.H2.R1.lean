import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H1_R1_H1_R1

/-!
For primes satisfying `H2` of `R1.H1.R1.H1.R1`, the existing primality and divisor
hypotheses force `p ≡ 1 (mod 7)` (hence `p ≡ 1 (mod 1260)`). Taking the first
denominator `a = (p + 14) / 5 = 3 * ((p + 14) / 15)` leaves remainder `14 / (p * a)`,
whose two-unit-fraction criterion eliminates every prime for which `(p + 14) / 15`
has a divisor not congruent to `1 (mod 7)`.
-/

open SierpinskiEgyptianFractionConjecture

namespace OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H1_R1_H1_R1_H2_R1

section Helpers

private theorem p_mod_seven_eq_one {p : ℕ} (hp : p.Prime) (h180 : p % 180 = 1)
    (hlarge : 18001 < p) (h4 : ((p + 4) / 5).Prime)
    (hsq : ∀ d : ℕ, d ∣ p ^ 2 + 5 → d % 5 ≠ 4)
    (h1 : ∀ d : ℕ, d ∣ p + 1 → d % 5 ≠ 4)
    (h6 : ((p + 5) / 6).Prime)
    (h9 : ∀ r : ℕ, r ∣ (p + 9) / 10 → r % 9 = 1) :
    p % 7 = 1 := by
  have hlt : p % 7 < 7 := Nat.mod_lt p (by decide)
  interval_cases h : p % 7
  · exfalso
    have h7p : 7 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr h
    have heq : 7 = p := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h7p
    omega
  · rfl
  · exfalso
    have hmul : 6 * ((p + 5) / 6) = p + 5 := by omega
    have h7dvd : 7 ∣ 6 * ((p + 5) / 6) := by
      rw [hmul]
      exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have h7q : 7 ∣ (p + 5) / 6 :=
      (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 7 6) h7dvd)
    have heq : 7 = (p + 5) / 6 := (Nat.prime_dvd_prime_iff_eq (by decide) h6).mp h7q
    omega
  · exfalso
    have hmul : 5 * ((p + 4) / 5) = p + 4 := by omega
    have h7dvd : 7 ∣ 5 * ((p + 4) / 5) := by
      rw [hmul]
      exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have h7q : 7 ∣ (p + 4) / 5 :=
      (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 7 5) h7dvd)
    have heq : 7 = (p + 4) / 5 := (Nat.prime_dvd_prime_iff_eq (by decide) h4).mp h7q
    omega
  · exfalso
    have h14 : 14 ∣ p ^ 2 + 5 := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      have h2 : (p ^ 2 + 5) % 2 = 0 := by
        rw [Nat.add_mod, pow_two, Nat.mul_mod]
        have : p % 2 = 1 := by omega
        rw [this]
      have h7 : (p ^ 2 + 5) % 7 = 0 := by
        rw [Nat.add_mod, pow_two, Nat.mul_mod, h]
      omega
    exact hsq 14 h14 (by decide)
  · exfalso
    have hmul : 10 * ((p + 9) / 10) = p + 9 := by omega
    have h7dvd : 7 ∣ 10 * ((p + 9) / 10) := by
      rw [hmul]
      exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have h7q : 7 ∣ (p + 9) / 10 :=
      (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 7 10) h7dvd)
    have := h9 7 h7q
    omega
  · exfalso
    have h14 : 14 ∣ p + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    exact h1 14 h14 (by decide)

private theorem odd_of_dvd_odd {d m : ℕ} (hd : d ∣ m) (hm : m % 2 = 1) : d % 2 = 1 := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_mod] at hm
  have hlt : d % 2 < 2 := Nat.mod_lt d (by decide)
  interval_cases h : d % 2
  · simp at hm
  · rfl

private theorem residue_eleven_divisor {n r : ℕ} (hr : 3 * r ∣ n)
    (hn2 : n % 2 = 1) (hr7 : r % 7 ≠ 0) (hr71 : r % 7 ≠ 1) :
    ∃ d : ℕ, d ∣ n ^ 2 ∧ d % 14 = 11 := by
  have hn2sq : n ^ 2 % 2 = 1 := by
    rw [pow_two, Nat.mul_mod, hn2]
  have hd3sq : (3 * r) ^ 2 ∣ n ^ 2 := pow_dvd_pow_of_dvd hr 2
  have hdsq : r ^ 2 ∣ n ^ 2 := dvd_trans ⟨9, by ring⟩ hd3sq
  have hd3 : 3 * r ∣ n ^ 2 := dvd_trans hr (dvd_pow_self n (by decide))
  have hdr : r ∣ n ^ 2 := dvd_trans (dvd_mul_left r 3) hd3
  have hpow : r ^ 2 % 7 = ((r % 7) ^ 2) % 7 := by
    rw [pow_two, pow_two, Nat.mul_mod r r]
  have hlt : r % 7 < 7 := Nat.mod_lt r (by decide)
  interval_cases h : r % 7
  · contradiction
  · contradiction
  · refine ⟨r ^ 2, hdsq, ?_⟩
    have h2 : r ^ 2 % 2 = 1 := odd_of_dvd_odd hdsq hn2sq
    have h7 : r ^ 2 % 7 = 4 := by rw [hpow]; decide
    omega
  · refine ⟨(3 * r) ^ 2, hd3sq, ?_⟩
    have h2 : (3 * r) ^ 2 % 2 = 1 := odd_of_dvd_odd hd3sq hn2sq
    have h7 : (3 * r) ^ 2 % 7 = 4 := by
      rw [mul_pow, Nat.mul_mod, hpow]; decide
    omega
  · refine ⟨r, hdr, ?_⟩
    have h2 : r % 2 = 1 := odd_of_dvd_odd hdr hn2sq
    omega
  · refine ⟨r ^ 2, hdsq, ?_⟩
    have h2 : r ^ 2 % 2 = 1 := odd_of_dvd_odd hdsq hn2sq
    have h7 : r ^ 2 % 7 = 4 := by rw [hpow]; decide
    omega
  · refine ⟨3 * r, hd3, ?_⟩
    have h2 : (3 * r) % 2 = 1 := odd_of_dvd_odd hd3 hn2sq
    have h7 : (3 * r) % 7 = 4 := by rw [Nat.mul_mod, h]
    omega

private theorem remainder_fourteen_decomposition {p a n d : ℕ}
    (hp : 0 < p) (ha : 0 < a) (hpa : 5 * a = p + 14)
    (hn : n = p * a) (hn14 : n % 14 = 3)
    (hd : d ∣ n ^ 2) (hd14 : d % 14 = 11) : HasSierpinskiDecomposition p := by
  obtain ⟨e, he⟩ := hd
  have hnpos : 0 < n := hn ▸ mul_pos hp ha
  have hdpos : 0 < d := by omega
  have hepos : 0 < e := by
    by_contra h
    have he0 : e = 0 := by omega
    rw [he0, mul_zero] at he
    exact (pow_ne_zero 2 hnpos.ne') he
  have hre := congrArg (fun x : ℕ => x % 14) he
  rw [pow_two, Nat.mul_mod n n, hn14, Nat.mul_mod d e, hd14] at hre
  have he14 : e % 14 = 11 := by
    have hi := Nat.mod_lt e (by decide : 0 < 14)
    interval_cases h : e % 14 <;> norm_num [h] at hre
    rfl
  let x := (n + d) / 14
  let y := (n + e) / 14
  have hx : 14 * x = n + d := by
    have hm := Nat.mod_add_div (n + d) 14
    rw [Nat.add_mod, hn14, hd14] at hm
    norm_num at hm
    exact hm
  have hy : 14 * y = n + e := by
    have hm := Nat.mod_add_div (n + e) 14
    rw [Nat.add_mod, hn14, he14] at hm
    norm_num at hm
    exact hm
  have hxpos : 0 < x := by omega
  have hypos : 0 < y := by omega
  have hxy : 14 * (x * y) = n * (x + y) := by
    have hh : (14 * x) * (14 * y) = n * (14 * x + 14 * y) := by
      rw [hx, hy]
      calc
        (n + d) * (n + e) = n ^ 2 + d * e + n * (d + e) := by ring
        _ = n * (n + d + (n + e)) := by rw [← he]; ring
    nlinarith only [hh]
  have hxyQ := congrArg (fun t : ℕ => (t : ℚ)) hxy
  push_cast at hxyQ
  have hpaQ := congrArg (fun t : ℕ => (t : ℚ)) hpa
  push_cast at hpaQ
  have hnQ : (n : ℚ) = (p : ℚ) * a := by exact_mod_cast hn
  have hpQ : (p : ℚ) ≠ 0 := by positivity
  have haQ : (a : ℚ) ≠ 0 := by positivity
  have hnQ0 : (n : ℚ) ≠ 0 := by positivity
  have hxQ : (x : ℚ) ≠ 0 := by positivity
  have hyQ : (y : ℚ) ≠ 0 := by positivity
  have htwo : (14 : ℚ) / n = 1 / x + 1 / y := by
    field_simp
    nlinarith only [hxyQ]
  refine ⟨a, x, y, ha, hxpos, hypos, ?_⟩
  calc
    (5 : ℚ) / p = 1 / a + 14 / n := by
      rw [hnQ]
      field_simp
      nlinarith only [hpaQ]
    _ = 1 / a + 1 / x + 1 / y := by rw [htwo]; ring

private theorem decomp_of_bad_fourteen_divisor {p r : ℕ} (hp : 1 < p)
    (h180 : p % 180 = 1) (h7 : p % 7 = 1)
    (hr : r ∣ (p + 14) / 15) (hr7 : r % 7 ≠ 1) : HasSierpinskiDecomposition p := by
  let b := (p + 14) / 15
  let a := 3 * b
  let n := p * a
  have h15b : 15 * b = p + 14 := by dsimp [b]; omega
  have hpa : 5 * a = p + 14 := by dsimp [a]; omega
  have ha : 0 < a := by omega
  have hb7 : b % 7 = 1 := by omega
  have hb2 : b % 2 = 1 := by omega
  have ha7 : a % 7 = 3 := by dsimp [a]; omega
  have ha2 : a % 2 = 1 := by dsimp [a]; omega
  have hn7 : n % 7 = 3 := by
    dsimp [n]
    rw [Nat.mul_mod, h7, ha7]
  have hn2 : n % 2 = 1 := by
    dsimp [n]
    have hp2 : p % 2 = 1 := by omega
    rw [Nat.mul_mod, hp2, ha2]
  have hn14 : n % 14 = 3 := by omega
  have hr70 : r % 7 ≠ 0 := by
    intro hz
    have hrD : 7 ∣ r := Nat.dvd_iff_mod_eq_zero.mpr hz
    have hbD : 7 ∣ b := hrD.trans hr
    have hb0 : b % 7 = 0 := Nat.dvd_iff_mod_eq_zero.mp hbD
    omega
  have hN : 3 * r ∣ n := by
    obtain ⟨c, hc⟩ := hr
    refine ⟨p * c, ?_⟩
    change p * (3 * b) = (3 * r) * (p * c)
    rw [show b = r * c from hc]
    ring
  obtain ⟨d, hd, h11⟩ := residue_eleven_divisor hN hn2 hr70 hr7
  exact remainder_fourteen_decomposition (by omega) ha hpa rfl hn14 hd h11

end Helpers

/-- Remaining primes where `(p + 14) / 15` is prime and `p ≡ 1 (mod 1260)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 1260 = 1 → 18001 < p → ((p + 4) / 5).Prime →
    (∀ d : ℕ, d ∣ p + 5 → d % 5 ≠ 4) →
    (∀ d : ℕ, d ∣ p ^ 2 + 5 → d % 5 ≠ 4) →
    (∀ d : ℕ, d ∣ p + 1 → d % 5 ≠ 4) →
    ((p + 5) / 6).Prime →
    (∀ r : ℕ, r ∣ (p + 9) / 10 → r % 9 = 1) →
    ¬ ((p + 9) / 10).Prime →
    (∀ r : ℕ, r ∣ (p + 14) / 15 → r % 7 = 1) →
    ((p + 14) / 15).Prime → HasSierpinskiDecomposition p

/-- Remaining primes where `(p + 14) / 15` is composite with all divisors `≡ 1 (mod 7)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 1260 = 1 → 18001 < p → ((p + 4) / 5).Prime →
    (∀ d : ℕ, d ∣ p + 5 → d % 5 ≠ 4) →
    (∀ d : ℕ, d ∣ p ^ 2 + 5 → d % 5 ≠ 4) →
    (∀ d : ℕ, d ∣ p + 1 → d % 5 ≠ 4) →
    ((p + 5) / 6).Prime →
    (∀ r : ℕ, r ∣ (p + 9) / 10 → r % 9 = 1) →
    ¬ ((p + 9) / 10).Prime →
    (∀ r : ℕ, r ∣ (p + 14) / 15 → r % 7 = 1) →
    ¬ ((p + 14) / 15).Prime → HasSierpinskiDecomposition p

theorem main : H1 → H2 → OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H1_R1_H1_R1.H2 := by
  intro hprime hcomposite p hp h180 hlarge h4 h5 hsq h1 h6 h9 h9comp
  have h7 : p % 7 = 1 := p_mod_seven_eq_one hp h180 hlarge h4 hsq h1 h6 h9
  have h1260 : p % 1260 = 1 := by omega
  by_cases h14 : ∀ r : ℕ, r ∣ (p + 14) / 15 → r % 7 = 1
  · by_cases h14p : ((p + 14) / 15).Prime
    · exact hprime p hp h1260 hlarge h4 h5 hsq h1 h6 h9 h9comp h14 h14p
    · exact hcomposite p hp h1260 hlarge h4 h5 hsq h1 h6 h9 h9comp h14 h14p
  · push Not at h14
    obtain ⟨r, hr, hbad⟩ := h14
    exact decomp_of_bad_fourteen_divisor (by omega) h180 h7 hr hbad

end OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H1_R1_H1_R1_H2_R1
