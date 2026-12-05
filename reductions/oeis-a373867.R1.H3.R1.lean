import OMAReductions.R_oeis_a373867_R1

/-!
When both inputs are powers of two, their sum of powers reduces to an odd part
1 + 2^(2k), apart from the listed exception (2,4). The odd part lies between
consecutive squares. An odd exponent greater than one would make a^b − 1 have
an odd divisor greater than one, so is also impossible.
-/

namespace OMA.R_oeis_a373867_R1_H3_R1

open OMA.S_oeis_a373867

private theorem odd_factor {a : ℕ} (ha : Odd a) (ha2 : 1 < a) (j : ℕ) :
    ∃ t : ℕ, Odd t ∧ j+1 ≤ t ∧ a^(2*j+1) = 1+(a-1)*t := by
  induction j with
  | zero => exact ⟨1, by decide, by omega, by simp; omega⟩
  | succ j ih =>
    obtain ⟨t, ht, htj, he⟩ := ih
    refine ⟨a^2*t+(a+1), ?_, ?_, ?_⟩
    · exact ((ha.pow).mul ht).add_even (by have := Nat.odd_iff.mp ha; exact Nat.even_iff.mpr (by omega))
    · have hle := Nat.le_mul_of_pos_left t (pow_pos (by omega : 0 < a) 2)
      omega
    · rw [show 2*(j+1)+1 = 2*j+1+2 by omega, pow_add, he]
      have he' : a = (a-1)+1 := by omega
      conv_lhs => arg 2; rw [he']
      conv_rhs => arg 2; arg 2; rw [he']
      ring

private theorem not_oddpart_power (k a b : ℕ) (hk : 0 < k) (hb : 2 ≤ b) :
    a ^ b ≠ 1 + 2 ^ (2*k) := by
  intro h
  have ha2 : 1 < a := by
    by_contra! ha
    have he := Nat.pow_le_pow_left ha b
    have hpos : 0 < (2:ℕ)^(2*k) := by positivity
    simp only [one_pow] at he
    omega
  rcases Nat.even_or_odd b with hb0 | hb1
  · obtain ⟨m, hm⟩ := hb0
    have he : (a^m)^2 = 1+(2^k)^2 := by
      rw [← pow_mul, ← pow_mul, mul_comm m 2, mul_comm k 2, two_mul, ← hm]
      exact h
    by_cases hle : a^m ≤ 2^k
    · have hpow := Nat.pow_le_pow_left hle 2
      omega
    · have hle' : 2^k+1 ≤ a^m := by omega
      have hpow := Nat.pow_le_pow_left hle' 2
      have hpos : 0 < (2:ℕ)^k := by positivity
      nlinarith
  · have haOdd : Odd a := by
      rcases Nat.even_or_odd a with ha0 | ha1
      · have haPower := ha0.pow_of_ne_zero (by omega : b ≠ 0)
        have htwo : 2 ∣ (2:ℕ)^(2*k) := dvd_pow_self 2 (by omega)
        have hmod := Nat.even_iff.mp haPower
        omega
      · exact ha1
    obtain ⟨j, hj⟩ := hb1
    obtain ⟨t, ht, hlarge, hfac⟩ := odd_factor haOdd ha2 j
    rw [hj, hfac] at h
    have htd : t ∣ (2:ℕ)^(2*k) := ⟨a-1, by rw [mul_comm t (a-1)]; omega⟩
    obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp htd
    have hspos : 0 < s := by
      by_contra! hzero
      have : s = 0 := by omega
      simp [this] at hs
      omega
    have htd2 : 2 ∣ t := hs ▸ dvd_pow_self 2 hspos.ne'
    have ht1 := Nat.odd_iff.mp ht
    omega

private theorem exclude_sum (A k : ℕ) (hk : 0 < k) :
    ¬ IsPerfectPower (2^A * (1+2^(2*k))) := by
  rintro ⟨_, a, b, hb, he⟩
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega)] at he
    have hp : 0 < (2:ℕ)^A * (1+2^(2*k)) := by positivity
    omega
  have hodd : ¬ 2 ∣ (1+(2:ℕ)^(2*k)) := by
    have hdiv : 2 ∣ (2:ℕ)^(2*k) := dvd_pow_self 2 (by omega)
    omega
  have hf := congrArg (fun n : ℕ => n.factorization 2) he
  rw [Nat.factorization_pow, Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hodd, add_zero] at hf
  change b * a.factorization 2 = A at hf
  obtain ⟨c, hc⟩ := Nat.ordProj_dvd a 2
  rw [hc, mul_pow, ← pow_mul, mul_comm (a.factorization 2) b, hf] at he
  exact not_oddpart_power k c b hk hb (Nat.eq_of_mul_eq_mul_left (by positivity) he)

private theorem dyadic_exponents (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (he : ¬ (a = 1 ∧ b = 2)) : b * 2^a < a * 2^b := by
  have hstep : ∀ j, a+j+1 < a*2^(j+1) ∨ (a=1 ∧ j=0) := by
    intro j
    induction j with
    | zero =>
      change a+1 < a*2 ∨ (a=1 ∧ 0=0)
      omega
    | succ j ih =>
      left
      rw [show j+1+1 = (j+1)+1 by omega, pow_succ, ← mul_assoc]
      rcases ih with h | ⟨rfl,rfl⟩
      · omega
      · decide
  obtain ⟨j,hj⟩ : ∃ j, b = a+j+1 := ⟨b-a-1, by omega⟩
  have hb : b = a+(j+1) := by omega
  have hlt : b < a*2^(j+1) := by
    rcases hstep j with h | ⟨rfl,rfl⟩
    · omega
    · exact (he ⟨rfl, by omega⟩).elim
  conv_rhs => rw [hb, pow_add, ← mul_assoc, mul_comm a (2^a), mul_assoc, mul_comm (2^a)]
  exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)

private theorem dyadic_case (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (he : ¬ (a = 1 ∧ b = 2)) : ¬ IsPerfectPower ((2^a)^ (2^b) + (2^b)^ (2^a)) := by
  rw [← pow_mul, ← pow_mul]
  let A := b*2^a
  let B := a*2^b
  change ¬ IsPerfectPower (2^B + 2^A)
  have hlt : A < B := dyadic_exponents a b ha hab he
  have ha2 : 2 ∣ A := dvd_mul_of_dvd_right (dvd_pow_self 2 ha.ne') _
  have hb2 : 2 ∣ B := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
  let k := (B-A)/2
  have hk : 0 < k := by dsimp [k]; omega
  have hB : B = A + 2*k := by dsimp [k]; omega
  have heq : (2:ℕ)^B + 2^A = 2^A*(1+2^(2*k)) := by rw [hB, pow_add]; ring
  rw [heq]
  exact exclude_sum A k hk

def H1 : Prop := ∀ x y : ℕ, 1 < x → x < y → x % 2 = 0 → y % 2 = 0 →
  ¬ ((x = 2 ∧ y = 4) ∨ (x = 2 ∧ y = 6)) →
  (¬ ∃ a : ℕ, x = 2^a) → ¬ IsPerfectPower (x^y+y^x)

def H2 : Prop := ∀ x y : ℕ, 1 < x → x < y → x % 2 = 0 → y % 2 = 0 →
  ¬ ((x = 2 ∧ y = 4) ∨ (x = 2 ∧ y = 6)) →
  (∃ a : ℕ, x = 2^a) → (¬ ∃ b : ℕ, y = 2^b) → ¬ IsPerfectPower (x^y+y^x)

theorem main : H1 → H2 → OMA.R_oeis_a373867_R1.H3 := by
  intro h1 h2 x y hx hxy hx2 hy2 he
  by_cases hxd : ∃ a : ℕ, x = 2^a
  · by_cases hyd : ∃ b : ℕ, y = 2^b
    · obtain ⟨a,rfl⟩ := hxd
      obtain ⟨b,rfl⟩ := hyd
      have ha : 0 < a := by
        by_contra! h
        simp [show a = 0 by omega] at hx
      have hab : a < b := by
        by_contra! h
        have hh := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h
        omega
      apply dyadic_case a b ha hab
      rintro ⟨rfl,rfl⟩
      exact he (Or.inl ⟨rfl,rfl⟩)
    · exact h2 x y hx hxy hx2 hy2 he hxd hyd
  · exact h1 x y hx hxy hx2 hy2 he hxd

end OMA.R_oeis_a373867_R1_H3_R1
