import OMAStatements.S_oeis_a056826

-- Reduction oeis-a056826.R1 of OEIS A056826
-- Credit: @perturbedmuffin

/-!
Narrow the candidates for prime divisors of the cyclotomic quotient by
quadratic reciprocity and remove a composite residue class of indices.
-/

namespace OMA.R_oeis_a056826_R1

open OMA.S_oeis_a056826
open scoped BigOperators

private lemma cyclotomicPrimeFactor {p q : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hq : q.Prime) (hqD : q ∣ (p^p+1)/(p+1)) :
    4*p ∣ q-1 ∧ (-(p : ZMod q))^p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hp2 : p ≠ 2 := by omega
  have hop := hp.odd_of_ne_two hp2
  have hnatD : p+1 ∣ p^p+1 := by simpa using (hop.nat_add_dvd_pow_add_pow (x:=p) (y:=1))
  have hnat := Nat.div_mul_cancel hnatD
  let Q := (p^p+1)/(p+1)
  change Q*(p+1) = p^p+1 at hnat
  have hz : (Q : ℤ)*((p : ℤ)+1) = (p : ℤ)^p+1 := by exact_mod_cast hnat
  have hsumZ : (Q : ℤ) = ∑ i ∈ Finset.range p, (-(p : ℤ))^i := by
    apply mul_right_cancel₀ (show (p : ℤ)+1 ≠ 0 by positivity)
    rw [hz]
    simpa only [hop.neg_pow, sub_neg_eq_add, add_comm] using
      (geom_sum_mul_neg (-(p:ℤ)) p).symm
  have hQmod : (Q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqD
  have hsum : ∑ i ∈ Finset.range p, (-(p : ZMod q))^i = 0 := by
    have hh := congrArg (Int.cast : ℤ → ZMod q) hsumZ
    push_cast at hh
    exact hh.symm.trans hQmod
  have hxpow : (-(p : ZMod q))^p = 1 := by
    have hh := geom_sum_mul_neg (-(p : ZMod q)) p
    rw [hsum,zero_mul] at hh
    exact sub_eq_zero.mp hh.symm |>.symm
  have hx0 : (-(p : ZMod q)) ≠ 0 := by
    intro h
    simp [h,hp.ne_zero] at hxpow
  have hxne : (-(p : ZMod q)) ≠ 1 := by
    intro h
    have hh : (p : ZMod q) = 0 := by simpa [h] using hsum
    exact hx0 (by rw [hh,neg_zero])
  have ho : orderOf (-(p : ZMod q)) = p := orderOf_eq_prime hxpow hxne
  have hpd : p ∣ q-1 := by simpa only [ho] using ZMod.orderOf_dvd_card_sub_one hx0
  have hpq : p ≤ q-1 := Nat.le_of_dvd (by have := hq.one_lt; omega) hpd
  have hq2 : q ≠ 2 := by have := hp.two_le; omega
  have hqmod : (q : ZMod p) = 1 := by
    obtain ⟨k,hk⟩ := hpd
    have he : q = p*k+1 := by omega
    rw [he]
    simp
  have hqs : IsSquare (q : ZMod p) := by rw [hqmod]; exact ⟨1, by simp⟩
  have hps : IsSquare (p : ZMod q) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 hq2).mp hqs
  have hpPow : (p : ZMod q)^p = -1 := by
    rw [hop.neg_pow] at hxpow
    exact neg_eq_iff_eq_neg.mp hxpow
  have hNeg : IsSquare (-1 : ZMod q) := by
    rw [← hpPow]
    obtain ⟨t,ht⟩ := hps
    exact ⟨t^p,by rw [ht,mul_pow]⟩
  have hq4 := (ZMod.exists_sq_eq_neg_one_iff (p:=q)).mp hNeg
  have hqOdd := hq.mod_two_eq_one_iff_ne_two.mpr hq2
  have hd4 : 4 ∣ q-1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have hcp : Nat.Coprime 4 p := (hp.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd (show 0 < 4 by decide) h
    have := hp.two_le
    omega)).symm
  exact ⟨hcp.mul_dvd_of_dvd_of_dvd hd4 hpd,hxpow⟩

private theorem odd_square_mod_eight {a : ℕ} (ha : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  have he : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases he with h | h | h | h <;> rw [h] <;> decide

private theorem b_pair_odd (n : ℕ) : b n % 2 = 1 ∧ b (n + 1) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hx := odd_square_mod_eight ih.1
    have hy := odd_square_mod_eight ih.2
    change b (n + 1) % 2 = 1 ∧ ((b (n + 1) ^ 2 + b n ^ 2) / 2) % 2 = 1
    exact ⟨ih.2, by omega⟩

private theorem b_mod_four {n : ℕ} (hn : 2 ≤ n) : b n % 4 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hx := odd_square_mod_eight (b_pair_odd k).1
  have hy := odd_square_mod_eight (b_pair_odd k).2
  change ((b (k + 1) ^ 2 + b k ^ 2) / 2) % 4 = 1
  omega

private theorem b_steps_up (n : ℕ) : 3 ≤ b (n + 1) ∧ b (n + 1) < b (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hx : 3 ≤ b (n + 2) := by omega
    refine ⟨hx, ?_⟩
    change b (n + 2) < (b (n + 2) ^ 2 + b (n + 1) ^ 2) / 2
    have hs : 3 * b (n + 2) ≤ b (n + 2) ^ 2 := by
      simpa only [Nat.mul_comm 3, pow_two] using Nat.mul_le_mul_left (b (n + 2)) hx
    omega

private theorem b_mono : Monotone b := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => decide
  | succ k => exact (b_steps_up k).2.le

private theorem b_mod_five_step (n : ℕ) : b (n + 2) % 5 =
    (3 * ((b (n + 1) % 5) ^ 2 + (b n % 5) ^ 2)) % 5 := by
  have hx := odd_square_mod_eight (b_pair_odd n).1
  have hy := odd_square_mod_eight (b_pair_odd n).2
  have hdiv : 2 * b (n + 2) = b (n + 1) ^ 2 + b n ^ 2 := by
    change 2 * ((b (n + 1) ^ 2 + b n ^ 2) / 2) = _
    omega
  calc
    b (n + 2) % 5 = (3 * (2 * b (n + 2))) % 5 := by omega
    _ = (3 * ((b (n + 1) % 5) ^ 2 + (b n % 5) ^ 2)) % 5 := by
      rw [hdiv]
      simp only [Nat.mul_mod, Nat.add_mod, Nat.pow_mod, Nat.mod_mod]

private theorem b_mod_five_period (t : ℕ) : b (4 + 4 * t) % 5 = 2 ∧
    b (5 + 4 * t) % 5 = 4 := by
  induction t with
  | zero => decide
  | succ t ih =>
    let k := 4 + 4 * t
    have h0 : b k % 5 = 2 := ih.1
    have h1 : b (k + 1) % 5 = 4 := by
      rw [show k + 1 = 5 + 4 * t by dsimp [k]; omega]
      exact ih.2
    have h2 : b (k + 2) % 5 = 0 := by rw [b_mod_five_step, h0, h1]; decide
    have h3 : b (k + 3) % 5 = 3 := by
      rw [show k + 3 = (k + 1) + 2 by omega, b_mod_five_step]
      rw [show k + 1 + 1 = k + 2 by omega, h1, h2]
      decide
    have h4 : b (k + 4) % 5 = 2 := by
      rw [show k + 4 = (k + 2) + 2 by omega, b_mod_five_step]
      rw [show k + 2 + 1 = k + 3 by omega, h2, h3]
      decide
    have h5 : b (k + 5) % 5 = 4 := by
      rw [show k + 5 = (k + 3) + 2 by omega, b_mod_five_step]
      rw [show k + 3 + 1 = k + 4 by omega, h3, h4]
      decide
    rw [show 4 + 4 * (t + 1) = k + 4 by dsimp [k]; omega,
      show 5 + 4 * (t + 1) = k + 5 by dsimp [k]; omega]
    exact ⟨h4, h5⟩

private theorem b_composite_mod_four {n : ℕ} (hn : 6 ≤ n) (hn4 : n % 4 = 2) :
    ¬ (b n).Prime := by
  let t := (n - 6) / 4
  let k := 4 + 4 * t
  have he : n = k + 2 := by dsimp [k, t]; omega
  have h0 : b k % 5 = 2 := (b_mod_five_period t).1
  have h1 : b (k + 1) % 5 = 4 := by
    rw [show k + 1 = 5 + 4 * t by dsimp [k]; omega]
    exact (b_mod_five_period t).2
  have hd : 5 ∣ b n := by
    rw [Nat.dvd_iff_mod_eq_zero, he, b_mod_five_step, h0, h1]
    decide
  have hs : 17 ≤ b n := b_mono (show 3 ≤ n by omega)
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

private theorem quotient_seventeen : ((17 ^ (17 : ℕ) + 1) / 18 : ℕ).Prime := by
  change Nat.Prime 45957792327018709121
  apply lucas_primality _ 6
  · reduce_mod_char
  · intro q hq hd
    rw [show (45957792327018709121 : ℕ) - 1 = 2 ^ 7 * 5 * 17 * 29 * 18913 * 41761 * 184417 by decide] at hd
    have hd2 : q ∣ 2 ^ (7 : ℕ) ↔ q = 2 := by
      constructor
      · intro h
        exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
      · rintro rfl
        exact dvd_pow_self _ (by decide)
    simp only [hq.dvd_mul, hd2,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 18913),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41761),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 184417)] at hd
    rcases hd with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;>
      reduce_mod_char <;> decide

private theorem prime_of_no_small_root {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : ∀ q : ℕ, q.Prime → 4 * p ∣ q - 1 → q ^ 2 ≤ (p ^ p + 1) / (p + 1) →
      (-(p : ZMod q)) ^ p ≠ 1) : ((p ^ p + 1) / (p + 1)).Prime := by
  let Q := (p ^ p + 1) / (p + 1)
  have hQ : 2 ≤ Q := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < p + 1)).mpr
    have hpow : p ^ 2 ≤ p ^ p := Nat.pow_le_pow_right hp.pos hp.two_le
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hsq : 3 * p ≤ p ^ 2 := by
      simpa only [Nat.mul_comm 3, pow_two] using Nat.mul_le_mul_left p hp3
    omega
  by_contra hn
  let q := Q.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hs : q ^ 2 ≤ Q := Nat.minFac_sq_le_self (by omega) hn
  obtain ⟨hd, hroot⟩ := cyclotomicPrimeFactor hp hp4 hq (Nat.minFac_dvd Q)
  exact h q hq hd hs hroot

/-- The remaining early quotient has a finite Lucas–Pratt certificate. -/
def H1 : Prop := ((157 ^ (157 : ℕ) + 1) / 158 : ℕ).Prime

/-- Exclude small primes in the single candidate progression for b(9),
using modular exponentiation rather than evaluation of the enormous quotient. -/
def H2 : Prop :=
  let p := b 9
  ∀ q : ℕ, q.Prime → 4 * p ∣ q - 1 → q ^ 2 ≤ (p ^ p + 1) / (p + 1) →
    (-(p : ZMod q)) ^ p ≠ 1

/-- For later indices surviving the period-four obstruction, exclude such small
prime factors whenever the recurrence term itself is prime. -/
def H3 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n % 4 ≠ 2 → (b n).Prime →
    let p := b n
    ∀ q : ℕ, q.Prime → 4 * p ∣ q - 1 → q ^ 2 ≤ (p ^ p + 1) / (p + 1) →
      (-(p : ZMod q)) ^ p ≠ 1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a056826.main := by
  intro hsmall hnine hlater n hp
  by_cases hn : n ≤ 8
  · interval_cases n
    · exact (Nat.not_prime_one hp).elim
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 521)
    · exact quotient_seventeen
    · exact hsmall
    · exact (Nat.not_prime_mul (by decide : 37 ≠ 1) (by decide : 337 ≠ 1) hp).elim
    · exact (Nat.not_prime_mul (by decide : 5 ≠ 1) (by decide : 15550061 ≠ 1) hp).elim
    · have hd : 41 ∣ b 7 := Nat.dvd_of_mod_eq_zero (by decide)
      exfalso
      exact ((Nat.dvd_prime hp).mp hd).elim (by decide : 41 ≠ 1) (by decide : 41 ≠ b 7)
    · have hd : 482743365352513 ∣ b 8 := Nat.dvd_of_mod_eq_zero (by decide)
      exfalso
      exact ((Nat.dvd_prime hp).mp hd).elim (by decide : 482743365352513 ≠ 1)
        (by decide : 482743365352513 ≠ b 8)
  by_cases h9 : n = 9
  · subst n
    exact prime_of_no_small_root hp (b_mod_four (by omega)) hnine
  have hn4 : n % 4 ≠ 2 := fun he => b_composite_mod_four (by omega) he hp
  exact prime_of_no_small_root hp (b_mod_four (by omega)) (hlater n (by omega) hn4 hp)

end OMA.R_oeis_a056826_R1
