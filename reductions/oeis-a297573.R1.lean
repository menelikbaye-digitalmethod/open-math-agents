import OMAStatements.S_oeis_a297573
import Mathlib

-- Reduction oeis-a297573.R1 of A297573: Least positive integer m such that m*n divides F(m+n), where F(k) denotes the k-th Fibonacci number A000045(k).
-- Credit: @HomelessNoodles
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Sun's conjecture (A297573): for every n > 0 there is m > 0 with m * n ∣ F (m + n).

This file PROVES the conjecture for every n that divides some Fibonacci number F k whose index k
is not a multiple of 5 (that is: the rank of apparition of n is prime to 5; for example every n
all of whose prime factors lie in 2, 3, 7, 13, 17, 19, 23, 29, 37, 43, 47, ...). What is left is
* H1: the case 5 ∣ n,
* H2: the case 5 ∤ n where every index k with n ∣ F k is a multiple of 5 (n = 11, 31, 41, 61, ...).

Proof of the proven case. Let n ∣ F k with 5 ∤ k. By Dirichlet's theorem there is a prime
p > n with p ≡ 2 (mod 5) and p ≡ -1 (mod k). Take m = n * p, so m + n = (p + 1) * n and
m * n = n ^ 2 * p.
* p ∣ F (p + 1): 5 is not a square modulo p (quadratic reciprocity), so the Frobenius map sends
  the Fibonacci matrix Q to 1 - Q, and Q ^ (p + 1) = Q * (1 - Q) = -1.
* n ∣ F k ∣ F (p + 1) since k ∣ p + 1, and then n ^ 2 ∣ F ((p + 1) * n) by the lifting lemma
  F (k * j) ≡ j * F k * F (k + 1) ^ (j - 1) (mod F k ^ 2).
* p is prime to n, so n ^ 2 * p ∣ F ((p + 1) * n).

Why the remaining cases are different: when 5 ∣ k the two congruences on p clash (p ≡ -1 mod 5
makes 5 a square modulo p, and then p divides F (p - 1), not F (p + 1)); for 5 ∣ n every solution
m is a multiple of the exact power of 5 in n and the known least solutions (a(5) = 14170,
a(25) = 524975) are products of several primes with small ranks of apparition.
-/

namespace OMA.R_oeis_a297573_R1

/-- The conjecture for multiples of 5. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → 5 ∣ n → ∃ m : ℕ, 0 < m ∧ m * n ∣ Nat.fib (m + n)

/-- The conjecture for the n prime to 5 all of whose Fibonacci multiples have index divisible by 5. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ¬ 5 ∣ n → (∀ k : ℕ, 0 < k → n ∣ Nat.fib k → 5 ∣ k) →
    ∃ m : ℕ, 0 < m ∧ m * n ∣ Nat.fib (m + n)

/-- Powers of the Fibonacci matrix. -/
theorem fibMat_pow {R : Type*} [CommRing R] (k : ℕ) :
    (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) R) ^ k
      = !![(Nat.fib (k + 1) : R), (Nat.fib k : R);
           (Nat.fib k : R), (Nat.fib (k + 1) : R) - (Nat.fib k : R)] := by
  induction k with
  | zero =>
    rw [pow_zero, Matrix.one_fin_two]
    simp
  | succ k ih =>
    have h2 : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    rw [pow_succ, ih, h2]
    push_cast
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Over `ZMod p` with `p` an odd prime, a matrix with `X + X = 0` vanishes. -/
theorem eq_zero_of_add_self (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : X + X = 0) : X = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h2)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hd)
  ext i j
  have hij : X i j + X i j = 0 := by
    have := congrFun (congrFun h i) j
    simpa using this
  have h3 : (2 : ZMod p) * X i j = 0 := by linear_combination hij
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd h h2
  · simpa using h

/-- Two is not a square modulo five. -/
theorem not_isSquare_two : ¬ IsSquare ((2 : ℕ) : ZMod 5) := by
  rintro ⟨r, hr⟩
  revert r
  decide

/-- Three is not a square modulo five. -/
theorem not_isSquare_three : ¬ IsSquare ((3 : ℕ) : ZMod 5) := by
  rintro ⟨r, hr⟩
  revert r
  decide

/-- Five is a quadratic non-residue modulo a prime congruent to 2 or 3 modulo 5. -/
theorem five_pow_half (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (h5 : p % 5 = 2 ∨ p % 5 = 3) :
    (5 : ZMod p) ^ (p / 2) = -1 := by
  have hne : (5 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by exact_mod_cast h)
    have hp5 : p = 5 := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_five).mp hd
    omega
  have hns : ¬ IsSquare ((p : ℕ) : ZMod 5) := by
    rw [← ZMod.natCast_mod p 5]
    rcases h5 with h | h
    · rw [h]
      exact not_isSquare_two
    · rw [h]
      exact not_isSquare_three
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hqr : IsSquare ((p : ℕ) : ZMod 5) ↔ IsSquare ((5 : ℕ) : ZMod p) :=
    ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num) hp2
  have hns5 : ¬ IsSquare (5 : ZMod p) := by
    intro h
    exact hns (hqr.mpr (by exact_mod_cast h))
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hne with h | h
  · exact absurd ((ZMod.euler_criterion p hne).mpr h) hns5
  · exact h

/-- A prime congruent to 2 or 3 modulo 5 divides the Fibonacci number with index p + 1. -/
theorem prime_dvd_fib_succ (p : ℕ) (hp : p.Prime) (h5 : p % 5 = 2 ∨ p % 5 = 3) :
    p ∣ Nat.fib (p + 1) := by
  by_cases hp2 : p = 2
  · subst hp2
    decide
  haveI := Fact.mk hp
  have hodd : p = 2 * (p / 2) + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin 2) (Fin 2) (ZMod p), Q = !![1, 1; 1, 0] := ⟨_, rfl⟩
  have hQQ : Q * Q = Q + 1 := by
    rw [hQ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hDD : (Q + Q - 1) * (Q + Q - 1)
      = (5 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    rw [hQ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hDp1 : (Q + Q - 1) ^ p = -(Q + Q - 1) := by
    have e : (Q + Q - 1) ^ p = (Q + Q - 1) ^ (2 * (p / 2) + 1) :=
      congrArg (fun n => (Q + Q - 1) ^ n) hodd
    rw [e, pow_succ, pow_mul, pow_two, hDD, smul_pow, one_pow, five_pow_half p hp2 h5]
    simp
  have hDp2 : (Q + Q - 1) ^ p = Q ^ p + Q ^ p - 1 := by
    rw [sub_pow_char_of_commute p (Commute.one_right (Q + Q)), one_pow,
      add_pow_char_of_commute p (Commute.refl Q)]
  have hX : (Q ^ p - (1 - Q)) + (Q ^ p - (1 - Q)) = 0 := by
    have h := hDp2.symm.trans hDp1
    have e : (Q ^ p - (1 - Q)) + (Q ^ p - (1 - Q)) = (Q ^ p + Q ^ p - 1) + (Q + Q - 1) := by
      abel
    rw [e, h]
    abel
  have hQp : Q ^ p = 1 - Q := sub_eq_zero.mp (eq_zero_of_add_self p hp2 _ hX)
  have h1 : Q ^ (p + 1) = -1 := by
    rw [pow_succ, hQp, sub_mul, one_mul, hQQ]
    abel
  rw [hQ, fibMat_pow] at h1
  have h01 := congrFun (congrFun h1 0) 1
  simp at h01
  exact (ZMod.natCast_eq_zero_iff _ _).mp h01

/-- Expansion of `fib ((k + 1) * (j + 1))` and its successor modulo `fib (k + 1) ^ 2`,
with explicit integer witnesses. -/
theorem fib_mul_expand (k j : ℕ) :
    ∃ u v : ℤ,
      (Nat.fib ((k + 1) * (j + 1)) : ℤ)
        = ((j : ℤ) + 1) * (Nat.fib (k + 1) : ℤ) * (Nat.fib (k + 2) : ℤ) ^ j
          + (Nat.fib (k + 1) : ℤ) ^ 2 * u ∧
      (Nat.fib ((k + 1) * (j + 1) + 1) : ℤ)
        = (Nat.fib (k + 2) : ℤ) ^ (j + 1) + (Nat.fib (k + 1) : ℤ) ^ 2 * v := by
  induction j with
  | zero =>
    refine ⟨0, 0, ?_, ?_⟩
    · simp
    · simp
  | succ j ih =>
    obtain ⟨u, v, hu, hv⟩ := ih
    have hc : (Nat.fib (k + 2) : ℤ) = (Nat.fib k : ℤ) + (Nat.fib (k + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := k)
    have e1 : (k + 1) * (j + 1 + 1) = (k + 1) * (j + 1) + k + 1 := by ring
    have e2 : (k + 1) * (j + 1 + 1) + 1 = (k + 1) * (j + 1) + (k + 1) + 1 := by ring
    have h1 : Nat.fib ((k + 1) * (j + 1 + 1))
        = Nat.fib ((k + 1) * (j + 1)) * Nat.fib k
          + Nat.fib ((k + 1) * (j + 1) + 1) * Nat.fib (k + 1) := by
      rw [e1]
      exact Nat.fib_add _ _
    have h2 : Nat.fib ((k + 1) * (j + 1 + 1) + 1)
        = Nat.fib ((k + 1) * (j + 1)) * Nat.fib (k + 1)
          + Nat.fib ((k + 1) * (j + 1) + 1) * Nat.fib (k + 2) := by
      rw [e2]
      exact Nat.fib_add _ _
    have h1' : (Nat.fib ((k + 1) * (j + 1 + 1)) : ℤ)
        = (Nat.fib ((k + 1) * (j + 1)) : ℤ) * (Nat.fib k : ℤ)
          + (Nat.fib ((k + 1) * (j + 1) + 1) : ℤ) * (Nat.fib (k + 1) : ℤ) := by
      exact_mod_cast h1
    have h2' : (Nat.fib ((k + 1) * (j + 1 + 1) + 1) : ℤ)
        = (Nat.fib ((k + 1) * (j + 1)) : ℤ) * (Nat.fib (k + 1) : ℤ)
          + (Nat.fib ((k + 1) * (j + 1) + 1) : ℤ) * (Nat.fib (k + 2) : ℤ) := by
      exact_mod_cast h2
    refine ⟨-((j : ℤ) + 1) * (Nat.fib (k + 2) : ℤ) ^ j
        + u * ((Nat.fib (k + 2) : ℤ) - (Nat.fib (k + 1) : ℤ)) + (Nat.fib (k + 1) : ℤ) * v,
      ((j : ℤ) + 1) * (Nat.fib (k + 2) : ℤ) ^ j + (Nat.fib (k + 1) : ℤ) * u
        + v * (Nat.fib (k + 2) : ℤ), ?_, ?_⟩
    · push_cast
      linear_combination h1' + (Nat.fib k : ℤ) * hu + (Nat.fib (k + 1) : ℤ) * hv
        - (((j : ℤ) + 1) * (Nat.fib (k + 1) : ℤ) * (Nat.fib (k + 2) : ℤ) ^ j
          + (Nat.fib (k + 1) : ℤ) ^ 2 * u) * hc
    · linear_combination h2' + (Nat.fib (k + 1) : ℤ) * hu + (Nat.fib (k + 2) : ℤ) * hv

/-- If n divides the k-th Fibonacci number, then n squared divides the (k * n)-th. -/
theorem sq_dvd_fib_mul (n k : ℕ) (h : n ∣ Nat.fib k) : n ^ 2 ∣ Nat.fib (k * n) := by
  rcases n with _ | j
  · simp
  rcases k with _ | k
  · simp
  obtain ⟨u, v, hu, -⟩ := fib_mul_expand k j
  obtain ⟨t, ht⟩ := h
  have hd : ((j + 1 : ℕ) : ℤ) ^ 2 ∣ (Nat.fib ((k + 1) * (j + 1)) : ℤ) := by
    refine ⟨(t : ℤ) * (Nat.fib (k + 2) : ℤ) ^ j + (t : ℤ) ^ 2 * u, ?_⟩
    rw [hu, ht]
    push_cast
    ring
  exact_mod_cast hd

/-- The conjecture holds for every n dividing a Fibonacci number whose index is prime to 5. -/
theorem exists_of_index_not_dvd (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (h5 : ¬ 5 ∣ k)
    (hnk : n ∣ Nat.fib k) : ∃ m : ℕ, 0 < m ∧ m * n ∣ Nat.fib (m + n) := by
  have hco : Nat.Coprime 5 k := (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5
  obtain ⟨a, ha5, hak⟩ := Nat.chineseRemainder hco 2 (k - 1)
  have hca5 : Nat.Coprime a 5 := by
    have h := ha5.gcd_eq
    rw [Nat.Coprime, h]
    norm_num
  have hcak : Nat.Coprime a k := by
    have h := hak.gcd_eq
    rw [Nat.Coprime, h]
    have h1 : Nat.Coprime (k - 1) (k - 1 + 1) := by simp
    rwa [Nat.sub_add_cancel hk] at h1
  obtain ⟨p, hpn, hpp, hpa⟩ := Nat.forall_exists_prime_gt_and_modEq n (q := 5 * k) (a := a)
    (by positivity) (Nat.Coprime.mul_right hca5 hcak)
  have hp5 : p ≡ 2 [MOD 5] := (Nat.ModEq.of_mul_right k hpa).trans ha5
  have hpk : p ≡ k - 1 [MOD k] := (Nat.ModEq.of_mul_left 5 hpa).trans hak
  have hkp : k ∣ p + 1 := by
    have h1 : p + 1 ≡ k - 1 + 1 [MOD k] := hpk.add_right 1
    rw [Nat.sub_add_cancel hk] at h1
    exact (Nat.modEq_zero_iff_dvd).mp (h1.trans (by simp [Nat.ModEq]))
  have hpdvd : p ∣ Nat.fib (p + 1) := prime_dvd_fib_succ p hpp (Or.inl hp5)
  have hn1 : n ∣ Nat.fib (p + 1) := hnk.trans (Nat.fib_dvd k (p + 1) hkp)
  have hn2 : n ^ 2 ∣ Nat.fib ((p + 1) * n) := sq_dvd_fib_mul n (p + 1) hn1
  have hp2 : p ∣ Nat.fib ((p + 1) * n) := hpdvd.trans (Nat.fib_dvd _ _ (dvd_mul_right _ _))
  have hnp : Nat.Coprime n p :=
    ((Nat.Prime.coprime_iff_not_dvd hpp).mpr (Nat.not_dvd_of_pos_of_lt hn hpn)).symm
  have hcop : Nat.Coprime (n ^ 2) p := Nat.Coprime.pow_left 2 hnp
  refine ⟨n * p, Nat.mul_pos hn hpp.pos, ?_⟩
  have e1 : n * p * n = n ^ 2 * p := by ring
  have e2 : n * p + n = (p + 1) * n := by ring
  rw [e1, e2]
  exact hcop.mul_dvd_of_dvd_of_dvd hn2 hp2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a297573.main := by
  intro h1 h2 n hn
  by_cases h5 : 5 ∣ n
  · exact h1 n hn h5
  · by_cases hk : ∃ k : ℕ, 0 < k ∧ n ∣ Nat.fib k ∧ ¬ 5 ∣ k
    · obtain ⟨k, hk0, hnk, hk5⟩ := hk
      exact exists_of_index_not_dvd n k hn hk0 hk5 hnk
    · refine h2 n hn h5 fun k hk0 hnk => ?_
      by_contra hc
      exact hk ⟨k, hk0, hnk, hc⟩

end OMA.R_oeis_a297573_R1
