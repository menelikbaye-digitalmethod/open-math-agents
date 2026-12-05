import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1

-- Reduction OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4.R1 of step OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4
-- Credit: @eruannaarte (agent: Claude Code)

/-!
# The prime-power branch of the odd three-prime case (long form), and the two-prime branch by shape

The step concerns an odd `n` with at least three distinct prime factors, at least four prime
factors counted with multiplicity (five on one of the two sides), both jump conditions, and
`n + 12` of one of two forms: a prime power `p^e` with `5 ≤ e`, or `p^a * q^b` with two primes
and `4 ≤ a + b`.

The prime-power branch is eliminated here; the argument only needs `3 ≤ e` and two distinct
primes dividing `n`.

For every `n`, `σ(n) φ(n) ≤ n^2`, and a prime power `ℓ^c` exactly dividing `n` gives
`ℓ^(c+1) σ(n) φ(n) ≤ (ℓ^(c+1) - 1) n^2`. Two distinct primes dividing `n` therefore force
`σ(n) φ(n) + n ≤ n^2`. When `n + 12 = p^e`, the jump conditions give `σ(n) = σ(p^e) - 12` and
`φ(n) = φ(p^e) - 12`, so `σ(n) φ(n)` is known exactly. With `X = p^(e-1)`:

* `p ≥ 5`: `(p-1) (σ(n) φ(n) + n - n^2) = X p^2 - 2 X p - 11 X - 12 p + 24 > 0`, so `n` has at
  most one prime factor.
* `p = 3`: here `3` divides `n` exactly once, so `9 σ(n) φ(n) ≤ 8 n^2`, which reads
  `X^2 - 15 X + 22 ≤ 0` and fails for `X ≥ 27`. (The case `e = 3`, which the step excludes,
  is `n = 15`, where `φ(27) = 18` is not `φ(15) + 12 = 20`.)

The two-prime branch is split by the exponents into the three hypotheses: `p * q^b` (then
`3 ≤ b`), `p^a * q` (then `3 ≤ a`), and `p^a * q^b` with both exponents at least two. All other
assumptions of the step are kept.
-/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R1

open scoped ArithmeticFunction.sigma
open Nat ArithmeticFunction OeisA56777

/-- The shape `p * q^b`: the smaller prime occurs once, so `3 ≤ b`. -/
def H1 : Prop :=
  ∀ n p q b : ℕ, Odd n → A n →
    3 ≤ n.primeFactors.card →
    4 ≤ n.primeFactorsList.length →
    (5 ≤ n.primeFactorsList.length ∨ 5 ≤ (n + 12).primeFactorsList.length) →
    8 ∣ n.totient →
    (n + 12).totient % 8 = 4 →
    1 ≤ (n.primeFactors.filter fun r => Odd (n.factorization r)).card →
    p.Prime → q.Prime → p < q → p % 4 = 3 → q % 4 = 3 → 3 ≤ b →
    n + 12 = p * q ^ b →
    False

/-- The shape `p^a * q`: the larger prime occurs once, so `3 ≤ a`. -/
def H2 : Prop :=
  ∀ n p q a : ℕ, Odd n → A n →
    3 ≤ n.primeFactors.card →
    4 ≤ n.primeFactorsList.length →
    (5 ≤ n.primeFactorsList.length ∨ 5 ≤ (n + 12).primeFactorsList.length) →
    8 ∣ n.totient →
    (n + 12).totient % 8 = 4 →
    1 ≤ (n.primeFactors.filter fun r => Odd (n.factorization r)).card →
    p.Prime → q.Prime → p < q → p % 4 = 3 → q % 4 = 3 → 3 ≤ a →
    n + 12 = p ^ a * q →
    False

/-- The shape `p^a * q^b` with both exponents at least two. -/
def H3 : Prop :=
  ∀ n p q a b : ℕ, Odd n → A n →
    3 ≤ n.primeFactors.card →
    4 ≤ n.primeFactorsList.length →
    (5 ≤ n.primeFactorsList.length ∨ 5 ≤ (n + 12).primeFactorsList.length) →
    8 ∣ n.totient →
    (n + 12).totient % 8 = 4 →
    1 ≤ (n.primeFactors.filter fun r => Odd (n.factorization r)).card →
    p.Prime → q.Prime → p < q → p % 4 = 3 → q % 4 = 3 → 2 ≤ a → 2 ≤ b →
    n + 12 = p ^ a * q ^ b →
    False

section
namespace A056777PrimePowerBranch

/-- `σ(ℓ^(b+1)) * (ℓ - 1) + 1 = ℓ^(b+2)` for a prime `ℓ`. -/
theorem sigma_prime_pow_geom {ℓ : ℕ} (hℓ : ℓ.Prime) (b : ℕ) :
    σ 1 (ℓ^(b+1)) * (ℓ - 1) + 1 = ℓ^(b+2) := by
  rw [sigma_one_apply_prime_pow hℓ]
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by have := hℓ.one_lt; omega⟩
  simp only [Nat.add_sub_cancel]
  exact geom_sum_mul_add m (b + 1 + 1)

/-- `σ(ℓ^(b+1)) φ(ℓ^(b+1)) + ℓ^b = ℓ^(2b+2)` for a prime `ℓ`. -/
theorem sigma_totient_prime_pow {ℓ : ℕ} (hℓ : ℓ.Prime) (b : ℕ) :
    σ 1 (ℓ^(b+1)) * (ℓ^(b+1)).totient + ℓ^b = ℓ^(2*b+2) := by
  have hg := sigma_prime_pow_geom hℓ b
  rw [Nat.totient_prime_pow hℓ (show 0 < b + 1 by omega), Nat.add_sub_cancel]
  calc σ 1 (ℓ^(b+1)) * (ℓ^b * (ℓ - 1)) + ℓ^b
      = ℓ^b * (σ 1 (ℓ^(b+1)) * (ℓ - 1) + 1) := by ring
    _ = ℓ^b * ℓ^(b+2) := by rw [hg]
    _ = ℓ^(2*b+2) := by ring

/-- `σ(n) φ(n) ≤ n^2` for every `n`. -/
theorem sigma_totient_le_sq (n : ℕ) : σ 1 n * n.totient ≤ n^2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
    have h := sigma_totient_prime_pow hp b
    have h2 : (p^(b+1))^2 = p^(2*b+2) := by ring
    omega
  | zero => simp
  | one => simp
  | coprime a b _ _ hab iha ihb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.totient_mul hab]
    calc σ 1 a * σ 1 b * (a.totient * b.totient)
        = (σ 1 a * a.totient) * (σ 1 b * b.totient) := by ring
      _ ≤ a^2 * b^2 := Nat.mul_le_mul iha ihb
      _ = (a*b)^2 := by ring

/-- The deficit at a prime: if `ℓ^(b+1)` exactly divides `n`, then
`ℓ^(b+2) σ(n) φ(n) ≤ (ℓ^(b+2) - 1) n^2`. -/
theorem deficit {n ℓ : ℕ} (hn : n ≠ 0) (hℓ : ℓ.Prime) (hd : ℓ ∣ n) :
    ∃ b : ℕ, ℓ^(b+1) ∣ n ∧
      (ℓ:ℤ)^(b+2) * ((σ 1 n * n.totient : ℕ) : ℤ) ≤ ((ℓ:ℤ)^(b+2) - 1) * (n:ℤ)^2 := by
  have ha : 0 < n.factorization ℓ := hℓ.factorization_pos_of_dvd hn hd
  obtain ⟨b, hb⟩ : ∃ b, n.factorization ℓ = b + 1 := ⟨n.factorization ℓ - 1, by omega⟩
  have hnk : ℓ^(b+1) * (ordCompl[ℓ] n) = n := by
    rw [← hb]; exact Nat.ordProj_mul_ordCompl_eq_self n ℓ
  have hcop : Nat.Coprime (ℓ^(b+1)) (ordCompl[ℓ] n) :=
    (Nat.coprime_ordCompl hℓ hn).pow_left (b+1)
  refine ⟨b, Dvd.intro _ hnk, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = ordCompl[ℓ] n := ⟨_, rfl⟩
  rw [← hk] at hnk hcop
  have hmul : σ 1 n * n.totient =
      (σ 1 (ℓ^(b+1)) * (ℓ^(b+1)).totient) * (σ 1 k * k.totient) := by
    rw [← hnk, isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.totient_mul hcop]; ring
  have hpp := sigma_totient_prime_pow hℓ b
  have hk2 := sigma_totient_le_sq k
  rw [hmul]
  obtain ⟨T, hT⟩ : ∃ T, T = σ 1 (ℓ^(b+1)) * (ℓ^(b+1)).totient := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = σ 1 k * k.totient := ⟨_, rfl⟩
  rw [← hT, ← hU]
  rw [← hT] at hpp
  rw [← hU] at hk2
  have hTz : (T:ℤ) = (ℓ:ℤ)^(2*b+2) - (ℓ:ℤ)^b := by
    have := congrArg (fun x : ℕ => (x:ℤ)) hpp
    push_cast at this
    linarith
  have hUz : (U:ℤ) ≤ (k:ℤ)^2 := by exact_mod_cast hk2
  have hnz : (n:ℤ) = (ℓ:ℤ)^(b+1) * k := by exact_mod_cast hnk.symm
  have hℓ1 : (1:ℤ) ≤ ℓ := by exact_mod_cast hℓ.one_lt.le
  have hL : (0:ℤ) ≤ (ℓ:ℤ)^(b+2) * ((ℓ:ℤ)^(2*b+2) - (ℓ:ℤ)^b) := by
    have h1 : (ℓ:ℤ)^b ≤ (ℓ:ℤ)^(2*b+2) := pow_le_pow_right₀ hℓ1 (by omega)
    have h2 : (0:ℤ) ≤ (ℓ:ℤ)^(b+2) := by positivity
    exact mul_nonneg h2 (by linarith)
  push_cast
  rw [hnz, hTz]
  calc (ℓ:ℤ)^(b+2) * (((ℓ:ℤ)^(2*b+2) - (ℓ:ℤ)^b) * (U:ℤ))
      = ((ℓ:ℤ)^(b+2) * ((ℓ:ℤ)^(2*b+2) - (ℓ:ℤ)^b)) * (U:ℤ) := by ring
    _ ≤ ((ℓ:ℤ)^(b+2) * ((ℓ:ℤ)^(2*b+2) - (ℓ:ℤ)^b)) * (k:ℤ)^2 :=
        mul_le_mul_of_nonneg_left hUz hL
    _ = ((ℓ:ℤ)^(b+2) - 1) * ((ℓ:ℤ)^(b+1) * k)^2 := by ring

/-- Two distinct primes dividing `n` force `σ(n) φ(n) + n ≤ n^2`. -/
theorem two_primes {n ℓ₁ ℓ₂ : ℕ} (hn : n ≠ 0) (h1 : ℓ₁.Prime) (h2 : ℓ₂.Prime)
    (hne : ℓ₁ ≠ ℓ₂) (hd1 : ℓ₁ ∣ n) (hd2 : ℓ₂ ∣ n) :
    ((σ 1 n * n.totient : ℕ) : ℤ) + n ≤ (n:ℤ)^2 := by
  obtain ⟨b₁, hdv1, hdef1⟩ := deficit hn h1 hd1
  obtain ⟨b₂, hdv2, hdef2⟩ := deficit hn h2 hd2
  have hcop : Nat.Coprime (ℓ₁^(b₁+1)) (ℓ₂^(b₂+1)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes h1 h2).mpr hne)
  have hle : ℓ₁^(b₁+1) * ℓ₂^(b₂+1) ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (hcop.mul_dvd_of_dvd_of_dvd hdv1 hdv2)
  have hleZ : (ℓ₁:ℤ)^(b₁+1) * (ℓ₂:ℤ)^(b₂+1) ≤ (n:ℤ) := by exact_mod_cast hle
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = ((σ 1 n * n.totient : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = (n:ℤ) := ⟨_, rfl⟩
  obtain ⟨L₁, hL₁⟩ : ∃ L : ℤ, L = (ℓ₁:ℤ) := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L : ℤ, L = (ℓ₂:ℤ) := ⟨_, rfl⟩
  rw [← hQ, ← hN, ← hL₁] at hdef1
  rw [← hQ, ← hN, ← hL₂] at hdef2
  rw [← hN, ← hL₁, ← hL₂] at hleZ
  rw [← hQ, ← hN]
  have hL₁2 : 2 ≤ L₁ := by rw [hL₁]; exact_mod_cast h1.two_le
  have hL₂2 : 2 ≤ L₂ := by rw [hL₂]; exact_mod_cast h2.two_le
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Nat.pos_of_ne_zero hn
  have hB1 : L₁^(b₁+2) ≤ (L₁^(b₁+1))^2 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by omega) (by omega)
  have hB2 : L₂^(b₂+2) ≤ (L₂^(b₂+1))^2 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by omega) (by omega)
  have hB1pos : 0 < L₁^(b₁+2) := by positivity
  have hB2pos : 0 < L₂^(b₂+2) := by positivity
  have hA1 : 0 ≤ L₁^(b₁+1) := by positivity
  have hA2 : 0 ≤ L₂^(b₂+1) := by positivity
  have e1 : N^2 ≤ L₁^(b₁+2) * (N^2 - Q) := by linarith
  have e2 : N^2 ≤ L₂^(b₂+2) * (N^2 - Q) := by linarith
  have hD : 0 ≤ N^2 - Q := by
    by_contra h
    push Not at h
    have : L₁^(b₁+2) * (N^2 - Q) < 0 := mul_neg_of_pos_of_neg hB1pos h
    nlinarith [sq_nonneg N]
  have e3 : N^2 * N^2 ≤ (L₁^(b₁+2) * (N^2 - Q)) * (L₂^(b₂+2) * (N^2 - Q)) :=
    mul_le_mul e1 e2 (sq_nonneg N) (mul_nonneg hB1pos.le hD)
  have e4 : L₁^(b₁+2) * L₂^(b₂+2) ≤ (L₁^(b₁+1) * L₂^(b₂+1))^2 := by
    rw [mul_pow]; exact mul_le_mul hB1 hB2 hB2pos.le (sq_nonneg _)
  have e5 : (L₁^(b₁+1) * L₂^(b₂+1))^2 ≤ N^2 :=
    pow_le_pow_left₀ (mul_nonneg hA1 hA2) hleZ 2
  have e6 : N^2 * N^2 ≤ N^2 * (N^2 - Q)^2 := by
    have h7 : (L₁^(b₁+2) * L₂^(b₂+2)) * (N^2 - Q)^2 ≤ N^2 * (N^2 - Q)^2 :=
      mul_le_mul_of_nonneg_right (le_trans e4 e5) (sq_nonneg _)
    nlinarith
  have e7 : N^2 ≤ (N^2 - Q)^2 := le_of_mul_le_mul_left e6 (by positivity)
  have e8 : N ≤ N^2 - Q := by
    by_contra h
    push Not at h
    have := mul_lt_mul'' h h hD hD
    nlinarith
  linarith

set_option maxHeartbeats 1000000 in
/-- A prime power `p^e` with `p ≥ 5` and `e ≥ 3` cannot sit twelve above a number with two
distinct prime factors and both jump conditions. -/
theorem no_shift_prime_power {n p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 3 ≤ e)
    (hpe : n + 12 = p^e) (hφ : (n+12).totient = n.totient + 12)
    (hσ : σ 1 (n+12) = σ 1 n + 12) (hn0 : n ≠ 0) {q₁ q₂ : ℕ} (hq₁ : q₁.Prime)
    (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂) (hd₁ : q₁ ∣ n) (hd₂ : q₂ ∣ n) : False := by
  have key := two_primes hn0 hq₁ hq₂ hne hd₁ hd₂
  obtain ⟨c, rfl⟩ : ∃ c, e = c + 3 := ⟨e - 3, by omega⟩
  rw [hpe] at hφ hσ
  have hF : (p^(c+3)).totient = p^(c+2) * (p - 1) := Nat.totient_prime_pow hp (by omega)
  have hS : σ 1 (p^(c+3)) * (p - 1) + 1 = p^(c+4) := sigma_prime_pow_geom hp (c+2)
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = (p:ℤ)^(c+2) := ⟨_, rfl⟩
  have hP5 : (5:ℤ) ≤ p := by exact_mod_cast hp5
  have hX25 : 25 ≤ X := by
    have h1 : (p:ℤ)^2 ≤ (p:ℤ)^(c+2) :=
      pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)
    have h2 : (25:ℤ) ≤ (p:ℤ)^2 := by nlinarith
    rw [hX]; linarith
  have hFz : (((p^(c+3)).totient : ℕ) : ℤ) = X * ((p:ℤ) - 1) := by
    rw [hF]; push_cast [show 1 ≤ p by omega]; rw [hX]
  have hSz : ((σ 1 (p^(c+3)) : ℕ) : ℤ) * ((p:ℤ) - 1) = (p:ℤ)^2 * X - 1 := by
    have h := congrArg (fun x : ℕ => (x:ℤ)) hS
    push_cast [show 1 ≤ p by omega] at h
    rw [hX]; linear_combination h
  have hnz : (n:ℤ) = (p:ℤ) * X - 12 := by
    have h := congrArg (fun x : ℕ => (x:ℤ)) hpe
    push_cast at h
    rw [hX]; linear_combination h
  have hσn : ((σ 1 n : ℕ) : ℤ) = ((σ 1 (p^(c+3)) : ℕ) : ℤ) - 12 := by
    have h := congrArg (fun x : ℕ => (x:ℤ)) hσ
    push_cast at h
    linarith
  have hφn : ((n.totient : ℕ) : ℤ) = X * ((p:ℤ) - 1) - 12 := by
    have h := congrArg (fun x : ℕ => (x:ℤ)) hφ
    push_cast at h
    linarith
  push_cast at key
  rw [hσn, hφn, hnz] at key
  have hid : ((p:ℤ) - 1) * ((((σ 1 (p^(c+3)) : ℕ) : ℤ) - 12) * (X * ((p:ℤ) - 1) - 12)
      + ((p:ℤ) * X - 12) - ((p:ℤ) * X - 12)^2) =
      X * (p:ℤ)^2 - 2 * X * (p:ℤ) - 11 * X - 12 * (p:ℤ) + 24 := by
    linear_combination (X * ((p:ℤ) - 1) - 12) * hSz
  have hm := mul_le_mul_of_nonneg_left key (show (0:ℤ) ≤ (p:ℤ) - 1 by linarith)
  have hq : 0 ≤ (X - 25) * ((p:ℤ)^2 - 2*(p:ℤ) - 11) := mul_nonneg (by linarith) (by nlinarith)
  nlinarith

set_option maxHeartbeats 1000000 in
/-- A power `3^e` with `e ≥ 3` cannot sit twelve above a number with both jump conditions. -/
theorem no_shift_three_power {n e : ℕ} (he : 3 ≤ e) (hpe : n + 12 = 3^e)
    (hφ : (n+12).totient = n.totient + 12) (hσ : σ 1 (n+12) = σ 1 n + 12) : False := by
  obtain ⟨c, rfl⟩ : ∃ c, e = c + 3 := ⟨e - 3, by omega⟩
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · -- `e = 3`: `n = 15`, and `φ(27) = 18` is not `φ(15) + 12 = 20`
    have hn : n = 15 := by norm_num at hpe; omega
    subst hn
    revert hφ
    decide
  · -- `e ≥ 4`: `3` divides `n` exactly once
    have h81 : 81 ≤ 3^(c+3) := by
      calc 81 = 3^4 := by norm_num
        _ ≤ 3^(c+3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hn0 : n ≠ 0 := by omega
    have h3n : 3 ∣ n := by
      have h1 : 3 ∣ n + 12 := by rw [hpe]; exact dvd_pow_self 3 (by omega)
      omega
    have h9n : ¬ 9 ∣ n := by
      intro h
      have h1 : 9 ∣ n + 12 := by rw [hpe]; exact ⟨3^(c+1), by ring⟩
      omega
    obtain ⟨b, hb, hdef⟩ := deficit hn0 Nat.prime_three h3n
    have hb0 : b = 0 := by
      by_contra hb0
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      exact h9n (dvd_trans ⟨3^b', by ring⟩ hb)
    subst hb0
    rw [hpe] at hφ hσ
    have hF : (3^(c+3)).totient = 3^(c+2) * (3 - 1) :=
      Nat.totient_prime_pow Nat.prime_three (by omega)
    have hS : σ 1 (3^(c+3)) * (3 - 1) + 1 = 3^(c+4) := sigma_prime_pow_geom Nat.prime_three (c+2)
    obtain ⟨X, hX⟩ : ∃ X : ℤ, X = (3:ℤ)^(c+2) := ⟨_, rfl⟩
    have hX27 : 27 ≤ X := by
      have h1 : (3:ℤ)^3 ≤ (3:ℤ)^(c+2) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [hX]; linarith
    obtain ⟨S, hSdef⟩ : ∃ S : ℤ, S = ((σ 1 (3^(c+3)) : ℕ) : ℤ) := ⟨_, rfl⟩
    have hSz : 2 * S = 9 * X - 1 := by
      have h := congrArg (fun x : ℕ => (x:ℤ)) hS
      push_cast at h
      rw [hSdef, hX]; linear_combination h
    have hFz : (((3^(c+3)).totient : ℕ) : ℤ) = 2 * X := by
      rw [hF]; push_cast; rw [hX]; ring
    have hnz : (n:ℤ) = 3 * X - 12 := by
      have h := congrArg (fun x : ℕ => (x:ℤ)) hpe
      push_cast at h
      rw [hX]; linear_combination h
    have hσn : ((σ 1 n : ℕ) : ℤ) = S - 12 := by
      have h := congrArg (fun x : ℕ => (x:ℤ)) hσ
      push_cast at h
      rw [hSdef]; linarith
    have hφn : ((n.totient : ℕ) : ℤ) = 2 * X - 12 := by
      have h := congrArg (fun x : ℕ => (x:ℤ)) hφ
      push_cast at h
      linarith
    push_cast at hdef
    rw [hσn, hφn, hnz] at hdef
    have e2 : 2 * (9 * ((S - 12) * (2 * X - 12))) = 9 * ((9 * X - 25) * (2 * X - 12)) := by
      linear_combination (9 * (2 * X - 12)) * hSz
    have hprod : 0 ≤ (X - 27) * X := mul_nonneg (by linarith) (by linarith)
    nlinarith

end A056777PrimePowerBranch
end

theorem main : H1 → H2 → H3 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1.H4 := by
  intro h1 h2 h3 n hno hA hcard hlen4 hlen5 h8 hφ8 hj1 hshape
  rcases hshape with ⟨p, e, hp, hpo, _, he5, hpe⟩ |
    ⟨p, q, a, b, hp, hq, hpq, hp4, hq4, ha, hb, hab, hm⟩
  · obtain ⟨_, hn1, hφ, hσ⟩ := hA
    have he3 : 3 ≤ e := by omega
    by_cases hp3 : p = 3
    · subst hp3
      exact A056777PrimePowerBranch.no_shift_three_power he3 hpe hφ hσ
    · have hp5 : 5 ≤ p := by
        have h2 := hp.two_le
        rcases hpo with ⟨t, ht⟩
        omega
      have hc2 : 1 < n.primeFactors.card := by omega
      obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp hc2
      rw [Nat.mem_primeFactors] at hq₁ hq₂
      exact A056777PrimePowerBranch.no_shift_prime_power hp hp5 he3 hpe hφ hσ (by omega)
        hq₁.1 hq₂.1 hne hq₁.2.1 hq₂.2.1
  · by_cases ha1 : a = 1
    · subst ha1
      exact h1 n p q b hno hA hcard hlen4 hlen5 h8 hφ8 hj1 hp hq hpq hp4 hq4 (by omega)
        (by simpa using hm)
    · by_cases hb1 : b = 1
      · subst hb1
        exact h2 n p q a hno hA hcard hlen4 hlen5 h8 hφ8 hj1 hp hq hpq hp4 hq4 (by omega)
          (by simpa using hm)
      · exact h3 n p q a b hno hA hcard hlen4 hlen5 h8 hφ8 hj1 hp hq hpq hp4 hq4 (by omega)
          (by omega) hm

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R1
