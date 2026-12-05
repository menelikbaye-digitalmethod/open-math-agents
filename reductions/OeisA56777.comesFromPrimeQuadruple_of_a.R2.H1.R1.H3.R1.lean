import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1

-- Reduction OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H3.R1 of step OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H3
-- Credit: @eruannaarte (agent: Claude Code)

/-!
# The odd two-prime case (long form): everything except "two primes against three or more"

The step concerns an odd `n` with both jump conditions, at most two distinct prime factors, at
least four prime factors counted with multiplicity in `n` and in `n + 12` (five on one of the two
sides), and a prime of odd exponent on each side.

Proved here. The arguments only need three prime factors on each side.

* `n = p^e` is impossible. With `X = p^(e-1)` the jump conditions give
  `(p-1) (m^2 - σ(m) φ(m)) = X (p-13) + 12` for `m = n + 12`, which is less than `(p-1) m`, so
  `m` has a single prime, `m = ℓ^k`, and `m^2 - σ(m) φ(m) = Y := ℓ^(k-1)`. The two equations
  `(p-1) Y = X (p-13) + 12` and `ℓ Y = p X + 12` have no solution with `X ≥ p^2`, `Y ≥ 2`.
* `n = p^a q^b` with `n + 12` a prime power is impossible (the argument of the reductions of the
  steps `R1.H1.R1.H4` and `R2.H1.R1.H4`).
* `n = p^a q^b` with `m = n + 12 = r^c s^d` (`p < q`, `r < s`) is impossible. The jump conditions
  give three equations: `n + 12 = m`, equal cototients `U (p+q-1) = V (r+s-1)` with
  `U = p^(a-1) q^(b-1)`, `V = r^(c-1) s^(d-1)`, and equal values of `σ + φ - 2·id`.

  If 3 divides both sides, then `V = U - 2`, which leaves the family `n = 3^a q`,
  `m = 3 (q+2)^2`, `3^(a-1) = q + 4`, and that family fails the sigma condition.

  Otherwise the four primes are distinct and at least 5, `U` and `V` are coprime, and
  `p + q - 1 = V k`, `r + s - 1 = U k` with `k` odd. Four cases:

  (i) `b ≥ 2` and `d ≥ 2`: then `k = 1`, `U = q`, `V = s`, and `p + r = 2`.
  (ii) `b ≥ 2`, `d = 1`. If `a = 1`, the third equation forces `k = 1`, `c = 2` and then
  `s ≤ 2 - p`. If `a ≥ 2`, the first equation forces `a = b = 2`: `n = (p q)^2`, against the
  assumption that `n` has a prime of odd exponent.
  (iii) `b = 1`, `d ≥ 2`: the mirror image of (ii).
  (iv) `b = d = 1`: the first equation bounds the exponents `(a, c)` to `(2,2)`, `(3,2)`,
  `(2,3)`, and the third equation refutes each.

Left as hypotheses: `n = p^a q^b` and `n + 12` with at least three distinct prime factors, split
by the exponents into `p * q^b` (then `3 ≤ b`), `p^a * q` (then `3 ≤ a`), and both exponents at
least two. In that case `8 ∣ φ(n + 12)`, hence `φ(n) ≡ 4 (mod 8)` and `p ≡ q ≡ 3 (mod 4)`; these
facts are proved here and added to the hypotheses. The assumptions of the step that the stated
shape does not already imply are kept: the bound `4 ≤` on the number of prime factors of
`n + 12`, the `5 ≤` alternative, and the odd-exponent assumptions.
-/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H3_R1

open scoped ArithmeticFunction.sigma
open Nat ArithmeticFunction OeisA56777

/-- `n = p * q^b`, the smaller prime occurring once (so `3 ≤ b`), against three or more primes
in `n + 12`. -/
def H1 : Prop :=
  ∀ n p q b : ℕ, Odd n → A n →
    3 ≤ (n + 12).primeFactors.card →
    4 ≤ (n + 12).primeFactorsList.length →
    (5 ≤ n.primeFactorsList.length ∨ 5 ≤ (n + 12).primeFactorsList.length) →
    8 ∣ (n + 12).totient →
    n.totient % 8 = 4 →
    1 ≤ ((n + 12).primeFactors.filter fun r => Odd ((n + 12).factorization r)).card →
    p.Prime → q.Prime → p < q → p % 4 = 3 → q % 4 = 3 → 3 ≤ b →
    n = p * q ^ b →
    False

/-- `n = p^a * q`, the larger prime occurring once (so `3 ≤ a`), against three or more primes
in `n + 12`. -/
def H2 : Prop :=
  ∀ n p q a : ℕ, Odd n → A n →
    3 ≤ (n + 12).primeFactors.card →
    4 ≤ (n + 12).primeFactorsList.length →
    (5 ≤ n.primeFactorsList.length ∨ 5 ≤ (n + 12).primeFactorsList.length) →
    8 ∣ (n + 12).totient →
    n.totient % 8 = 4 →
    1 ≤ ((n + 12).primeFactors.filter fun r => Odd ((n + 12).factorization r)).card →
    p.Prime → q.Prime → p < q → p % 4 = 3 → q % 4 = 3 → 3 ≤ a →
    n = p ^ a * q →
    False

/-- `n = p^a * q^b` with both exponents at least two (and not both even), against three or more
primes in `n + 12`. -/
def H3 : Prop :=
  ∀ n p q a b : ℕ, Odd n → A n →
    3 ≤ (n + 12).primeFactors.card →
    4 ≤ (n + 12).primeFactorsList.length →
    (5 ≤ n.primeFactorsList.length ∨ 5 ≤ (n + 12).primeFactorsList.length) →
    8 ∣ (n + 12).totient →
    n.totient % 8 = 4 →
    1 ≤ (n.primeFactors.filter fun r => Odd (n.factorization r)).card →
    1 ≤ ((n + 12).primeFactors.filter fun r => Odd ((n + 12).factorization r)).card →
    p.Prime → q.Prime → p < q → p % 4 = 3 → q % 4 = 3 → 2 ≤ a → 2 ≤ b →
    n = p ^ a * q ^ b →
    False

section
namespace A056777TwoPrimes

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

/-- Data of the prime power `x^(e+1)`. With `u = x^e`: the number is `x u`, its totient is
`u (x-1)`, and its divisor sum is `x u + u + u'` with `(x-1) u' = u - 1`. -/
theorem pp_data {x : ℕ} (hx : x.Prime) (e : ℕ) :
    ∃ u' : ℤ, ((x:ℤ) - 1) * u' = (x:ℤ)^e - 1 ∧ 0 ≤ u' ∧
      ((σ 1 (x^(e+1)) : ℕ) : ℤ) = (x:ℤ) * (x:ℤ)^e + (x:ℤ)^e + u' ∧
      (((x^(e+1)).totient : ℕ) : ℤ) = (x:ℤ)^e * ((x:ℤ) - 1) := by
  have hx1 : (1:ℤ) ≤ x := by exact_mod_cast hx.one_lt.le
  have hx2 : (2:ℤ) ≤ x := by exact_mod_cast hx.two_le
  have hg := sigma_prime_pow_geom hx e
  have hz : ((σ 1 (x^(e+1)) : ℕ) : ℤ) * ((x:ℤ) - 1) + 1 = (x:ℤ)^(e+2) := by
    have h := congrArg (fun t : ℕ => (t:ℤ)) hg
    push_cast [show 1 ≤ x from hx.one_lt.le] at h
    exact h
  have hrel : ((x:ℤ) - 1) * (((σ 1 (x^(e+1)) : ℕ) : ℤ) - (x:ℤ) * (x:ℤ)^e - (x:ℤ)^e) = (x:ℤ)^e - 1 := by
    linear_combination hz
  refine ⟨((σ 1 (x^(e+1)) : ℕ) : ℤ) - (x:ℤ) * (x:ℤ)^e - (x:ℤ)^e, hrel, ?_, by ring, ?_⟩
  · have hpow : (1:ℤ) ≤ (x:ℤ)^e := one_le_pow₀ hx1
    by_contra hcon
    have hneg : ((σ 1 (x^(e+1)) : ℕ) : ℤ) - (x:ℤ) * (x:ℤ)^e - (x:ℤ)^e ≤ -1 := by omega
    have := mul_le_mul_of_nonneg_left hneg (by linarith : (0:ℤ) ≤ (x:ℤ) - 1)
    linarith
  · rw [Nat.totient_prime_pow hx (by omega : 0 < e + 1), Nat.add_sub_cancel]
    push_cast [show 1 ≤ x from hx.one_lt.le]
    ring

/-- A power is `1` or at least its base. -/
theorem pow_eq_one_or_le {x : ℤ} (hx : 1 ≤ x) (e : ℕ) : x ^ e = 1 ∨ x ≤ x ^ e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · left; simp
  · right; exact le_self_pow₀ hx (by omega)

/-- A number with at most two distinct prime factors and at least three prime factors counted
with multiplicity is a prime power or a product of two prime powers. -/
theorem shape_of_card_le_two {m : ℕ} (hm : m ≠ 0) (hcard : m.primeFactors.card ≤ 2)
    (hlen : 3 ≤ m.primeFactorsList.length) :
    (∃ p e : ℕ, p.Prime ∧ 3 ≤ e ∧ m = p ^ e) ∨
    (∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 1 ≤ a ∧ 1 ≤ b ∧ 3 ≤ a + b ∧
      m = p ^ a * q ^ b) := by
  have hprod := Nat.prod_primeFactors_pow_factorization hm
  have h012 : m.primeFactors.card = 0 ∨ m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 := by
    omega
  rcases h012 with h0 | h1 | h2
  · exfalso
    rw [Finset.card_eq_zero] at h0
    rw [h0, Finset.prod_empty] at hprod
    rw [hprod] at hlen
    simp at hlen
  · obtain ⟨p, hpf⟩ := Finset.card_eq_one.mp h1
    have hpm : p ∈ m.primeFactors := by rw [hpf]; exact Finset.mem_singleton_self p
    have hpp := Nat.prime_of_mem_primeFactors hpm
    rw [hpf, Finset.prod_singleton] at hprod
    obtain ⟨e, he⟩ : ∃ e, e = m.factorization p := ⟨_, rfl⟩
    rw [← he] at hprod
    have hl : m.primeFactorsList.length = e := by
      rw [hprod, hpp.primeFactorsList_pow, List.length_replicate]
    exact Or.inl ⟨p, e, hpp, by omega, hprod⟩
  · obtain ⟨p, q, hne, hpf⟩ := Finset.card_eq_two.mp h2
    have hpm : p ∈ m.primeFactors := by rw [hpf]; simp
    have hqm : q ∈ m.primeFactors := by rw [hpf]; simp
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hqp := Nat.prime_of_mem_primeFactors hqm
    have hpd := Nat.dvd_of_mem_primeFactors hpm
    have hqd := Nat.dvd_of_mem_primeFactors hqm
    rw [hpf, Finset.prod_pair hne] at hprod
    obtain ⟨a, ha⟩ : ∃ a, a = m.factorization p := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = m.factorization q := ⟨_, rfl⟩
    rw [← ha, ← hb] at hprod
    have ha1 : 1 ≤ a := by rw [ha]; exact hpp.factorization_pos_of_dvd hm hpd
    have hb1 : 1 ≤ b := by rw [hb]; exact hqp.factorization_pos_of_dvd hm hqd
    have hl := (Nat.perm_primeFactorsList_mul (pow_ne_zero a hpp.ne_zero)
      (pow_ne_zero b hqp.ne_zero)).length_eq
    rw [← hprod, hpp.primeFactorsList_pow, hqp.primeFactorsList_pow, List.length_append,
      List.length_replicate, List.length_replicate] at hl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr ⟨p, q, a, b, hpp, hqp, hlt, ha1, hb1, by omega, hprod⟩
    · exact Or.inr ⟨q, p, b, a, hqp, hpp, hgt, hb1, ha1, by omega, by rw [mul_comm, ← hprod]⟩

/-- A perfect square has no prime with odd exponent. -/
theorem no_odd_exponent_of_sq (t : ℕ) :
    ((t ^ 2).primeFactors.filter fun r => Odd ((t ^ 2).factorization r)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _ hodd
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hodd
  exact (Nat.not_odd_iff_even.mpr (even_two_mul _)) hodd

/-- For odd `m`, `2^ω(m)` divides `φ(m)`. -/
theorem two_pow_card_dvd_totient {m : ℕ} (ho : Odd m) : 2 ^ m.primeFactors.card ∣ m.totient := by
  have hprod := Nat.totient_mul_prod_primeFactors m
  have hoddp : ∀ p ∈ m.primeFactors, Odd p := fun p hp =>
    ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hodd_prod : Odd (∏ p ∈ m.primeFactors, p) :=
    Finset.prod_induction (fun p => p) Odd (fun _ _ ha hb => ha.mul hb) odd_one hoddp
  have hdvd : 2 ^ m.primeFactors.card ∣ ∏ p ∈ m.primeFactors, (p - 1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have h1 := Nat.odd_iff.mp (hoddp p hp)
    have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hmul : 2 ^ m.primeFactors.card ∣ m.totient * ∏ p ∈ m.primeFactors, p := by
    rw [hprod]; exact dvd_mul_of_dvd_right hdvd m
  exact (hodd_prod.coprime_two_left.pow_left _).dvd_of_dvd_mul_right hmul

/-- Case (i) of the header: `p + q - 1 = V k` and `r + s - 1 = U k` with `s ∣ V`, `q ∣ U`.
Here `U = q U1`, `V = s V1`. -/
theorem case_i {p q r s U1 V1 k : ℤ} (hp : 2 ≤ p) (hpq : p < q) (hr : 1 ≤ r) (hrs : r < s)
    (hU : U1 = 1 ∨ 4 ≤ U1) (hV : V1 = 1 ∨ 4 ≤ V1) (hk : 1 ≤ k)
    (h1 : p + q - 1 = s * V1 * k) (h2 : r + s - 1 = q * U1 * k) : False := by
  have hq : 0 < q := by linarith
  have hs : 0 < s := by linarith
  have hU1 : 1 ≤ U1 := by rcases hU with h | h <;> linarith
  have hV1 : 1 ≤ V1 := by rcases hV with h | h <;> linarith
  -- `U1 = 1`
  have hU' : U1 = 1 := by
    rcases hU with h | h
    · exact h
    · exfalso
      have h3 : 4 ≤ U1 * k := by nlinarith
      have h4 : q * 4 ≤ q * (U1 * k) := mul_le_mul_of_nonneg_left h3 hq.le
      have h5 : s ≤ s * (V1 * k) := by
        have : 1 ≤ V1 * k := by nlinarith
        nlinarith
      nlinarith
  have hV' : V1 = 1 := by
    rcases hV with h | h
    · exact h
    · exfalso
      have h3 : 4 ≤ V1 * k := by nlinarith
      have h4 : s * 4 ≤ s * (V1 * k) := mul_le_mul_of_nonneg_left h3 hs.le
      have h5 : q ≤ q * (U1 * k) := by
        have : 1 ≤ U1 * k := by nlinarith
        nlinarith
      nlinarith
  subst hU' hV'
  have hk1 : k = 1 := by
    by_contra hne
    have hk2 : 2 ≤ k := by omega
    have h3 : s * 2 ≤ s * k := mul_le_mul_of_nonneg_left hk2 hs.le
    have h4 : q * 2 ≤ q * k := mul_le_mul_of_nonneg_left hk2 hq.le
    nlinarith
  subst hk1
  linarith

/-- Cases (ii) and (iii) of the header when the smaller prime of the side with the repeated
larger prime is simple: that side is `p q^b` with `v = q^(b-1)`, `(q-1) v' = v - 1`, the other
side is `r^c s` with `w = r^(c-1)`, `(r-1) w' = w - 1`. The last hypothesis is the equality of
`σ + φ - 2·id` on the two sides. The quotient `k` is odd because `p + q - 1` is. -/
theorem case_E {p q r s v v' w w' k : ℤ} (hp : 2 ≤ p) (hpq : p + 2 ≤ q) (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hv' : 1 ≤ v') (hw' : w' = 1 ∨ 3 ≤ w') (hk : 1 ≤ k) (hkodd : k % 2 = 1)
    (hv : (q - 1) * v' = v - 1) (hw : (r - 1) * w' = w - 1)
    (h1 : p + q - 1 = w * k) (h2 : r + s - 1 = v * k)
    (hE : 2 * v + (p + 1) * v' = 2 * w + (s + 1) * w') : False := by
  have hw1 : 1 ≤ w' := by rcases hw' with h | h <;> linarith
  have hvq : q ≤ v := by nlinarith
  have hv0 : 0 < v := by linarith
  have hwr : r ≤ w := by nlinarith
  -- `(p + 1) v' ≤ v - 1`
  have hpv : (p + 1) * v' ≤ v - 1 := by
    rw [← hv]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  -- the `E` equation with `s` eliminated
  have hE' : v * k * w' + w' + w + 1 = 2 * v + (p + 1) * v' := by
    have hs' : s = v * k - r + 1 := by linarith
    rw [hs'] at hE
    linear_combination (-1 : ℤ) * hE + hw
  -- `k w' ≤ 2`
  have hkw : k * w' ≤ 2 := by
    by_contra hcon
    have h3 : 3 ≤ k * w' := by omega
    have h4 : v * 3 ≤ v * (k * w') := mul_le_mul_of_nonneg_left h3 hv0.le
    nlinarith
  have hk1 : k = 1 := by
    have hk2 : k ≤ 2 := by nlinarith
    omega
  subst hk1
  have hw'1 : w' = 1 := by
    rcases hw' with h | h
    · exact h
    · exfalso; nlinarith
  subst hw'1
  have hwr' : w = r := by linarith
  subst hwr'
  -- now `w + 2 = v + (p + 1) v'`, `w = p + q - 1`, `s = v - w + 1`
  nlinarith

/-- Cases (ii) and (iii) of the header when both primes of one side are repeated: that side is
`p q T · p q` with `T = p^(a-2) q^(b-2)`, the other side is `r w s` with `w = r^(c-1)` and `s`
simple. The equation is `n + 12 = m` (`t = 12`) or its mirror image (`t = -12`) after
substituting `s`. It forces `T = 1`: the first side is the square `(p q)^2`. -/
theorem case_SQ {p q r w k T t : ℤ} (hp5 : 5 ≤ p) (hpq : p < q) (hr5 : 5 ≤ r)
    (hpo : p % 2 = 1) (hqo : q % 2 = 1) (hro : r % 2 = 1)
    (hrp : r ≠ p) (hrq : r ≠ q) (hw : w = r ∨ r ^ 2 ≤ w) (hk : 1 ≤ k)
    (h1 : p + q - 1 = w * k) (hT : T = 1 ∨ p ≤ T) (ht : t = 12 ∨ t = -12)
    (h2 : p * q * T * (r * (p + q - 1) - p * q) = r * w * (r - 1) + t) : T = 1 := by
  have hT1 : 1 ≤ T := by rcases hT with h | h <;> linarith
  have hr25 : 25 ≤ r * r := mul_le_mul hr5 hr5 (by norm_num) (by linarith)
  have hw0 : r ≤ w := by
    rcases hw with h | h
    · exact h.ge
    · nlinarith only [h, hr25, hr5]
  have ht12 : -12 ≤ t ∧ t ≤ 12 := by rcases ht with h | h <;> constructor <;> linarith
  obtain ⟨W, hW⟩ : ∃ W : ℤ, W = r * (p + q - 1) - p * q := ⟨_, rfl⟩
  rw [← hW] at h2
  have hpq0 : 0 < p * q := mul_pos (by linarith) (by linarith)
  have hpqT : 0 < p * q * T := mul_pos hpq0 (by linarith)
  have hrw : 100 ≤ r * w * (r - 1) := by
    have h3 : 5 * 5 ≤ r * w := mul_le_mul hr5 (by linarith) (by norm_num) (by linarith)
    have h4 : 5 * 5 * 4 ≤ r * w * (r - 1) :=
      mul_le_mul h3 (by linarith) (by norm_num) (by linarith)
    linarith
  have hW1 : 1 ≤ W := by
    by_contra h
    have h0 : W ≤ 0 := by omega
    have : p * q * T * W ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpqT.le h0
    linarith
  have hwk : w ≤ w * k := le_mul_of_one_le_right (by linarith) hk
  have hTW : p * q * W ≤ p * q * T * W := by
    have h3 : 0 ≤ (T - 1) * (p * q * W) :=
      mul_nonneg (by linarith) (mul_nonneg hpq0.le (by linarith))
    linarith
  rcases lt_or_gt_of_ne hrp with hlt | hgt
  · -- `r < p < q`
    have hd1 : 2 ≤ p - r := by omega
    have hd2 : 2 ≤ q - r := by omega
    have hprod : 0 ≤ (p - r - 2) * (q - r - 2) := mul_nonneg (by linarith) (by linarith)
    have hwr : r = w := by
      rcases hw with h | h
      · exact h.symm
      · exfalso
        have h3 : r ^ 2 ≤ w * k := by linarith
        have h4 : 5 * r ≤ r ^ 2 := by nlinarith only [hr5]
        nlinarith only [hprod, h3, h4, hW, hW1, h1, hr5]
    subst hwr
    rcases hT with h | h
    · exact h
    · exfalso
      have h3 : p * q * p ≤ p * q * T := mul_le_mul_of_nonneg_left h hpq0.le
      have h4 : p * q * T ≤ p * q * T * W := le_mul_of_one_le_right hpqT.le hW1
      have h5 : r * r < p * q := mul_lt_mul'' hlt (by linarith) (by linarith) (by linarith)
      have h6 : r * r * r < p * q * p := mul_lt_mul'' h5 hlt (by positivity) (by linarith)
      linarith
  · rcases lt_or_gt_of_ne hrq with hlt2 | hgt2
    · -- `p < r < q`
      exfalso
      have h0 : 0 ≤ (r - p - 1) * (q - r - 1) := mul_nonneg (by linarith) (by linarith)
      have h4 : p * q * (r * (r - 1) + 1) ≤ p * q * W := by
        apply mul_le_mul_of_nonneg_left _ hpq0.le
        rw [hW]; linarith
      have h6 : r * w * (r - 1) ≤ r * (w * k) * (r - 1) := by
        have h7 : 0 ≤ r * (r - 1) := mul_nonneg (by linarith) (by linarith)
        have h8 := mul_le_mul_of_nonneg_left hwk h7
        linarith
      have h7 : (20 : ℤ) ≤ r * (r - 1) := by nlinarith only [hr5]
      have h8 : (24 : ℤ) ≤ (p - 1) * (q - 1) :=
        mul_le_mul (by linarith : (4:ℤ) ≤ p - 1) (by linarith : (6:ℤ) ≤ q - 1) (by norm_num) (by linarith)
      have h9 := mul_le_mul h7 h8 (by norm_num) (by linarith)
      rw [← h1] at h6
      linarith
    · -- `p < q < r`
      exfalso
      have hwr : r = w := by
        rcases hw with h | h
        · exact h.symm
        · exfalso
          have h4 : 5 * r ≤ r ^ 2 := by nlinarith only [hr5]
          linarith
      subst hwr
      have hk1 : k = 1 := by
        by_contra hne
        have hk2 : 2 ≤ k := by omega
        have := mul_le_mul_of_nonneg_left hk2 (by linarith : (0:ℤ) ≤ r)
        linarith
      subst hk1
      have h4 : r * (q - 1) + 1 ≤ W := by
        have h5 : 5 ≤ p * (r - q) :=
          le_trans (by norm_num) (mul_le_mul hp5 (by linarith : (1:ℤ) ≤ r - q) (by norm_num) (by linarith))
        rw [hW]; linarith
      have h5 : 4 * q ≤ p * (q - 1) := by
        have := mul_le_mul_of_nonneg_right hp5 (by linarith : (0:ℤ) ≤ q - 1)
        linarith
      have h6 : r < 2 * q := by linarith
      have h8 : p * q * (r * (q - 1) + 1) ≤ p * q * W := mul_le_mul_of_nonneg_left h4 hpq0.le
      have h9 : q * r * (4 * q) ≤ q * r * (p * (q - 1)) :=
        mul_le_mul_of_nonneg_left h5 (mul_nonneg (by linarith) (by linarith))
      have h10 : r * r < (2 * q) * (2 * q) := mul_lt_mul'' h6 h6 (by linarith) (by linarith)
      have h11 : r * (r * r) < r * ((2 * q) * (2 * q)) := mul_lt_mul_of_pos_left h10 (by linarith)
      linarith

/-- Case (iv) of the header: the sides are `p u q` and `r w s` with `u`, `w` powers of `p`, `r`
and `q`, `s` simple, and `r < p`. `h4` is `n + 12 = m` (`t = 12`) or its mirror image
(`t = -12`); `h6` is the equality of `σ + φ - 2·id`, combined with `h4`. The proof bounds the
exponents (`w = r`, `u = p` or `p^2`) and refutes the two remaining pairs. -/
theorem case_iv_gt {p q r u w k t : ℤ} (hr5 : 5 ≤ r) (hrp : r < p)
    (hpo : p % 2 = 1) (hro : r % 2 = 1) (ht : t = 12 ∨ t = -12)
    (hu : u = p ∨ u = p ^ 2 ∨ p ^ 3 ≤ u) (hw : w = r ∨ r ^ 2 ≤ w) (hk : 1 ≤ k)
    (hq : q = w * k - p + 1) (hqp : p < q)
    (h4 : u * w * k * (p - r) = (p - 1) * p * u - (r - 1) * r * w - t)
    (h6 : k * ((p - 1) * u - (r - 1) * w) = (p - r) * (p * u + r * w - 1) - t) : False := by
  have ht12 : -12 ≤ t ∧ t ≤ 12 := by rcases ht with h | h <;> constructor <;> linarith
  have hr25 : 25 ≤ r * r := mul_le_mul hr5 hr5 (by norm_num) (by linarith)
  have hp1 : 1 ≤ p ^ 2 := by nlinarith only [hrp, hr5]
  have hu0 : p ≤ u := by
    rcases hu with h | h | h
    · exact h.ge
    · nlinarith only [h, hrp, hr5]
    · nlinarith only [h, hp1, hrp, hr5]
  have hw0 : r ≤ w := by
    rcases hw with h | h
    · exact h.ge
    · nlinarith only [h, hr25, hr5]
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = p - r := ⟨_, rfl⟩
  have hd2 : 2 ≤ d := by omega
  have hpd : p = r + d := by linarith
  have hrw : 100 ≤ (r - 1) * r * w := by
    have h3 : 20 ≤ (r - 1) * r := by nlinarith only [hr5]
    have := mul_le_mul h3 (by linarith : (5:ℤ) ≤ w) (by norm_num) (by linarith)
    linarith
  -- (a) `w k d < p (p - 1)`
  have ha : w * k * d < p * (p - 1) := by
    have h : u * (w * k * d) < u * (p * (p - 1)) := by
      rw [hd]; linarith
    exact lt_of_mul_lt_mul_left h (by linarith)
  -- (b) `2 d ≤ p - 2`
  have hwk : 2 * p ≤ w * k := by linarith
  have hb : 2 * d ≤ p - 2 := by
    by_contra hcon
    have h3 : p - 1 ≤ 2 * d := by omega
    have h4 := mul_le_mul_of_nonneg_right hwk (by linarith : (0:ℤ) ≤ d)
    have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℤ) ≤ p)
    linarith
  -- (c) `w = r`
  have hwr : r = w := by
    rcases hw with h | h
    · exact h.symm
    · exfalso
      have h3 : r ^ 2 * d ≤ w * k * d := by
        have : r ^ 2 ≤ w * k := le_trans h (le_mul_of_one_le_right (by linarith) hk)
        exact mul_le_mul_of_nonneg_right this (by linarith)
      have h5 : d ≤ r - 2 := by linarith
      have hA : d * d ≤ (r - 2) * d := mul_le_mul_of_nonneg_right h5 (by linarith)
      have hB : 1 * (r * r - 3 * r + 3) ≤ (d - 1) * (r * r - 3 * r + 3) :=
        mul_le_mul_of_nonneg_right (by linarith) (by nlinarith only [hr5])
      have hC : 5 * r ≤ r * r := by nlinarith only [hr5]
      have hpp : p * (p - 1) = (r + d) * (r + d - 1) := by rw [hpd]
      nlinarith only [ha, h3, hA, hB, hC, hpp]
  subst hwr
  -- (d) `u < p^3`
  have hbr : 1 ≤ p * (p - 1) - r * k * d := by linarith
  have hd4 : u * (p * (p - 1) - r * k * d) = (r - 1) * r * r + t := by
    rw [hd]; linear_combination (-1 : ℤ) * h4
  have hup : u < p ^ 3 := by
    have h1 : u ≤ u * (p * (p - 1) - r * k * d) := le_mul_of_one_le_right (by linarith) hbr
    have h2 : (r - 1) * r * r + t < r ^ 3 := by nlinarith only [hr25, ht12.2]
    have h3 : r ^ 3 < p ^ 3 := pow_lt_pow_left₀ hrp (by linarith) (by norm_num)
    linarith
  rcases hu with hu1 | hu2 | hu3
  · -- `u = p`: then `k = 1`
    rw [hu1] at h4 h6
    have hk1 : (k - 1) * ((p - r) * ((p - 1) * (r - 1))) = 0 := by
      linear_combination h4 - h6
    have hne : (p - r) * ((p - 1) * (r - 1)) ≠ 0 := by
      have : 0 < (p - r) * ((p - 1) * (r - 1)) :=
        mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
      exact this.ne'
    have hk0 : k - 1 = 0 := by
      rcases mul_eq_zero.mp hk1 with h | h
      · exact h
      · exact absurd h hne
    have hk1' : k = 1 := by linarith
    rw [hk1'] at hq
    linarith
  · -- `u = p^2`
    rw [hu2] at h6
    have hDen : 0 < (p - 1) * p ^ 2 - (r - 1) * r := by nlinarith only [hrp, hr5, hp1]
    have hkey : (k - d) * ((p - 1) * p ^ 2 - (r - 1) * r) =
        d * (2 * r ^ 2 + p ^ 2 - r - 1) - t := by
      rw [hd]; linear_combination h6
    have hNum : 0 < d * (2 * r ^ 2 + p ^ 2 - r - 1) - t := by
      have h1 : 2 * (2 * r ^ 2 + p ^ 2 - r - 1) ≤ d * (2 * r ^ 2 + p ^ 2 - r - 1) :=
        mul_le_mul_of_nonneg_right hd2 (by nlinarith only [hr5, hp1])
      nlinarith only [h1, hr25, hp1, ht12.2, hr5]
    have hgap : d * (2 * r ^ 2 + p ^ 2 - r - 1) - t < (p - 1) * p ^ 2 - (r - 1) * r := by
      have hid : (p - 1) * p ^ 2 - (r - 1) * r - (d * (2 * r ^ 2 + p ^ 2 - r - 1) - t)
          = r * (r - 1) ^ 2 + (r - 1) * (d * (d - 1)) + t := by
        rw [hpd]; ring
      have h1 : 80 ≤ r * (r - 1) ^ 2 := by nlinarith only [hr5, hr25]
      have h2 : 0 ≤ (r - 1) * (d * (d - 1)) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
      linarith
    have hkd : 0 < k - d := by
      by_contra hcon
      have h0 : k - d ≤ 0 := by omega
      have := mul_nonpos_of_nonpos_of_nonneg h0 hDen.le
      linarith
    have : (p - 1) * p ^ 2 - (r - 1) * r ≤ (k - d) * ((p - 1) * p ^ 2 - (r - 1) * r) :=
      le_mul_of_one_le_left hDen.le (by linarith)
    linarith
  · linarith

/-- The shared prime 3 when 3 divides `n` exactly once: `n = 3 q^b`, `v0 = q^(b-2)`. The
equation `(q v0 - 2) s = q^2 v0 + 4` is impossible. -/
theorem case_N1 {q s v0 : ℤ} (hq5 : 5 ≤ q) (hqo : q % 2 = 1) (hv0 : v0 = 1 ∨ q ≤ v0)
    (h : (q * v0 - 2) * s = q ^ 2 * v0 + 4) : False := by
  have h' : (q * v0 - 2) * (s - q) = 2 * q + 4 := by linear_combination h
  rcases hv0 with h1 | h1
  · subst h1
    have h2 : (q - 2) * (s - q - 2) = 8 := by linear_combination h'
    have hj : 0 < s - q - 2 := by
      by_contra hcon
      have h0 : s - q - 2 ≤ 0 := by omega
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0:ℤ) ≤ q - 2) h0
      linarith
    have hq10 : q ≤ 10 := by
      by_contra hcon
      have h3 : (9:ℤ) ≤ q - 2 := by omega
      have := le_mul_of_one_le_right (by linarith : (0:ℤ) ≤ q - 2) (by linarith : (1:ℤ) ≤ s - q - 2)
      linarith
    have hq' : q = 5 ∨ q = 7 ∨ q = 9 := by omega
    rcases hq' with rfl | rfl | rfl <;> omega
  · have h2 : 23 ≤ q * v0 - 2 := by
      have := mul_le_mul hq5 (le_trans hq5 h1) (by norm_num) (by linarith)
      linarith
    have h3 : q * q ≤ q * v0 := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h4 : 5 * q ≤ q * q := mul_le_mul_of_nonneg_right hq5 (by linarith)
    have hj : 0 < s - q := by
      by_contra hcon
      have h0 : s - q ≤ 0 := by omega
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0:ℤ) ≤ q * v0 - 2) h0
      linarith
    have := le_mul_of_one_le_right (by linarith : (0:ℤ) ≤ q * v0 - 2) (by linarith : (1:ℤ) ≤ s - q)
    linarith

/-- The shared prime 3 when 3 divides `m` exactly once: `m = 3 s^d`, `z0 = s^(d-2)`. The
equation `(s z0 + 2) q + 4 = s^2 z0` forces `z0 = 1` and `q = s - 2`. -/
theorem case_N2 {q s z0 : ℤ} (hs5 : 5 ≤ s) (hz0 : z0 = 1 ∨ s ≤ z0)
    (h : (s * z0 + 2) * q + 4 = s ^ 2 * z0) : z0 = 1 ∧ q = s - 2 := by
  have h' : (s * z0 + 2) * (s - q) = 2 * s + 4 := by linear_combination (-1 : ℤ) * h
  rcases hz0 with h1 | h1
  · subst h1
    refine ⟨rfl, ?_⟩
    have h2 : (s + 2) * (s - q - 2) = 0 := by linear_combination h'
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  · exfalso
    have h3 : s * s ≤ s * z0 := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h4 : 5 * s ≤ s * s := mul_le_mul_of_nonneg_right hs5 (by linarith)
    have hj : 0 < s - q := by
      by_contra hcon
      have h0 : s - q ≤ 0 := by omega
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0:ℤ) ≤ s * z0 + 2) h0
      linarith
    have := le_mul_of_one_le_right (by linarith : (0:ℤ) ≤ s * z0 + 2) (by linarith : (1:ℤ) ≤ s - q)
    linarith

/-- The family `n = 3^a q`, `m = 3 (q+2)^2`, `3^(a-1) = q + 4` fails the sigma condition. -/
theorem case_N3 {q u u' : ℤ} (hq : 0 < q) (hu : u = q + 4) (hu' : 2 * u' = u - 1)
    (h : (3 * 1 + 1 + 0) * ((q + 2) * (q + 2) + (q + 2) + 1) = (3 * u + u + u') * (q + 1) + 12) :
    False := by
  subst hu
  have h2 : q ^ 2 + 4 * q + 3 = 0 := by linear_combination (-2 : ℤ) * h - (q + 1) * hu'
  nlinarith only [h2, hq]

/-- `n = p^a` against `m = l^k`: with `X = p^(a-1)` and `Y = l^(k-1)` the two equations have no
solution. The hypotheses `p` odd and `p ≠ 15` are needed: `(p, X, Y, l) = (18, 528, 156, 61)`
and `(15, 267, 39, 103)` are solutions. In the application `p` is an odd prime. -/
theorem case_A {p X Y l : ℤ} (hp3 : 3 ≤ p) (hpo : p % 2 = 1) (hp15 : p ≠ 15) (hX : p ^ 2 ≤ X)
    (hY : 2 ≤ Y) (h1 : (p - 1) * Y = X * (p - 13) + 12) (h2 : l * Y = p * X + 12) : False := by
  have hX9 : 9 ≤ X := by nlinarith only [hX, hp3]
  have hlhs : 0 < (p - 1) * Y := mul_pos (by linarith) (by linarith)
  by_cases hp11 : p ≤ 11
  · have h3 : X * (p - 13) ≤ X * (-2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  · by_cases hp13 : p = 13
    · subst hp13
      linarith
    · have hp17 : 17 ≤ p := by omega
      have hl : l * (X * (p - 13) + 12) = (p - 1) * (p * X + 12) := by
        linear_combination (p - 1) * h2 - l * h1
      have hkey : (156 - (p - 13) * (l - p - 12)) * ((p - 13) * X + 12) = 156 * (p - 1) := by
        linear_combination (-(p - 13)) * hl
      have hpos : 0 < (p - 13) * X + 12 := by
        have := mul_nonneg (by linarith : (0:ℤ) ≤ p - 13) (by linarith : (0:ℤ) ≤ X)
        linarith
      have hfac : 1 ≤ 156 - (p - 13) * (l - p - 12) := by
        by_contra hcon
        have h0 : 156 - (p - 13) * (l - p - 12) ≤ 0 := by omega
        have := mul_nonpos_of_nonpos_of_nonneg h0 hpos.le
        linarith
      have hle : (p - 13) * X + 12 ≤ 156 * (p - 1) := by
        have := le_mul_of_one_le_left hpos.le hfac
        linarith
      have hp20 : p ≤ 20 := by
        by_contra hcon
        have hp21 : 21 ≤ p := by omega
        have h3 : (p - 13) * p ^ 2 ≤ (p - 13) * X := mul_le_mul_of_nonneg_left hX (by linarith)
        have h4 : 441 ≤ p ^ 2 := by nlinarith only [hp21]
        have h5 : 8 * p ^ 2 ≤ (p - 13) * p ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        nlinarith only [h3, h4, h5, hle, hp21]
      have hp' : p = 17 ∨ p = 19 := by omega
      rcases hp' with rfl | rfl
      · norm_num at hkey hfac hX hpos
        have h4 : 4 ≤ 156 - 4 * (l - 17 - 12) := by omega
        have := mul_le_mul_of_nonneg_right h4 hpos.le
        linarith
      · norm_num at hkey hfac hX hpos
        have h4 : 6 ≤ 156 - 6 * (l - 19 - 12) := by omega
        have := mul_le_mul_of_nonneg_right h4 hpos.le
        linarith

/-- Case (ii) of the header: the larger prime of the first side is repeated (`v = Q^(b+1)`), the
larger prime `S` of the second side is simple (`w = R^(c+1)`). With the two sides exchanged and
`t = -12` this is case (iii). -/
theorem shape_ii {P Q R S u v w u' v' w' k t : ℤ} {a b c : ℕ}
    (hP5 : 5 ≤ P) (hPQ : P < Q) (hR5 : 5 ≤ R) (hS : 1 ≤ S)
    (hPo : P % 2 = 1) (hQo : Q % 2 = 1) (hRo : R % 2 = 1)
    (hPR : P ≠ R) (hQR : Q ≠ R)
    (hu : u = P ^ a) (hv : v = Q ^ (b + 1)) (hw : w = R ^ (c + 1))
    (hsq : ¬ (a = 1 ∧ b = 0)) (ht : t = 12 ∨ t = -12)
    (hu' : (P - 1) * u' = u - 1) (hv' : (Q - 1) * v' = v - 1) (hw' : (R - 1) * w' = w - 1)
    (hk1 : P + Q - 1 = w * k) (hk2 : R + S - 1 = u * v * k) (hk : 1 ≤ k)
    (hJ1 : R * w * S = P * u * (Q * v) + t)
    (hE3 : 2 * u * v + (P + 1) * u * v' + (Q + 1) * u' * v + u' * v' = 2 * w + (S + 1) * w') :
    False := by
  have hQ1 : (1:ℤ) ≤ Q := by linarith
  have hP1 : (1:ℤ) ≤ P := by linarith
  have hR1 : (1:ℤ) ≤ R := by linarith
  -- `v = Q v₁`, `w = R w₁`
  obtain ⟨v1, hv1⟩ : ∃ v1 : ℤ, v1 = Q ^ b := ⟨_, rfl⟩
  have hvv : v = Q * v1 := by rw [hv, hv1]; ring
  have hv1pos : 1 ≤ v1 := by rw [hv1]; exact one_le_pow₀ hQ1
  obtain ⟨w1, hw1⟩ : ∃ w1 : ℤ, w1 = R ^ c := ⟨_, rfl⟩
  have hww : w = R * w1 := by rw [hw, hw1]; ring
  have hw1pos : 1 ≤ w1 := by rw [hw1]; exact one_le_pow₀ hR1
  have hw1' : w1 = 1 ∨ R ≤ w1 := by rw [hw1]; exact pow_eq_one_or_le hR1 c
  have hwR : w = R ∨ R ^ 2 ≤ w := by
    rcases hw1' with h | h
    · left; rw [hww, h]; ring
    · right; rw [hww]; nlinarith only [h, hR5]
  -- `k` is odd
  have hkodd : k % 2 = 1 := by
    by_contra hcon
    obtain ⟨j, hj⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
    have h2 : P + Q - 1 = 2 * (w * j) := by rw [hk1, hj]; ring
    omega
  rcases Nat.eq_zero_or_pos a with ha0 | hapos
  · -- `a = 0`: the smaller prime of the first side is simple
    subst ha0
    have hu1 : u = 1 := by rw [hu]; simp
    subst hu1
    have hu'0 : u' = 0 := by
      have h : (P - 1) * u' = 0 := by rw [hu']; ring
      rcases mul_eq_zero.mp h with h1 | h1
      · exfalso; linarith
      · exact h1
    subst hu'0
    have hv'1 : 1 ≤ v' := by
      by_contra hcon
      have h0 : v' ≤ 0 := by omega
      have h1 := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0:ℤ) ≤ Q - 1) h0
      have h2 : Q ≤ v := by rw [hvv]; exact le_mul_of_one_le_right (by linarith) hv1pos
      linarith
    have hw'13 : w' = 1 ∨ 3 ≤ w' := by
      rcases hwR with h | h
      · left
        have h1 : (R - 1) * (w' - 1) = 0 := by rw [h] at hw'; linear_combination hw'
        rcases mul_eq_zero.mp h1 with h2 | h2
        · exfalso; linarith
        · linarith
      · right
        by_contra hcon
        have h0 : w' ≤ 2 := by omega
        have h1 := mul_le_mul_of_nonneg_left h0 (by linarith : (0:ℤ) ≤ R - 1)
        nlinarith only [h1, hw', h, hR5]
    exact case_E (by linarith) (by omega) (by linarith) hS hv'1 hw'13 hk hkodd hv' hw' hk1
      (by linear_combination hk2) (by linear_combination hE3)
  · -- `a ≥ 1`: both primes of the first side are repeated
    obtain ⟨a1, rfl⟩ : ∃ a1, a = a1 + 1 := ⟨a - 1, by omega⟩
    obtain ⟨u1, hu1⟩ : ∃ u1 : ℤ, u1 = P ^ a1 := ⟨_, rfl⟩
    have huu : u = P * u1 := by rw [hu, hu1]; ring
    have hu1pos : 1 ≤ u1 := by rw [hu1]; exact one_le_pow₀ hP1
    have hT : P ≤ u1 * v1 := by
      rcases Nat.eq_zero_or_pos a1 with h | h
      · rcases Nat.eq_zero_or_pos b with h' | h'
        · exact absurd ⟨by omega, h'⟩ hsq
        · have h1 : Q ≤ v1 := by rw [hv1]; exact le_self_pow₀ hQ1 (by omega)
          have h2 : v1 ≤ u1 * v1 := le_mul_of_one_le_left (by linarith) hu1pos
          linarith
      · have h1 : P ≤ u1 := by rw [hu1]; exact le_self_pow₀ hP1 (by omega)
        have h2 : u1 ≤ u1 * v1 := le_mul_of_one_le_right (by linarith) hv1pos
        linarith
    have h2 : P * Q * (u1 * v1) * (R * (P + Q - 1) - P * Q) = R * w * (R - 1) + t := by
      rw [huu, hvv] at hJ1 hk2
      linear_combination hJ1 - R * w * hk2 + R * (P * u1) * (Q * v1) * hk1
    have hT1 := case_SQ hP5 hPQ hR5 hPo hQo hRo hPR.symm hQR.symm hwR hk hk1 (Or.inr hT) ht h2
    linarith

/-- Four distinct primes, all at least 5: cases (i) to (iv) of the header, over the integers.
`u, v, w, z` are the powers `P^a, Q^b, R^c, S^d` (exponents one less than in `n`, `m`), and
`u', v', w', z'` come from `pp_data`. -/
theorem coprime_case {P Q R S u v w z u' v' w' z' k : ℤ} {a b c d : ℕ}
    (hP5 : 5 ≤ P) (hPQ : P < Q) (hR5 : 5 ≤ R) (hRS : R < S)
    (hPo : P % 2 = 1) (hQo : Q % 2 = 1) (hRo : R % 2 = 1) (hSo : S % 2 = 1)
    (hPR : P ≠ R) (hPS : P ≠ S) (hQR : Q ≠ R)
    (hu : u = P ^ a) (hv : v = Q ^ b) (hw : w = R ^ c) (hz : z = S ^ d)
    (hab : 1 ≤ a + b) (hcd : 1 ≤ c + d)
    (hsqn : ¬ (a = 1 ∧ b = 1)) (hsqm : ¬ (c = 1 ∧ d = 1))
    (hu' : (P - 1) * u' = u - 1) (hv' : (Q - 1) * v' = v - 1)
    (hw' : (R - 1) * w' = w - 1) (hz' : (S - 1) * z' = z - 1)
    (hk1 : P + Q - 1 = w * z * k) (hk2 : R + S - 1 = u * v * k) (hk : 1 ≤ k)
    (hJ1 : R * w * (S * z) = P * u * (Q * v) + 12)
    (hE3 : 2 * u * v + (P + 1) * u * v' + (Q + 1) * u' * v + u' * v'
      = 2 * w * z + (R + 1) * w * z' + (S + 1) * w' * z + w' * z') : False := by
  have hP1 : (1:ℤ) ≤ P := by linarith
  have hQ1 : (1:ℤ) ≤ Q := by linarith
  have hR1 : (1:ℤ) ≤ R := by linarith
  have hS1 : (1:ℤ) ≤ S := by linarith
  have hupos : 1 ≤ u := by rw [hu]; exact one_le_pow₀ hP1
  have hvpos : 1 ≤ v := by rw [hv]; exact one_le_pow₀ hQ1
  have hwpos : 1 ≤ w := by rw [hw]; exact one_le_pow₀ hR1
  have hzpos : 1 ≤ z := by rw [hz]; exact one_le_pow₀ hS1
  rcases Nat.eq_zero_or_pos b with hb0 | hbpos
  · -- `b = 0`: `v = 1`, `v' = 0`
    subst hb0
    have hv1 : v = 1 := by rw [hv]; simp
    subst hv1
    have hv'0 : v' = 0 := by
      have h : (Q - 1) * v' = 0 := by rw [hv']; ring
      rcases mul_eq_zero.mp h with h1 | h1
      · exfalso; linarith
      · exact h1
    subst hv'0
    obtain ⟨a1, rfl⟩ : ∃ a1, a = a1 + 1 := ⟨a - 1, by omega⟩
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · -- shape (iv): `d = 0`, `z = 1`, `z' = 0`
      subst hd0
      have hz1 : z = 1 := by rw [hz]; simp
      subst hz1
      have hz'0 : z' = 0 := by
        have h : (S - 1) * z' = 0 := by rw [hz']; ring
        rcases mul_eq_zero.mp h with h1 | h1
        · exfalso; linarith
        · exact h1
      subst hz'0
      obtain ⟨c1, rfl⟩ : ∃ c1, c = c1 + 1 := ⟨c - 1, by omega⟩
      have hQe : Q = w * k - P + 1 := by linear_combination hk1
      have hSe : S = u * k - R + 1 := by linear_combination hk2
      have h4 : u * w * k * (P - R) = (P - 1) * P * u - (R - 1) * R * w - 12 := by
        rw [hQe, hSe] at hJ1
        linear_combination (-1 : ℤ) * hJ1
      have h6 : k * ((P - 1) * u - (R - 1) * w) = (P - R) * (P * u + R * w - 1) - 12 := by
        rw [hQe, hSe] at hE3
        linear_combination h4 + (P - 1) * (R - 1) * hE3 - (R - 1) * (w * k - P + 2) * hu'
          + (P - 1) * (u * k - R + 2) * hw'
      -- the shapes of `u` and `w`
      obtain ⟨u1, hu1⟩ : ∃ u1 : ℤ, u1 = P ^ a1 := ⟨_, rfl⟩
      have huu : u = P * u1 := by rw [hu, hu1]; ring
      obtain ⟨w1, hw1⟩ : ∃ w1 : ℤ, w1 = R ^ c1 := ⟨_, rfl⟩
      have hww : w = R * w1 := by rw [hw, hw1]; ring
      have hu3 : u = P ∨ u = P ^ 2 ∨ P ^ 3 ≤ u := by
        rcases Nat.eq_zero_or_pos a1 with h | h
        · left; rw [hu, h]; simp
        · rcases Nat.eq_zero_or_pos (a1 - 1) with h' | h'
          · right; left; rw [hu]; congr 1; omega
          · right; right; rw [hu]; exact pow_le_pow_right₀ hP1 (by omega)
      have hw3 : w = R ∨ w = R ^ 2 ∨ R ^ 3 ≤ w := by
        rcases Nat.eq_zero_or_pos c1 with h | h
        · left; rw [hw, h]; simp
        · rcases Nat.eq_zero_or_pos (c1 - 1) with h' | h'
          · right; left; rw [hw]; congr 1; omega
          · right; right; rw [hw]; exact pow_le_pow_right₀ hR1 (by omega)
      have hR25 : 25 ≤ R ^ 2 := by nlinarith only [hR5]
      have hP25 : 25 ≤ P ^ 2 := by nlinarith only [hP5]
      rcases lt_or_gt_of_ne hPR with hlt | hgt
      · -- `P < R`: the mirror image
        have hu2 : u = P ∨ P ^ 2 ≤ u := by
          rcases hu3 with h | h | h
          · exact Or.inl h
          · exact Or.inr h.ge
          · right; nlinarith only [h, hP5, hP25]
        exact case_iv_gt (t := -12) (q := S) hP5 hlt hRo hPo (Or.inr rfl) hw3 hu2 hk hSe hRS
          (by linear_combination (-1 : ℤ) * h4) (by linear_combination (-1 : ℤ) * h6)
      · -- `R < P`
        have hw2 : w = R ∨ R ^ 2 ≤ w := by
          rcases hw3 with h | h | h
          · exact Or.inl h
          · exact Or.inr h.ge
          · right; nlinarith only [h, hR5, hR25]
        exact case_iv_gt (t := 12) (q := Q) hR5 hgt hPo hRo (Or.inl rfl) hu3 hw2 hk hQe hPQ h4 h6
    · -- shape (iii): `d ≥ 1`; shape (ii) with the two sides exchanged
      obtain ⟨d1, rfl⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
      exact shape_ii (t := -12) (a := c) (b := d1) (c := a1) hR5 hRS hP5 hQ1 hRo hSo hPo
        hPR.symm hPS.symm hw hz hu (fun h => hsqm ⟨h.1, by omega⟩) (Or.inr rfl) hw' hz' hu'
        (by linear_combination hk2) (by linear_combination hk1) hk
        (by linear_combination (-1 : ℤ) * hJ1) (by linear_combination (-1 : ℤ) * hE3)
  · obtain ⟨b1, rfl⟩ : ∃ b1, b = b1 + 1 := ⟨b - 1, by omega⟩
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · -- shape (ii): `d = 0`, `z = 1`, `z' = 0`
      subst hd0
      have hz1 : z = 1 := by rw [hz]; simp
      subst hz1
      have hz'0 : z' = 0 := by
        have h : (S - 1) * z' = 0 := by rw [hz']; ring
        rcases mul_eq_zero.mp h with h1 | h1
        · exfalso; linarith
        · exact h1
      subst hz'0
      obtain ⟨c1, rfl⟩ : ∃ c1, c = c1 + 1 := ⟨c - 1, by omega⟩
      exact shape_ii (t := 12) (a := a) (b := b1) (c := c1) hP5 hPQ hR5 hS1 hPo hQo hRo
        hPR hQR hu hv hw (fun h => hsqn ⟨h.1, by omega⟩) (Or.inl rfl) hu' hv' hw'
        (by linear_combination hk1) hk2 hk
        (by linear_combination hJ1) (by linear_combination hE3)
    · -- shape (i): both larger primes repeated
      obtain ⟨d1, rfl⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
      obtain ⟨v1, hv1⟩ : ∃ v1 : ℤ, v1 = Q ^ b1 := ⟨_, rfl⟩
      have hvv : v = Q * v1 := by rw [hv, hv1]; ring
      obtain ⟨z1, hz1⟩ : ∃ z1 : ℤ, z1 = S ^ d1 := ⟨_, rfl⟩
      have hzz : z = S * z1 := by rw [hz, hz1]; ring
      have hv1pos : 1 ≤ v1 := by rw [hv1]; exact one_le_pow₀ hQ1
      have hz1pos : 1 ≤ z1 := by rw [hz1]; exact one_le_pow₀ hS1
      have hU : u * v1 = 1 ∨ 4 ≤ u * v1 := by
        rcases (by rw [hu]; exact pow_eq_one_or_le hP1 a : u = 1 ∨ P ≤ u) with h | h
        · rcases (by rw [hv1]; exact pow_eq_one_or_le hQ1 b1 : v1 = 1 ∨ Q ≤ v1) with h' | h'
          · left; rw [h, h']; ring
          · right; rw [h]; linarith
        · right
          have := le_mul_of_one_le_right (by linarith : (0:ℤ) ≤ u) hv1pos
          linarith
      have hV : w * z1 = 1 ∨ 4 ≤ w * z1 := by
        rcases (by rw [hw]; exact pow_eq_one_or_le hR1 c : w = 1 ∨ R ≤ w) with h | h
        · rcases (by rw [hz1]; exact pow_eq_one_or_le hS1 d1 : z1 = 1 ∨ S ≤ z1) with h' | h'
          · left; rw [h, h']; ring
          · right; rw [h]; linarith
        · right
          have := le_mul_of_one_le_right (by linarith : (0:ℤ) ≤ w) hz1pos
          linarith
      exact case_i (by linarith) hPQ hR1 hRS hU hV hk
        (by rw [hk1, hzz]; ring) (by rw [hk2, hvv]; ring)

/-- The shared prime 3: `n = 3^(a+1) Q^(b+1)`, `m = 3^(c+1) S^(d+1)`, over the integers. -/
theorem three_case {Q S u v w z u' v' w' z' : ℤ} {a b c d : ℕ}
    (hQ5 : 5 ≤ Q) (hS5 : 5 ≤ S) (hQo : Q % 2 = 1)
    (hu : u = 3 ^ a) (hv : v = Q ^ b) (hw : w = 3 ^ c) (hz : z = S ^ d)
    (hab : 1 ≤ a + b) (hcd : 1 ≤ c + d) (hac : a = 0 ∨ c = 0)
    (hu' : (3 - 1) * u' = u - 1) (hv' : (Q - 1) * v' = v - 1)
    (hw' : (3 - 1) * w' = w - 1) (hz' : (S - 1) * z' = z - 1)
    (hJ1 : 3 * w * (S * z) = 3 * u * (Q * v) + 12)
    (hJ2 : (w * (3 - 1)) * (z * (S - 1)) = (u * (3 - 1)) * (v * (Q - 1)) + 12)
    (hJ3 : (3 * w + w + w') * (S * z + z + z') = (3 * u + u + u') * (Q * v + v + v') + 12) :
    False := by
  have hQ1 : (1:ℤ) ≤ Q := by linarith
  have hS1 : (1:ℤ) ≤ S := by linarith
  have hupos : 1 ≤ u := by rw [hu]; exact one_le_pow₀ (by norm_num)
  have hV : w * z = u * v - 2 := by
    have h6 : 6 * (w * z) = 6 * (u * v - 2) := by linear_combination 2 * hJ1 - 3 * hJ2
    linarith
  have hQS : u * v * Q + 4 = w * z * S := by
    have h3 : 3 * (w * z * S) = 3 * (u * v * Q + 4) := by linear_combination hJ1
    linarith
  rcases hac with ha0 | hc0
  · -- `3 ∥ n`
    subst ha0
    have hu1 : u = 1 := by rw [hu]; simp
    subst hu1
    obtain ⟨b1, rfl⟩ : ∃ b1, b = b1 + 1 := ⟨b - 1, by omega⟩
    obtain ⟨v0, hv0⟩ : ∃ v0 : ℤ, v0 = Q ^ b1 := ⟨_, rfl⟩
    have hvv : v = Q * v0 := by rw [hv, hv0]; ring
    have hv0' : v0 = 1 ∨ Q ≤ v0 := by rw [hv0]; exact pow_eq_one_or_le hQ1 b1
    refine case_N1 (s := S) hQ5 hQo hv0' ?_
    rw [hV, hvv] at hQS
    linear_combination (-1 : ℤ) * hQS
  · -- `3 ∥ m`
    subst hc0
    have hw1 : w = 1 := by rw [hw]; simp
    subst hw1
    have hw'0 : w' = 0 := by linarith
    subst hw'0
    obtain ⟨d1, rfl⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
    obtain ⟨z0, hz0⟩ : ∃ z0 : ℤ, z0 = S ^ d1 := ⟨_, rfl⟩
    have hzz : z = S * z0 := by rw [hz, hz0]; ring
    have hz0' : z0 = 1 ∨ S ≤ z0 := by rw [hz0]; exact pow_eq_one_or_le hS1 d1
    have huv : u * v = z + 2 := by linarith
    obtain ⟨hz01, hQS2⟩ := case_N2 (q := Q) hS5 hz0' (by
      rw [huv, hzz] at hQS
      linear_combination hQS)
    rw [hz01, mul_one] at hzz
    subst hzz
    have hSQ : z = Q + 2 := by linarith
    subst hSQ
    -- `b = 0`
    have hb0 : b = 0 := by
      by_contra hne
      obtain ⟨b1, rfl⟩ : ∃ b1, b = b1 + 1 := ⟨b - 1, by omega⟩
      obtain ⟨v1, hv1⟩ : ∃ v1 : ℤ, v1 = Q ^ b1 := ⟨_, rfl⟩
      have hvv : v = Q * v1 := by rw [hv, hv1]; ring
      have hv1pos : 1 ≤ v1 := by rw [hv1]; exact one_le_pow₀ hQ1
      have h4 : Q * (u * v1 - 1) = 4 := by rw [hvv] at huv; linear_combination huv
      have h5 : 1 ≤ u * v1 := one_le_mul_of_one_le_of_one_le hupos hv1pos
      rcases (by omega : u * v1 - 1 = 0 ∨ 1 ≤ u * v1 - 1) with h | h
      · rw [h] at h4; linarith
      · have := le_mul_of_one_le_right (by linarith : (0:ℤ) ≤ Q) h
        linarith
    subst hb0
    have hv1 : v = 1 := by rw [hv]; simp
    subst hv1
    have hv'0 : v' = 0 := by
      have h : (Q - 1) * v' = 0 := by rw [hv']; ring
      rcases mul_eq_zero.mp h with h1 | h1
      · exfalso; linarith
      · exact h1
    subst hv'0
    have hz'1 : z' = 1 := by
      have h : (Q + 2 - 1) * (z' - 1) = 0 := by linear_combination hz'
      rcases mul_eq_zero.mp h with h1 | h1
      · exfalso; linarith
      · linarith
    subst hz'1
    exact case_N3 (q := Q) (u := u) (u' := u') (by linarith) (by linarith) (by linarith)
      (by linear_combination hJ3)

/-- Totient and divisor sum of `p^(a+1) q^(b+1)` for distinct primes, as integers. -/
theorem two_prime_data {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (a b : ℕ) :
    ∃ u' v' : ℤ, ((p:ℤ) - 1) * u' = (p:ℤ)^a - 1 ∧ 0 ≤ u' ∧
      ((q:ℤ) - 1) * v' = (q:ℤ)^b - 1 ∧ 0 ≤ v' ∧
      ((σ 1 (p^(a+1) * q^(b+1)) : ℕ) : ℤ) =
        ((p:ℤ) * (p:ℤ)^a + (p:ℤ)^a + u') * ((q:ℤ) * (q:ℤ)^b + (q:ℤ)^b + v') ∧
      (((p^(a+1) * q^(b+1)).totient : ℕ) : ℤ) =
        ((p:ℤ)^a * ((p:ℤ) - 1)) * ((q:ℤ)^b * ((q:ℤ) - 1)) := by
  obtain ⟨u', hu1, hu2, hu3, hu4⟩ := pp_data hp a
  obtain ⟨v', hv1, hv2, hv3, hv4⟩ := pp_data hq b
  have hcop : Nat.Coprime (p^(a+1)) (q^(b+1)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).mpr hpq)
  refine ⟨u', v', hu1, hu2, hv1, hv2, ?_, ?_⟩
  · rw [isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.cast_mul, hu3, hv3]
  · rw [Nat.totient_mul hcop, Nat.cast_mul, hu4, hv4]

/-- If 3 divides a product of two prime powers, one of the primes is 3. -/
theorem three_dvd_two_pow {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (h : 3 ∣ p ^ a * q ^ b) :
    p = 3 ∨ q = 3 := by
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h1 | h1
  · left
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow h1)).symm
  · right
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
      (Nat.prime_three.dvd_of_dvd_pow h1)).symm

/-- Two distinct primes on both sides: there is no pair `n`, `n + 12` with both jump conditions
in which neither side is a square of the form `(p q)^2`. -/
theorem two_vs_two {n p q r s a b c d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p < q) (hrs : r < s)
    (hn : n = p ^ (a + 1) * q ^ (b + 1)) (hm : n + 12 = r ^ (c + 1) * s ^ (d + 1))
    (hab : 1 ≤ a + b) (hcd : 1 ≤ c + d) (hno : Odd n)
    (hφ : (n + 12).totient = n.totient + 12) (hσ : σ 1 (n + 12) = σ 1 n + 12)
    (hsqn : ¬ (a = 1 ∧ b = 1)) (hsqm : ¬ (c = 1 ∧ d = 1)) : False := by
  have hmo : Odd (n + 12) := by rw [Nat.odd_iff] at hno ⊢; omega
  have hpn : p ∣ n := by rw [hn]; exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _
  have hqn : q ∣ n := by rw [hn]; exact Dvd.dvd.mul_left (dvd_pow_self q (by omega)) _
  have hrm : r ∣ n + 12 := by rw [hm]; exact Dvd.dvd.mul_right (dvd_pow_self r (by omega)) _
  have hsm : s ∣ n + 12 := by rw [hm]; exact Dvd.dvd.mul_left (dvd_pow_self s (by omega)) _
  have hpo := Nat.odd_iff.mp (hno.of_dvd_nat hpn)
  have hqo := Nat.odd_iff.mp (hno.of_dvd_nat hqn)
  have hro := Nat.odd_iff.mp (hmo.of_dvd_nat hrm)
  have hso := Nat.odd_iff.mp (hmo.of_dvd_nat hsm)
  have hp2 := hp.two_le
  have hr2 := hr.two_le
  -- an odd number that is at least 5 cannot divide both sides
  have hcommon : ∀ x : ℕ, 5 ≤ x → x % 2 = 1 → x ∣ n → x ∣ n + 12 → False := by
    intro x hx5 hxo hxn hxm
    have h12 : x ∣ 12 := (Nat.dvd_add_right hxn).mp hxm
    have hle := Nat.le_of_dvd (by norm_num) h12
    obtain ⟨j, hj⟩ := h12
    interval_cases x <;> omega
  -- integer data
  obtain ⟨u', v', hu', -, hv', -, hσn, hφn⟩ := two_prime_data hp hq hpq.ne a b
  obtain ⟨w', z', hw', -, hz', -, hσm, hφm⟩ := two_prime_data hr hs hrs.ne c d
  rw [← hn] at hσn hφn
  rw [← hm] at hσm hφm
  have hnz : (n:ℤ) = (p:ℤ) ^ (a + 1) * (q:ℤ) ^ (b + 1) := by exact_mod_cast hn
  have hmz : (n:ℤ) + 12 = (r:ℤ) ^ (c + 1) * (s:ℤ) ^ (d + 1) := by exact_mod_cast hm
  have hφz : (((n + 12).totient : ℕ) : ℤ) = ((n.totient : ℕ) : ℤ) + 12 := by exact_mod_cast hφ
  have hσz : ((σ 1 (n + 12) : ℕ) : ℤ) = ((σ 1 n : ℕ) : ℤ) + 12 := by exact_mod_cast hσ
  rw [hφm, hφn] at hφz
  rw [hσm, hσn] at hσz
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = (p:ℤ) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = (q:ℤ) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = (r:ℤ) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℤ, S = (s:ℤ) := ⟨_, rfl⟩
  rw [← hP] at hu' hnz hφz hσz
  rw [← hQ] at hv' hnz hφz hσz
  rw [← hR] at hw' hmz hφz hσz
  rw [← hS] at hz' hmz hφz hσz
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = P ^ a := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = Q ^ b := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℤ, w = R ^ c := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = S ^ d := ⟨_, rfl⟩
  rw [← hu] at hu' hφz hσz
  rw [← hv] at hv' hφz hσz
  rw [← hw] at hw' hφz hσz
  rw [← hz] at hz' hφz hσz
  have hJ1 : R * w * (S * z) = P * u * (Q * v) + 12 := by
    rw [hu, hv, hw, hz]
    rw [hnz] at hmz
    linear_combination (-1 : ℤ) * hmz
  have hE1 : u * v * (P + Q - 1) = w * z * (R + S - 1) := by
    linear_combination hφz - hJ1
  have hE3 : 2 * u * v + (P + 1) * u * v' + (Q + 1) * u' * v + u' * v'
      = 2 * w * z + (R + 1) * w * z' + (S + 1) * w' * z + w' * z' := by
    linear_combination 2 * hJ1 - hφz - hσz
  -- sizes and parities as integers
  have hPo : P % 2 = 1 := by rw [hP]; exact_mod_cast hpo
  have hQo : Q % 2 = 1 := by rw [hQ]; exact_mod_cast hqo
  have hRo : R % 2 = 1 := by rw [hR]; exact_mod_cast hro
  have hSo : S % 2 = 1 := by rw [hS]; exact_mod_cast hso
  have hPQ : P < Q := by rw [hP, hQ]; exact_mod_cast hpq
  have hRS : R < S := by rw [hR, hS]; exact_mod_cast hrs
  by_cases h3 : 3 ∣ n
  · -- the shared prime 3
    have h3m : 3 ∣ n + 12 := by omega
    have hp3 : p = 3 := by
      rcases three_dvd_two_pow hp hq (hn ▸ h3) with h | h
      · exact h
      · omega
    have hr3 : r = 3 := by
      rcases three_dvd_two_pow hr hs (hm ▸ h3m) with h | h
      · exact h
      · omega
    have hac : a = 0 ∨ c = 0 := by
      by_contra hcon
      have ha1 : 2 ≤ a + 1 := by omega
      have hc1 : 2 ≤ c + 1 := by omega
      have h9n : 9 ∣ n := by
        rw [hn, hp3]
        exact Dvd.dvd.mul_right (pow_dvd_pow 3 ha1) _
      have h9m : 9 ∣ n + 12 := by
        rw [hm, hr3]
        exact Dvd.dvd.mul_right (pow_dvd_pow 3 hc1) _
      omega
    have hP3 : P = 3 := by rw [hP, hp3]; norm_num
    have hR3 : R = 3 := by rw [hR, hr3]; norm_num
    subst hP3 hR3
    have hQ5 : 5 ≤ Q := by rw [hQ]; exact_mod_cast (by omega : 5 ≤ q)
    have hS5 : 5 ≤ S := by rw [hS]; exact_mod_cast (by omega : 5 ≤ s)
    exact three_case hQ5 hS5 hQo hu hv hw hz hab hcd hac hu' hv' hw' hz' hJ1
      (by linear_combination hφz) (by linear_combination hσz)
  · -- four distinct primes, all at least 5
    have h3m : ¬ 3 ∣ n + 12 := by omega
    have hp5 : 5 ≤ p := by
      have : p ≠ 3 := fun h => h3 (h ▸ hpn)
      omega
    have hr5 : 5 ≤ r := by
      have : r ≠ 3 := fun h => h3m (h ▸ hrm)
      omega
    have hpr : p ≠ r := fun h => hcommon p hp5 hpo hpn (h ▸ hrm)
    have hps : p ≠ s := fun h => hcommon p hp5 hpo hpn (h ▸ hsm)
    have hqr : q ≠ r := fun h => hcommon q (by omega) hqo hqn (h ▸ hrm)
    have hqs : q ≠ s := fun h => hcommon q (by omega) hqo hqn (h ▸ hsm)
    have hP5 : 5 ≤ P := by rw [hP]; exact_mod_cast hp5
    have hR5 : 5 ≤ R := by rw [hR]; exact_mod_cast hr5
    have hPR : P ≠ R := by rw [hP, hR]; exact_mod_cast hpr
    have hPS : P ≠ S := by rw [hP, hS]; exact_mod_cast hps
    have hQR : Q ≠ R := by rw [hQ, hR]; exact_mod_cast hqr
    -- the common quotient `k`
    have hcop : Nat.Coprime (r ^ c * s ^ d) (p ^ a * q ^ b) := by
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_right
        · exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hr hp).mpr hpr.symm)
        · exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hr hq).mpr hqr.symm)
      · apply Nat.Coprime.mul_right
        · exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hs hp).mpr hps.symm)
        · exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hs hq).mpr hqs.symm)
    have hcopZ : IsCoprime (w * z) (u * v) := by
      have h := Nat.isCoprime_iff_coprime.mpr hcop
      push_cast at h
      rw [hu, hv, hw, hz, hP, hQ, hR, hS]
      exact h
    obtain ⟨k, hk1⟩ : w * z ∣ P + Q - 1 :=
      hcopZ.dvd_of_dvd_mul_left ⟨R + S - 1, hE1⟩
    have hP1 : (1:ℤ) ≤ P := by linarith
    have hupos : 1 ≤ u := by rw [hu]; exact one_le_pow₀ hP1
    have hvpos : 1 ≤ v := by rw [hv]; exact one_le_pow₀ (by linarith)
    have hwpos : 1 ≤ w := by rw [hw]; exact one_le_pow₀ (by linarith)
    have hzpos : 1 ≤ z := by rw [hz]; exact one_le_pow₀ (by linarith)
    have hwz : 0 < w * z := mul_pos (by linarith) (by linarith)
    have hk2 : R + S - 1 = u * v * k := by
      have h : w * z * (R + S - 1 - u * v * k) = 0 := by
        rw [hk1] at hE1
        linear_combination (-1 : ℤ) * hE1
      rcases mul_eq_zero.mp h with h1 | h1
      · exfalso; linarith
      · linarith
    have hk : 1 ≤ k := by
      by_contra hcon
      have h0 : k ≤ 0 := by omega
      have := mul_nonpos_of_nonneg_of_nonpos hwz.le h0
      linarith
    exact coprime_case hP5 hPQ hR5 hRS hPo hQo hRo hSo hPR hPS hQR hu hv hw hz hab hcd hsqn hsqm
      hu' hv' hw' hz' hk1 hk2 hk hJ1 hE3

/-- `n = p^e` with `e ≥ 3` is impossible when `n + 12` has at least three prime factors. -/
theorem no_prime_power_left {n p e : ℕ} (hp : p.Prime) (he : 3 ≤ e) (hn : n = p ^ e)
    (hno : Odd n) (hφ : (n + 12).totient = n.totient + 12) (hσ : σ 1 (n + 12) = σ 1 n + 12)
    (hlen : 3 ≤ (n + 12).primeFactorsList.length) : False := by
  obtain ⟨a, rfl⟩ : ∃ a, e = a + 1 := ⟨e - 1, by omega⟩
  obtain ⟨X', hX1, -, hX3, hX4⟩ := pp_data hp a
  rw [← hn] at hX3 hX4
  have hpn : p ∣ n := by rw [hn]; exact dvd_pow_self p (by omega)
  have hpo := Nat.odd_iff.mp (hno.of_dvd_nat hpn)
  have hp2 := hp.two_le
  have hmo : Odd (n + 12) := by rw [Nat.odd_iff] at hno ⊢; omega
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = (p:ℤ) := ⟨_, rfl⟩
  rw [← hP] at hX1 hX3 hX4
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = P ^ a := ⟨_, rfl⟩
  rw [← hX] at hX1 hX3 hX4
  have hP3 : 3 ≤ P := by rw [hP]; exact_mod_cast (by omega : 3 ≤ p)
  have hPo : P % 2 = 1 := by rw [hP]; exact_mod_cast hpo
  have hP15 : P ≠ 15 := by
    intro h
    have h15 : p = 15 := by rw [hP] at h; exact_mod_cast h
    rw [h15] at hp
    exact absurd hp (by norm_num)
  have hXp : P ^ 2 ≤ X := by rw [hX]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have hX9 : 9 ≤ X := by nlinarith only [hXp, hP3]
  have hnz : (n:ℤ) = P * X := by rw [hn, hX, hP]; push_cast; ring
  have hσm : ((σ 1 (n + 12) : ℕ) : ℤ) = P * X + X + X' + 12 := by
    rw [hσ]; push_cast; rw [hX3]
  have hφm : (((n + 12).totient : ℕ) : ℤ) = X * (P - 1) + 12 := by
    rw [hφ]; push_cast; rw [hX4]
  have hm0 : n + 12 ≠ 0 := by omega
  -- the deficit of `n + 12`
  have hid : (P - 1) * ((P * X + 12) ^ 2 - (P * X + X + X' + 12) * (X * (P - 1) + 12))
      = X * (P - 13) + 12 := by
    linear_combination (-(X * (P - 1) + 12)) * hX1
  -- all prime divisors of `n + 12` coincide
  have hmf : (n + 12).minFac.Prime := Nat.minFac_prime (by omega)
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ n + 12 → d = (n + 12).minFac := by
    intro d hd hdv
    by_contra hne
    have key := two_primes hm0 hd hmf hne hdv (Nat.minFac_dvd _)
    push_cast at key
    rw [hσm, hφm, hnz] at key
    have h1 : (P - 1) * (P * X + 12) ≤ (P - 1) * ((P * X + 12) ^ 2
        - (P * X + X + X' + 12) * (X * (P - 1) + 12)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [hid] at h1
    have h2 : 0 ≤ X * ((P - 1) ^ 2 + 12) := mul_nonneg (by linarith) (by positivity)
    nlinarith only [h1, h2, hP3]
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hm0 huniq
  obtain ⟨b, hb⟩ : ∃ b, (n + 12).primeFactorsList.length = b + 1 :=
    ⟨(n + 12).primeFactorsList.length - 1, by omega⟩
  rw [hb] at hpow
  obtain ⟨l, hl⟩ : ∃ l, l = (n + 12).minFac := ⟨_, rfl⟩
  rw [← hl] at hpow hmf
  have hst := sigma_totient_prime_pow hmf b
  rw [← hpow] at hst
  have hlm : l ∣ n + 12 := by rw [hpow]; exact dvd_pow_self l (by omega)
  have hlo := Nat.odd_iff.mp (hmo.of_dvd_nat hlm)
  have hl2 := hmf.two_le
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = (l:ℤ) ^ b := ⟨_, rfl⟩
  have hY2 : 2 ≤ Y := by
    rw [hY]
    have h1 : (2:ℤ) ≤ l := by exact_mod_cast hl2
    exact le_trans h1 (le_self_pow₀ (by linarith) (by omega))
  -- `σ(m) φ(m) + Y = m^2`
  have hstz : (P * X + X + X' + 12) * (X * (P - 1) + 12) + Y = (P * X + 12) ^ 2 := by
    have h := congrArg (fun t : ℕ => (t:ℤ)) hst
    push_cast at h
    rw [hσm, hφm, ← hY] at h
    have h2 : (l:ℤ) ^ (2 * b + 2) = (P * X + 12) ^ 2 := by
      have h3 : ((n + 12 : ℕ) : ℤ) = (l:ℤ) ^ (b + 1) := by exact_mod_cast hpow
      push_cast at h3
      rw [hnz] at h3
      rw [h3]; ring
    rw [h2] at h
    exact h
  have h1 : (P - 1) * Y = X * (P - 13) + 12 := by
    rw [← hid]; linear_combination (P - 1) * hstz
  have h2 : (l:ℤ) * Y = P * X + 12 := by
    have h3 : ((n + 12 : ℕ) : ℤ) = (l:ℤ) ^ (b + 1) := by exact_mod_cast hpow
    push_cast at h3
    rw [hnz] at h3
    rw [hY, h3]; ring
  exact case_A hP3 hPo hP15 hXp hY2 h1 h2

end A056777TwoPrimes
end

theorem main : H1 → H2 → H3 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1.H3 := by
  intro h1 h2 h3 n hno hA hcard _ hlen hlen12 hlen5 hf hf12
  have hA' := hA
  obtain ⟨_, hn1, hφ, hσ⟩ := hA
  have hn0 : n ≠ 0 := by omega
  have hmo : Odd (n + 12) := by rw [Nat.odd_iff] at hno ⊢; omega
  rcases A056777TwoPrimes.shape_of_card_le_two hn0 hcard (by omega) with
    ⟨p, e, hp, he, hn⟩ | ⟨p, q, a, b, hp, hq, hpq, ha, hb, hab, hn⟩
  · -- `n` is a prime power
    exact A056777TwoPrimes.no_prime_power_left hp he hn hno hφ hσ (by omega)
  · have hpn : p ∣ n := by rw [hn]; exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _
    have hqn : q ∣ n := by rw [hn]; exact Dvd.dvd.mul_left (dvd_pow_self q (by omega)) _
    by_cases hc3 : 3 ≤ (n + 12).primeFactors.card
    · -- three or more primes in `n + 12`: the three hypotheses
      have h8 : 8 ∣ (n + 12).totient :=
        dvd_trans (pow_dvd_pow 2 hc3) (A056777TwoPrimes.two_pow_card_dvd_totient hmo)
      have hφ4 : n.totient % 8 = 4 := by omega
      have hpo := Nat.odd_iff.mp (hno.of_dvd_nat hpn)
      have hqo := Nat.odd_iff.mp (hno.of_dvd_nat hqn)
      have hp2 := hp.two_le
      have hq2 := hq.two_le
      have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
        Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).mpr hpq.ne)
      have hφn : n.totient = (p ^ (a - 1) * (p - 1)) * (q ^ (b - 1) * (q - 1)) := by
        rw [hn, Nat.totient_mul hcop, Nat.totient_prime_pow hp ha, Nat.totient_prime_pow hq hb]
      have hp4 : p % 4 = 3 := by
        by_contra hne
        have h4 : 4 ∣ p - 1 := by omega
        have h2 : 2 ∣ q - 1 := by omega
        have h8n : 4 * 2 ∣ n.totient := by
          rw [hφn]; exact mul_dvd_mul (Dvd.dvd.mul_left h4 _) (Dvd.dvd.mul_left h2 _)
        omega
      have hq4 : q % 4 = 3 := by
        by_contra hne
        have h2 : 2 ∣ p - 1 := by omega
        have h4 : 4 ∣ q - 1 := by omega
        have h8n : 2 * 4 ∣ n.totient := by
          rw [hφn]; exact mul_dvd_mul (Dvd.dvd.mul_left h2 _) (Dvd.dvd.mul_left h4 _)
        omega
      -- the number of prime factors of `n` is `a + b`
      have hl := (Nat.perm_primeFactorsList_mul (pow_ne_zero a hp.ne_zero)
        (pow_ne_zero b hq.ne_zero)).length_eq
      rw [← hn, hp.primeFactorsList_pow, hq.primeFactorsList_pow, List.length_append,
        List.length_replicate, List.length_replicate] at hl
      by_cases ha1 : a = 1
      · subst ha1
        exact h1 n p q b hno hA' hc3 hlen12 hlen5 h8 hφ4 hf12 hp hq hpq hp4 hq4 (by omega)
          (by simpa using hn)
      · by_cases hb1 : b = 1
        · subst hb1
          exact h2 n p q a hno hA' hc3 hlen12 hlen5 h8 hφ4 hf12 hp hq hpq hp4 hq4 (by omega)
            (by simpa using hn)
        · exact h3 n p q a b hno hA' hc3 hlen12 hlen5 h8 hφ4 hf hf12 hp hq hpq hp4 hq4
            (by omega) (by omega) hn
    · have hc2 : (n + 12).primeFactors.card ≤ 2 := by omega
      rcases A056777TwoPrimes.shape_of_card_le_two (by omega) hc2 (by omega) with
        ⟨r, c, hr, hc, hm⟩ | ⟨r, s, c, d, hr, hs, hrs, hc, hd, hcd, hm⟩
      · -- `n + 12` is a prime power
        have hrm : r ∣ n + 12 := by rw [hm]; exact dvd_pow_self r (by omega)
        have hro := Nat.odd_iff.mp (hmo.of_dvd_nat hrm)
        by_cases hr3 : r = 3
        · subst hr3
          exact A056777TwoPrimes.no_shift_three_power hc hm hφ hσ
        · have hr5 : 5 ≤ r := by have := hr.two_le; omega
          exact A056777TwoPrimes.no_shift_prime_power hr hr5 hc hm hφ hσ hn0 hp hq hpq.ne hpn hqn
      · -- two primes on both sides
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        refine A056777TwoPrimes.two_vs_two hp hq hr hs hpq hrs hn hm (by omega) (by omega) hno
          hφ hσ ?_ ?_
        · rintro ⟨rfl, rfl⟩
          have hsq : n = (p * q) ^ 2 := by rw [hn]; ring
          rw [hsq] at hf
          have := A056777TwoPrimes.no_odd_exponent_of_sq (p * q)
          omega
        · rintro ⟨rfl, rfl⟩
          have hsq : n + 12 = (r * s) ^ 2 := by rw [hm]; ring
          rw [hsq] at hf12
          have := A056777TwoPrimes.no_odd_exponent_of_sq (r * s)
          omega

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H3_R1
