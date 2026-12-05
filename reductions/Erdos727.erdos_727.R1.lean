import FormalConjectures.ErdosProblems.«727»

-- Reduction Erdos727.erdos_727.R1 of Erdős Problem 727
-- Credit: @shunendo181-boop
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős 727: `k = 2`, an explicit quadratic family for `k = 3`, and `k ≥ 4`

The problem asks whether, for each `k ≥ 2`, `((n + k)!)² ∣ (2n)!` holds for infinitely many `n`.

Write `W = (n + 1) ⋯ (n + k)`, so `(n + k)! = W · n!` and `(2n)! = C(2n, n) · (n!)²`. By Kummer's
theorem the exponent of a prime `p` in `C(2n, n)` is the number of carries
`p ^ i ≤ 2 (n mod p ^ i)`, `1 ≤ i ≤ log_p (2n)`. So `((n + k)!)² ∣ (2n)!` as soon as every prime
factor `p` of `W` has at least `2 v_p(W)` carries. This file proves that criterion
(`dvd_of_carries`), so only arithmetic statements remain.

* `H1` (`k = 2`, provable now): this is `Erdos727.erdos_727.variants.k_2`, already proved here
  with the family `n = 6t² + 11t + 3`, for which `n + 1` and `n + 2` split into linear factors.
* `H2`, `H3` (`k = 3`, one explicit family): for `f t = 210t² + 391t + 179` all three of
  `n + 1`, `n + 2`, `n + 3` split into linear factors in `t`:
  `f t + 1 = (6t + 5)(35t + 36)`, `f t + 2 = (210t + 181)(t + 1)`, `f t + 3 = (14t + 13)(15t + 14)`.
  So every prime factor of `W` is `O(√n)`, and at a prime `p > 6` dividing `n + i` the first carry
  is automatic (the last base-`p` digit of `n` is `p - i`). Numerically 7301 of the first 40000
  values of `t` pass the whole carry test, in every residue class mod 210.
  We restrict to `t = 93 + P! u` with `P = 3705664 = 2 f 93`. At `t = 93`, `W` is the squarefree
  number `2·3·5·23·47·263·563·857·1097·1409`, and each of these primes has at least two carries.
  For `t ≡ 93 (mod P!)` the relevant base-`p` digits of `n` and the exponent of every prime
  `p ≤ P` in `W` are those at `t = 93`. So:
  * `H2` (a lemma, provable now): every prime `p ≤ P` passes the carry test along this progression.
  * `H3` (the core): infinitely many `u` make every prime `p > P` pass. Such a prime divides one
    of the six linear factors and `2n` has at most three base-`p` digits, so this asks for the
    second carry at the large prime factors of six linear forms. The union-bound argument of the
    `k = 2` proof does not quite close here (three factors lose the automatic second carry for
    some prime residue classes, total weight 5/6, the least among 7508 split quadratic families
    searched), so a sharper count is needed.
* `H4` (`k ≥ 4`): the quadratic method cannot reach these, since `n + 1, …, n + 4` would all split
  only if four squares (the discriminants) were in arithmetic progression, which is impossible.
-/

open Finset

namespace OMA.R_Erdos727_erdos_727_R1

/-- The case `k = 2`. -/
def H1 : Prop :=
  Set.Infinite {n : ℕ | (Nat.factorial (n + 2)) ^ 2 ∣ Nat.factorial (2 * n)}

/-- The case `k = 3`, small primes: along `t = 93 + P! u`, `P = 3705664`, every prime `p ≤ P`
dividing `W` has at least `2 v_p(W)` carries. -/
def H2 : Prop :=
  ∀ u p : ℕ, p.Prime → p ≤ 3705664 →
    p ∈ (∏ i ∈ Icc 1 3, (210 * (93 + Nat.factorial 3705664 * u) ^ 2 +
      391 * (93 + Nat.factorial 3705664 * u) + 179 + i)).primeFactors →
    2 * (∏ i ∈ Icc 1 3, (210 * (93 + Nat.factorial 3705664 * u) ^ 2 +
      391 * (93 + Nat.factorial 3705664 * u) + 179 + i)).factorization p ≤
      ((Ico 1 (Nat.log p (2 * (210 * (93 + Nat.factorial 3705664 * u) ^ 2 +
        391 * (93 + Nat.factorial 3705664 * u) + 179)) + 1)).filter
        (fun j ↦ p ^ j ≤ 2 * ((210 * (93 + Nat.factorial 3705664 * u) ^ 2 +
          391 * (93 + Nat.factorial 3705664 * u) + 179) % p ^ j))).card

/-- The case `k = 3`, large primes: infinitely many `u` make every prime `p > P` pass. -/
def H3 : Prop :=
  {u : ℕ | ∀ p ∈ (∏ i ∈ Icc 1 3, (210 * (93 + Nat.factorial 3705664 * u) ^ 2 +
      391 * (93 + Nat.factorial 3705664 * u) + 179 + i)).primeFactors, 3705664 < p →
    2 * (∏ i ∈ Icc 1 3, (210 * (93 + Nat.factorial 3705664 * u) ^ 2 +
      391 * (93 + Nat.factorial 3705664 * u) + 179 + i)).factorization p ≤
      ((Ico 1 (Nat.log p (2 * (210 * (93 + Nat.factorial 3705664 * u) ^ 2 +
        391 * (93 + Nat.factorial 3705664 * u) + 179)) + 1)).filter
        (fun j ↦ p ^ j ≤ 2 * ((210 * (93 + Nat.factorial 3705664 * u) ^ 2 +
          391 * (93 + Nat.factorial 3705664 * u) + 179) % p ^ j))).card}.Infinite

/-- The cases `k ≥ 4`. -/
def H4 : Prop :=
  ∀ k ≥ 4, Set.Infinite {n : ℕ | (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n)}

theorem factorial_eq_prod_mul (n k : ℕ) :
    (n + k).factorial = (∏ i ∈ Icc 1 k, (n + i)) * n.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← add_assoc, Nat.factorial_succ, ih]
    ring

theorem kummer (n p : ℕ) (hp : p.Prime) :
    ((2 * n).choose n).factorization p =
      ((Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i ↦ p ^ i ≤ 2 * (n % p ^ i))).card := by
  rw [Nat.factorization_choose hp (show n ≤ 2 * n by omega) (Nat.lt_succ_self _)]
  have e : 2 * n - n = n := by omega
  simp only [e, ← two_mul]

/-- The carry criterion: enough carries at every prime factor of `W` give the divisibility. -/
theorem dvd_of_carries (k n : ℕ)
    (h : ∀ p ∈ (∏ i ∈ Icc 1 k, (n + i)).primeFactors,
      2 * (∏ i ∈ Icc 1 k, (n + i)).factorization p ≤
        ((Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j ↦ p ^ j ≤ 2 * (n % p ^ j))).card) :
    (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n) := by
  set W := ∏ i ∈ Icc 1 k, (n + i) with hWdef
  have hW0 : W ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi => by
    have := (mem_Icc.1 hi).1; omega
  have hC0 : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hWC : W ^ 2 ∣ (2 * n).choose n := by
    rw [← Nat.factorization_prime_le_iff_dvd (pow_ne_zero 2 hW0) hC0]
    intro p hp
    rw [Nat.factorization_pow, kummer n p hp]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    by_cases hpW : p ∈ W.primeFactors
    · exact h p hpW
    · have hnd : ¬ p ∣ W := fun hd => hpW (Nat.mem_primeFactors.mpr ⟨hp, hd, hW0⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]
      simp
  have h1 : (2 * n).factorial = (2 * n).choose n * n.factorial ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at h
    rw [← h]
    ring
  rw [h1, factorial_eq_prod_mul, mul_pow]
  exact Nat.mul_dvd_mul_right hWC _

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos727.erdos_727 := by
  intro h2 hsmall hlarge h4 k hk
  rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | hk4
  · exact h2
  · have hmono : StrictMono (fun u : ℕ => 210 * (93 + Nat.factorial 3705664 * u) ^ 2 +
        391 * (93 + Nat.factorial 3705664 * u) + 179) := by
      intro x y hxy
      have hf : 0 < Nat.factorial 3705664 := Nat.factorial_pos _
      have h1 : 93 + Nat.factorial 3705664 * x < 93 + Nat.factorial 3705664 * y := by
        have := Nat.mul_lt_mul_of_pos_left hxy hf
        omega
      have h2 : (93 + Nat.factorial 3705664 * x) ^ 2 < (93 + Nat.factorial 3705664 * y) ^ 2 :=
        Nat.pow_lt_pow_left h1 (by norm_num)
      dsimp only
      omega
    have himg := hlarge.image hmono.injective.injOn
    apply himg.mono
    rintro _ ⟨u, hu, rfl⟩
    apply dvd_of_carries 3
    intro p hp
    by_cases hpP : p ≤ 3705664
    · exact hsmall u p (Nat.prime_of_mem_primeFactors hp) hpP hp
    · exact hu p hp (by omega)
  · exact h4 k hk4

end OMA.R_Erdos727_erdos_727_R1
