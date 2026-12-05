import OMAStatements.S_oeis_a088054

-- Reduction oeis-a088054.R2 of A088054: Factorial primes: primes which are within 1 of a factorial number.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The target: if `n! - 1` and `n! + 1` are both prime then `n = 3`.

This refinement of the merged reduction `oeis-a088054.R1` proves strictly more than R1 and leaves
strictly smaller residual steps.

Proved here:
* `n < 40`: a finite computation. For every `n < 40`, `n = 3` or one of `n! - 1`, `n! + 1` has an
  explicit factor `d` with `1 < d` and cofactor `> 1`, certified by a numeral identity that
  `norm_num` checks in the kernel. So no `n < 40` other than `3` satisfies both primality
  hypotheses.
* `n ≥ 4` and `n + 1 = p` prime (Wilson, as in R1): `(p - 1)! ≡ -1 (mod p)` gives `p ∣ n! + 1`,
  and `n! + 1 > p`, so `n! + 1` is not prime.
* `n ≥ 4` and `n + 2 = p` prime (Wilson, as in R1): `(p - 1)! = (p - 1) * n! ≡ -n! (mod p)`, so
  Wilson gives `n! ≡ 1 (mod p)`, i.e. `p ∣ n! - 1`, and `n! - 1 > p`, so `n! - 1` is not prime.

Of `n + 1` and `n + 2` the number of the same parity as `n` is odd; when it is prime it is killed by
Wilson, and when it is composite by the corresponding hypothesis. So what is left above `40` is:
* `H1`: even `n ≥ 40` with `n + 1` composite;
* `H2`: odd `n ≥ 40` with `n + 2` composite.

Compared with `oeis-a088054.R1` the lower bounds are `40` instead of `4` and `5`, and the whole
range `n < 40` (which R1 only checked up to `n ≤ 3`) is discharged here by computation.

The Wilson lemmas `add_three_lt_factorial`, `succ_prime_case`, `succ_succ_prime_case` are copied
from the merged `oeis-a088054.R1` (@Value-DD).
-/

namespace OMA.R_oeis_a088054_R2

/-- Even `n ≥ 40` with `n + 1` not prime: `n! - 1` and `n! + 1` are not both prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 40 ≤ n → Even n → ¬ (n + 1).Prime →
    (n.factorial - 1).Prime → ¬ (n.factorial + 1).Prime

/-- Odd `n ≥ 40` with `n + 2` not prime: `n! - 1` and `n! + 1` are not both prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 40 ≤ n → Odd n → ¬ (n + 2).Prime →
    (n.factorial - 1).Prime → ¬ (n.factorial + 1).Prime

/-- For `n ≥ 4`, `n + 3 < n!`. -/
lemma add_three_lt_factorial (n : ℕ) (hn : 4 ≤ n) : n + 3 < n.factorial := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : k ≤ k.factorial := Nat.self_le_factorial k
  rw [Nat.factorial_succ]
  nlinarith

/-- Wilson, case `p = n + 1`: `n! + 1` is not prime when `n ≥ 4` and `n + 1` is prime. -/
lemma succ_prime_case (n : ℕ) (hn : 4 ≤ n) (hp : (n + 1).Prime) :
    ¬ (n.factorial + 1).Prime := by
  intro hq
  have := Fact.mk hp
  have hw := ZMod.wilsons_lemma (p := n + 1)
  rw [Nat.add_sub_cancel] at hw
  have h0 : ((n.factorial + 1 : ℕ) : ZMod (n + 1)) = 0 := by
    push_cast
    rw [hw]
    ring
  have hd : n + 1 ∣ n.factorial + 1 := (ZMod.natCast_eq_zero_iff _ _).1 h0
  rcases (Nat.Prime.eq_one_or_self_of_dvd hq (n + 1) hd) with h | h
  · omega
  · have := add_three_lt_factorial n hn
    omega

/-- Wilson, case `p = n + 2`: `n! - 1` is not prime when `n ≥ 4` and `n + 2` is prime. -/
lemma succ_succ_prime_case (n : ℕ) (hn : 4 ≤ n) (hp : (n + 2).Prime) :
    ¬ (n.factorial - 1).Prime := by
  intro hq
  have := Fact.mk hp
  have hw := ZMod.wilsons_lemma (p := n + 2)
  have hsub : n + 2 - 1 = n + 1 := by omega
  rw [hsub, Nat.factorial_succ] at hw
  have hm1 : ((n + 1 : ℕ) : ZMod (n + 2)) = -1 := by
    have h2 : ((n + 2 : ℕ) : ZMod (n + 2)) = 0 := ZMod.natCast_self (n + 2)
    have h3 : ((n + 2 : ℕ) : ZMod (n + 2)) = ((n + 1 : ℕ) : ZMod (n + 2)) + 1 := by
      push_cast
      ring
    rw [h3] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have hf : ((n.factorial : ℕ) : ZMod (n + 2)) = 1 := by
    rw [Nat.cast_mul, hm1] at hw
    have := congrArg Neg.neg hw
    simpa using this
  have hpos : 1 ≤ n.factorial := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
  have h0 : ((n.factorial - 1 : ℕ) : ZMod (n + 2)) = 0 := by
    rw [Nat.cast_sub hpos, hf]
    simp
  have hd : n + 2 ∣ n.factorial - 1 := (ZMod.natCast_eq_zero_iff _ _).1 h0
  rcases (Nat.Prime.eq_one_or_self_of_dvd hq (n + 2) hd) with h | h
  · omega
  · have := add_three_lt_factorial n hn
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088054.main := by
  intro h1 h2 n hm hp
  rcases lt_or_ge n 40 with hn | hn
  · interval_cases n
    · exact absurd hm (by norm_num [Nat.factorial])
    · exact absurd hm (by norm_num [Nat.factorial])
    · exact absurd hm (by norm_num [Nat.factorial])
    · rfl
    · exact absurd hp (by
        have hh : Nat.factorial 4 + 1 = 5 * 5 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hm (by
        have hh : Nat.factorial 5 - 1 = 7 * 17 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 6 + 1 = 7 * 103 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 7 + 1 = 71 * 71 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hm (by
        have hh : Nat.factorial 8 - 1 = 23 * 1753 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hm (by
        have hh : Nat.factorial 9 - 1 = 11 * 32989 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 10 + 1 = 11 * 329891 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hm (by
        have hh : Nat.factorial 11 - 1 = 13 * 3070523 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 12 + 1 = 13 * 36846277 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 13 + 1 = 83 * 75024347 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 14 + 1 = 23 * 3790360487 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hm (by
        have hh : Nat.factorial 15 - 1 = 17 * 76922021647 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 16 + 1 = 17 * 1230752346353 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hm (by
        have hh : Nat.factorial 17 - 1 = 19 * 18720390952421 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 18 + 1 = 19 * 336967037143579 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 19 + 1 = 71 * 1713311273363831 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hm (by
        have hh : Nat.factorial 20 - 1 = 124769 * 19499250680671 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hm (by
        have hh : Nat.factorial 21 - 1 = 23 * 2221345311813453913 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 22 + 1 = 23 * 48869596859895986087 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 23 + 1 = 47 * 550042909337978226383 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 24 + 1 = 811 * 765041185860961084291 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hm (by
        have hh : Nat.factorial 25 - 1 = 149 * 104102080827724738147651 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 26 + 1 = 1697 * 237649652991517758152033 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hm (by
        have hh : Nat.factorial 27 - 1 = 29 * 375478256910977660716137931 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 28 + 1 = 29 * 10513391193507374500051862069 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hm (by
        have hh : Nat.factorial 29 - 1 = 31 * 285218128830312966275600516129 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 30 + 1 = 31 * 8556543864909388988268015483871 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 31 + 1 = 257 * 31995481144661178279087793307393 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 32 + 1 = 2281 * 115357666345328158775632622604121 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 33 + 1 = 67 * 129601755504655022321167080616119403 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 34 + 1 = 67411 * 4379593820587205958191075783529691 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hm (by
        have hh : Nat.factorial 35 - 1 = 37 * 279274269361787700801801387500627027027 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 36 + 1 = 37 * 10053873697024357228864849950022572972973 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hm (by
        have hh : Nat.factorial 37 - 1 = 53 * 259693454551440472571999614746809479245283 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hp (by
        have hh : Nat.factorial 38 + 1 = 14029308060317546154181 * 37280713718589679646221 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
    · exact absurd hm (by
        have hh : Nat.factorial 39 - 1 = 41 * 497509319053596179479031261948851155043902439 := by norm_num [Nat.factorial]
        rw [hh]
        exact Nat.not_prime_mul (by norm_num) (by norm_num))
  · have h4 : 4 ≤ n := by omega
    rcases Nat.even_or_odd n with he | ho
    · by_cases hq : (n + 1).Prime
      · exact absurd hp (succ_prime_case n h4 hq)
      · exact absurd hp (h1 n hn he hq hm)
    · by_cases hq : (n + 2).Prime
      · exact absurd hm (succ_succ_prime_case n h4 hq)
      · exact absurd hp (h2 n hn ho hq hm)

end OMA.R_oeis_a088054_R2
