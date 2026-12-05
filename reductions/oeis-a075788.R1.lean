import OMAStatements.S_oeis_a075788
import Mathlib

-- Reduction oeis-a075788.R1 of A075788: conjectured zeros for differences of perfect powers.
-- Credit: @7fff-zip
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A075788: no two perfect powers differ by 6, 14, 34, ..., 90

Target: for each of the thirteen listed values `n` (6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86,
90), the equation `r^i = s^j + n` has no solution with `r, s >= 1` and `i, j >= 2` (Pillai's
equation; that 6 is not a difference of two perfect powers is a well-known open problem).

Proved here, with no hypothesis:

* Every listed `n` is `2` modulo `4` and at most `90`.
* `s = 1`: `n + 1` is never a perfect power (a bounded check, `r <= 9`, `i <= 6`).
* Prime exponents (`pow_eq_pow_prime`): `r^i = R^p` with `p = minFac i`, and `s^j = S^q`.
* Parity (`parity_core`): `S` and `R` are odd. If `S` were even, `4 ∣ S^q`, so `R^p` would be `2`
  modulo `4`, which no power with exponent `>= 2` is.
* Both exponents `2`: impossible, since odd squares are `1` modulo `8`.
* Equal odd exponents `p = q >= 3`: impossible, since `R >= S + 2` (both odd) and
  `(S + 2)^p >= S^p + 98 > S^p + 90` for `S >= 3` (`add_two_pow_ge`).
* The case analysis on the two prime exponents (`main`): upper exponent odd and lower exponent
  `2` (H2); upper exponent `2` and lower exponent `3` (H1 for `n` in `{6, 62, 66}`, H3 for the
  other ten values); all remaining cases, with an odd lower exponent (H4).

Left as hypotheses:

* `H1` (three Mordell equations): `y^3 + 6`, `y^3 + 62` and `y^3 + 66` are never squares. A
  descent proof (factor `y^3 + 8` resp. `y^3 + 64`, then use the quadratic character of `-2` and
  `2` modulo `8`) is held as the step `oeis-a075788.R1.H1`.
* `H2` (Lebesgue-Nagell, published): for each listed `n` and each odd prime `p`, `x^2 + n` is
  not a `p`-th power. This is contained in Theorem 1 of Y. Bugeaud, M. Mignotte, S. Siksek,
  Classical and modular approaches to exponential Diophantine equations II. The Lebesgue-Nagell
  equation, Compositio Math. 142 (2006), 31-62: all integer solutions of `x^2 + D = y^m`,
  `m >= 3`, `1 <= D <= 100` (no coprimality condition) are listed in their tables, and the rows
  for the thirteen listed `D` are empty. As recorded in the introduction of that paper, none of
  these `D` is among the nineteen values solved there for the first time: twelve of them are due
  to J. H. E. Cohn (Acta Arith. 65 (1993)), and `D = 86` to M. Mignotte and B. M. M. de Weger
  (Glasgow Math. J. 38 (1996)).
* `H3` (Mordell's equation, published): for the ten other listed `n`, `y^3 + n` is never the
  square of a natural number. J. Gebel, A. Petho, H. G. Zimmer, On Mordell's equation, Compositio
  Math. 110 (1998), 335-367, list all integral points of `Y^2 = X^3 + k` for `0 < |k| <= 10^4`
  (M. Bennett and A. Ghadermarzi extended this to `|k| <= 10^7`); for these `k` the only integral
  points are `(X, Y) = (-1, 7), (-1, -7)` for `k = 50` and `(-1, 9), (-1, -9)` for `k = 82`,
  none with `X >= 0`.
* `H4` (the open part): for a listed `n`, an odd prime `q`, a prime `p != q` with
  `(p, q) != (2, 3)`, and odd `x, y` with `y >= 3`, `y^q + n` is not `x^p`. For `p = 2` (then
  `q >= 5`) this is the equation `x^2 - n = y^q`, for odd `p` it is Pillai's equation with both
  exponents odd. Pillai's conjecture (a consequence of the abc conjecture) predicts finitely many
  solutions for each `n`; that there are none is supported by the entry's data (the companion
  list A074981 records no representation below `10^27`). We know no proof for any listed `n`.

With H1 proved, the conjecture reduces to H2 and H3 (published theorems) and H4. The tree closes
only if Pillai's equation is settled for these thirteen differences. Related work with other
splits: the merged reduction oeis-a074981.R1 of the full A074981 list separates the residue class
`2 (mod 4)` from the others and proves no case; the merged reduction mo-297601.R1 (the opposite,
existence question) uses the same normalisation to odd bases and distinct prime exponents.
-/

namespace OMA.R_oeis_a075788_R1

open OMA.S_oeis_a075788

/-- Three Mordell equations: `y^3 + 6`, `y^3 + 62` and `y^3 + 66` are never squares. -/
def H1 : Prop :=
  ∀ x y : ℕ, x ^ 2 ≠ y ^ 3 + 6 ∧ x ^ 2 ≠ y ^ 3 + 62 ∧ x ^ 2 ≠ y ^ 3 + 66

/-- Lebesgue-Nagell (Bugeaud-Mignotte-Siksek 2006): for a listed `n` and an odd prime `p`,
`x^2 + n` is not a `p`-th power. -/
def H2 : Prop :=
  ∀ n ∈ zeroIndices, ∀ x y p : ℕ, p.Prime → p ≠ 2 → x ^ 2 + n ≠ y ^ p

/-- Mordell's equation (Gebel-Petho-Zimmer 1998): for the other ten listed `n`, `y^3 + n` is
never the square of a natural number. -/
def H3 : Prop :=
  ∀ n ∈ zeroIndices, n ≠ 6 → n ≠ 62 → n ≠ 66 → ∀ x y : ℕ, x ^ 2 ≠ y ^ 3 + n

/-- Open part: for a listed `n`, an odd prime `q`, a prime `p != q` with `(p, q) != (2, 3)` and
odd `x, y` with `y >= 3`, `y^q + n` is not `x^p`. -/
def H4 : Prop :=
  ∀ n ∈ zeroIndices, ∀ x y p q : ℕ, p.Prime → q.Prime → q ≠ 2 → p ≠ q → ¬ (p = 2 ∧ q = 3) →
    x % 2 = 1 → y % 2 = 1 → 3 ≤ y → x ^ p ≠ y ^ q + n

-- Elementary lemmas used by the reduction.

/-- Every listed value is `2` modulo `4` and lies in `[6, 90]`. -/
theorem listed_facts : ∀ n ∈ zeroIndices, n % 4 = 2 ∧ 6 ≤ n ∧ n ≤ 90 := by
  decide

/-- No listed `n` has `n + 1` equal to `r^i` with `r <= 9` and `2 <= i <= 6`. -/
theorem listed_succ_small : ∀ n ∈ zeroIndices, ∀ r < 10, ∀ i < 7, 2 ≤ i → r ^ i ≠ n + 1 := by
  decide

/-- For a listed `n`, `n + 1` is not a perfect power. -/
theorem succ_not_pow (n : ℕ) (hn : n ∈ zeroIndices) (r i : ℕ) (hi : 2 ≤ i) : r ^ i ≠ n + 1 := by
  intro h
  obtain ⟨-, hge, hle⟩ := listed_facts n hn
  have hr2 : 2 ≤ r := by
    by_contra hlt
    interval_cases r
    · rw [zero_pow (by omega)] at h; omega
    · rw [one_pow] at h; omega
  have hr9 : r < 10 := by
    by_contra hlt
    have e1 : 10 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e2 : r ^ 2 ≤ r ^ i := Nat.pow_le_pow_right (by omega) hi
    omega
  have hi6 : i < 7 := by
    by_contra hlt
    have e1 : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ i ≤ r ^ i := Nat.pow_le_pow_left hr2 i
    omega
  exact listed_succ_small n hn r hr9 i hi6 hi h

/-- `m ^ k` with `k >= 2` is a prime power `b ^ r` (`r = minFac k`). -/
theorem pow_eq_pow_prime (m k : ℕ) (hk : 2 ≤ k) : ∃ b r : ℕ, r.Prime ∧ m ^ k = b ^ r := by
  have hr : k.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨t, ht⟩ := Nat.minFac_dvd k
  refine ⟨m ^ t, k.minFac, hr, ?_⟩
  calc m ^ k = m ^ (k.minFac * t) := by rw [← ht]
    _ = (m ^ t) ^ k.minFac := by rw [← pow_mul, mul_comm]

/-- The parity of a power with positive exponent is the parity of its base. -/
theorem pow_mod_two (a k : ℕ) (hk : 1 ≤ k) : a ^ k % 2 = a % 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · rw [Nat.pow_mod, h, zero_pow (by omega)]; rfl
  · rw [Nat.pow_mod, h, one_pow]; rfl

/-- An even number raised to a power `>= 2` is divisible by `4`. -/
theorem four_dvd_pow (a k : ℕ) (ha : a % 2 = 0) (hk : 2 ≤ k) : 4 ∣ a ^ k := by
  obtain ⟨t, rfl⟩ : ∃ t, a = 2 * t := ⟨a / 2, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, k = u + 2 := ⟨k - 2, by omega⟩
  exact ⟨t ^ 2 * (2 * t) ^ u, by ring⟩

/-- Odd squares are `1` modulo `8`. -/
theorem odd_sq_mod_eight (a : ℕ) (ha : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  rw [Nat.pow_mod]
  have h8 : a % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have h2 : a % 8 % 2 = 1 := by omega
  interval_cases hh : a % 8 <;> simp_all

/-- Parity: in `R^p = S^q + n` with `n = 2 (mod 4)` and `p, q >= 2`, both bases are odd. -/
theorem parity_core (R S p q n : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hn : n % 4 = 2)
    (h : R ^ p = S ^ q + n) : S % 2 = 1 ∧ R % 2 = 1 := by
  have hS : S % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one S with h0 | h1
    · exfalso
      have h4 := four_dvd_pow S q h0 hq
      have hR2 : R ^ p % 2 = 0 := by omega
      rw [pow_mod_two R p (by omega)] at hR2
      have h4' := four_dvd_pow R p hR2 hp
      omega
    · exact h1
  refine ⟨hS, ?_⟩
  have hS' := pow_mod_two S q (by omega)
  have : R ^ p % 2 = 1 := by omega
  rwa [pow_mod_two R p (by omega)] at this

/-- `(S + 2)^p >= S^p + 98` for `S >= 3` and `p >= 3`. -/
theorem add_two_pow_ge (S : ℕ) (hS : 3 ≤ S) : ∀ p : ℕ, 3 ≤ p → S ^ p + 98 ≤ (S + 2) ^ p := by
  intro p hp
  induction p, hp using Nat.le_induction with
  | base => nlinarith
  | succ m hm ih =>
    rw [pow_succ, pow_succ]
    nlinarith [pow_pos (show 0 < S by omega) m]

/-- Equal odd prime exponents: `R^p = S^p + n` is impossible for odd `R, S`, `S >= 3`, `p >= 3`
and `1 <= n <= 90`. -/
theorem equal_exponents (R S p n : ℕ) (hp : 3 ≤ p) (hR : R % 2 = 1) (hS : S % 2 = 1)
    (hS3 : 3 ≤ S) (hn0 : 1 ≤ n) (hn : n ≤ 90) (h : R ^ p = S ^ p + n) : False := by
  have hRS : S < R := by
    by_contra hle
    have : R ^ p ≤ S ^ p := Nat.pow_le_pow_left (by omega) p
    omega
  have hR2 : S + 2 ≤ R := by omega
  have e1 : (S + 2) ^ p ≤ R ^ p := Nat.pow_le_pow_left hR2 p
  have e2 := add_two_pow_ge S hS3 p hp
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a075788.main := by
  intro h1 h2 h3 h4 n hn
  rintro ⟨r, s, i, j, hr, hs, hi, hj, h⟩
  obtain ⟨hn4, hn6, hn90⟩ := listed_facts n hn
  -- the case `s = 1`
  rcases (show s = 1 ∨ 2 ≤ s by omega) with rfl | hs2
  · rw [one_pow] at h
    exact succ_not_pow n hn r i (by omega) (by omega)
  -- prime exponents
  obtain ⟨R, p, hp, hRp⟩ := pow_eq_pow_prime r i (by omega)
  obtain ⟨S, q, hq, hSq⟩ := pow_eq_pow_prime s j (by omega)
  rw [hRp, hSq] at h
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  obtain ⟨hSodd, hRodd⟩ := parity_core R S p q n hp2 hq2 hn4 h
  have hS3 : 3 ≤ S := by
    have e1 : 2 ^ j ≤ s ^ j := Nat.pow_le_pow_left hs2 j
    have e2 : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rcases (show S = 0 ∨ S = 1 ∨ S = 2 ∨ 3 ≤ S by omega) with h0 | h0 | h0 | h0
    · omega
    · rw [h0, one_pow] at hSq; omega
    · omega
    · exact h0
  by_cases hpq : p = q
  · subst hpq
    by_cases hp2' : p = 2
    · subst hp2'
      have e1 := odd_sq_mod_eight R hRodd
      have e2 := odd_sq_mod_eight S hSodd
      omega
    · exact equal_exponents R S p n (by have := hp.two_le; omega) hRodd hSodd hS3 (by omega) hn90 h
  · by_cases hq2' : q = 2
    · -- lower exponent 2, upper exponent an odd prime: Lebesgue-Nagell
      subst hq2'
      exact h2 n hn S R p hp hpq h.symm
    · by_cases hex : p = 2 ∧ q = 3
      · -- a Mordell equation `R^2 = S^3 + n`
        obtain ⟨rfl, rfl⟩ := hex
        by_cases hn' : n = 6 ∨ n = 62 ∨ n = 66
        · obtain ⟨a, b, c⟩ := h1 R S
          rcases hn' with rfl | rfl | rfl
          · exact a h
          · exact b h
          · exact c h
        · exact h3 n hn (by omega) (by omega) (by omega) R S h
      · exact h4 n hn R S p q hp hq hq2' hpq hex hRodd hSodd hS3 h

end OMA.R_oeis_a075788_R1
