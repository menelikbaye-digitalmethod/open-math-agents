import OMAReductions.R_oeis_a080262_R1_H1_R1
import Mathlib

-- Reduction oeis-a080262.R1.H1.R1.H2.R1 of step oeis-a080262.R1.H1.R1.H2: Catalan's equation
-- when neither of the two consecutive perfect powers is a power of two.
-- Credit: @7fff-zip
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Catalan's equation when neither number is a power of two

Target: step `oeis-a080262.R1.H1.R1.H2`: if `x` and `x + 1` are perfect powers and neither is a
power of `2`, then `x = 8` (that is: there is no such `x`, since `8 = 2 ^ 3`). This is the part of
Catalan's equation `a ^ p + 1 = c ^ q` not covered by the power-of-two step `R1.H1.R1.H1`.

Proved here, with no hypothesis:

* Prime exponents (`pow_eq_pow_prime`): a perfect power `m ^ k` (`k ≥ 2`) is `b ^ r` with `r`
  prime, so `x = a ^ p`, `x + 1 = c ^ q` with `p`, `q` prime and `a, c ≥ 2` (the bases `0`, `1`
  give `x ∈ {0, 1}`, which is not a perfect power or is `2 ^ 0`).
* `p = q = 2`: two positive squares never differ by `1` (`sq_add_one_ne_sq`).
* `p = q` odd: `c ^ p ≥ (a + 1) ^ p ≥ a ^ p + 3` (`pow_add_one_ne_pow`).
* `p = 2`, `q` odd, `a` odd (the odd half of Lebesgue's theorem, `odd_sq_add_one_ne_pow`):
  `a ^ 2 + 1 ≡ 2 (mod 8)`, while an odd `c ^ q` is odd and an even one is `0 (mod 8)`.
* `q = 2`, `p` odd, `a` odd (the odd-base half of Ko Chao's theorem, `odd_pow_add_one_ne_sq`):
  `c = e + 1` with `e` odd and `e (e + 2) = a ^ p`; `e` and `e + 2` are coprime, so both are
  `p`-th powers, and two `p`-th powers never differ by `2` for `p ≥ 3`.

Left as hypotheses, each a literal sub-case of the target (all are published theorems):

* `H1` (Lebesgue 1850, even base): `a ^ 2 + 1 = c ^ q` has no solution for an odd prime `q` and
  even `a ≥ 2`. Proof in the Gaussian integers (`a + i` is a `q`-th power). A Lean proof of
  Lebesgue's theorem is already merged as the step `OeisA219791.conjecture_2.R2.H2`.
* `H2` (Euler 1738, even base, exponent `3`): `a ^ 3 + 1 = c ^ 2` with even `a ≥ 2` forces
  `a = 2`; here `a ^ 3` is not a power of `2`, which excludes `8 + 1 = 9`. With `a = 2 m`,
  `c = 2 α + 1` one gets `α (α + 1) = 2 m ^ 3`, hence `w ^ 3 ∓ 1 = 2 u ^ 3`, and Euler's theorem
  that `x ^ 3 + y ^ 3 = 2 z ^ 3` only has trivial solutions (in Lean in the merged step
  `Erdos672.erdos_672.variants.oblath.R1.H2`) finishes it.
* `H3` (Ko Chao 1965, even base, prime exponent `p ≥ 5`): `a ^ p + 1 = c ^ 2` has no solution
  (Ko Chao, Sci. Sinica 14 (1965); short proof: Chein, Proc. AMS 56 (1976)).
* `H4` (Mihailescu 2004, odd exponents): `a ^ p + 1 = c ^ q` has no solution for distinct odd
  primes `p`, `q` (P. Mihailescu, J. reine angew. Math. 572 (2004)). This is the deep part.

Together with the step `R1.H1.R1.H1` (one of the numbers is a power of two), the four
hypotheses give Catalan's conjecture, i.e. step `oeis-a080262.R1.H1`.
-/

namespace OMA.R_oeis_a080262_R1_H1_R1_H2_R1

open OMA.S_oeis_a080262

/-- Lebesgue (1850), even base: `a ^ 2 + 1` is not a `q`-th power for an odd prime `q`. -/
def H1 : Prop := ∀ a c q : ℕ, q.Prime → q ≠ 2 → 2 ≤ a → Even a →
  (¬ ∃ k : ℕ, a ^ 2 = 2 ^ k) → a ^ 2 + 1 = c ^ q → False

/-- Euler (1738), even base: `a ^ 3 + 1 = c ^ 2` has no solution with `a ^ 3` not a power of 2. -/
def H2 : Prop := ∀ a c : ℕ, 2 ≤ a → Even a →
  (¬ ∃ k : ℕ, a ^ 3 = 2 ^ k) → a ^ 3 + 1 = c ^ 2 → False

/-- Ko Chao (1965), even base: `a ^ p + 1` is not a square for a prime `p ≥ 5`. -/
def H3 : Prop := ∀ a c p : ℕ, p.Prime → 5 ≤ p → 2 ≤ a → Even a →
  (¬ ∃ k : ℕ, a ^ p = 2 ^ k) → a ^ p + 1 = c ^ 2 → False

/-- Mihailescu (2004): `a ^ p + 1 = c ^ q` has no solution for distinct odd primes `p`, `q`. -/
def H4 : Prop := ∀ a c p q : ℕ, p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → p ≠ q → 2 ≤ a →
  (¬ ∃ k : ℕ, a ^ p = 2 ^ k) → (¬ ∃ k : ℕ, c ^ q = 2 ^ k) → a ^ p + 1 = c ^ q → False

-- Elementary lemmas used by the reduction.

/-- `m ^ k` with `k ≥ 2` is a prime power `b ^ r` (`r = minFac k`). -/
theorem pow_eq_pow_prime (m k : ℕ) (hk : 2 ≤ k) : ∃ b r : ℕ, r.Prime ∧ m ^ k = b ^ r := by
  have hr : k.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨t, ht⟩ := Nat.minFac_dvd k
  refine ⟨m ^ t, k.minFac, hr, ?_⟩
  calc m ^ k = m ^ (k.minFac * t) := by rw [← ht]
    _ = (m ^ t) ^ k.minFac := by rw [← pow_mul, mul_comm]

/-- Two squares never differ by `1`, except `0` and `1`. -/
theorem sq_add_one_ne_sq (a c : ℕ) (ha : 1 ≤ a) : a ^ 2 + 1 ≠ c ^ 2 := by
  intro h
  have hac : a < c := by
    by_contra hle
    have : c ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  nlinarith

/-- `(b + 1) ^ r ≥ b ^ r + 3` for `r ≥ 3` and `b ≥ 1`. -/
theorem succ_pow_ge (b : ℕ) (hb : 1 ≤ b) : ∀ r : ℕ, 3 ≤ r → b ^ r + 3 ≤ (b + 1) ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => nlinarith [pow_pos (show 0 < b by omega) 2]
  | succ n hn ih =>
    rw [pow_succ, pow_succ]
    nlinarith [pow_pos (show 0 < b by omega) n]

/-- Two `r`-th powers (`r ≥ 3`) never differ by `1`, except `0` and `1`. -/
theorem pow_add_one_ne_pow (a c r : ℕ) (ha : 1 ≤ a) (hr : 3 ≤ r) : a ^ r + 1 ≠ c ^ r := by
  intro h
  rcases Nat.lt_or_ge a c with hac | hac
  · have h1 := succ_pow_ge a ha r hr
    have h2 : (a + 1) ^ r ≤ c ^ r := Nat.pow_le_pow_left hac r
    omega
  · have : c ^ r ≤ a ^ r := Nat.pow_le_pow_left hac r
    omega

/-- Two `r`-th powers (`r ≥ 3`) never differ by `2`. -/
theorem pow_add_two_ne_pow (b c r : ℕ) (hr : 3 ≤ r) : b ^ r + 2 ≠ c ^ r := by
  intro h
  rcases Nat.lt_or_ge b c with hbc | hbc
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [zero_pow (by omega), zero_add] at h
      rcases (show c = 1 ∨ 2 ≤ c by omega) with rfl | hc
      · simp at h
      · have : 2 ^ r ≤ c ^ r := Nat.pow_le_pow_left hc r
        have : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
        omega
    · have h1 := succ_pow_ge b hb r hr
      have h2 : (b + 1) ^ r ≤ c ^ r := Nat.pow_le_pow_left hbc r
      omega
  · have : c ^ r ≤ b ^ r := Nat.pow_le_pow_left hbc r
    omega

/-- The odd half of Lebesgue's theorem: for odd `a` and `q ≥ 3`, `a ^ 2 + 1` is not a `q`-th
power, since `a ^ 2 + 1 ≡ 2 (mod 8)`. -/
theorem odd_sq_add_one_ne_pow (a c q : ℕ) (ha : Odd a) (hq : 3 ≤ q) : a ^ 2 + 1 ≠ c ^ q := by
  intro h
  have ha8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by
    rcases ha with ⟨t, rfl⟩; omega
  have hsq : (a ^ 2 + 1) % 8 = 2 := by
    rcases ha8 with h8 | h8 | h8 | h8 <;> simp [Nat.add_mod, Nat.pow_mod, h8]
  rcases Nat.even_or_odd c with ⟨s, rfl⟩ | hc
  · have h8 : 8 ∣ (s + s) ^ q := by
      have h2 : (s + s) ^ q = 2 ^ q * s ^ q := by rw [← two_mul, mul_pow]
      rw [h2]
      exact Dvd.dvd.mul_right (by
        have : 2 ^ 3 ∣ 2 ^ q := Nat.pow_dvd_pow 2 hq
        simpa using this) _
    omega
  · have hco : Odd (c ^ q) := hc.pow
    rw [← h] at hco
    rcases hco with ⟨t, ht⟩
    omega

/-- The odd-base half of Ko Chao's theorem: for odd `a` and `p ≥ 3`, `a ^ p + 1` is not a
square: `c = e + 1` with `e (e + 2) = a ^ p` and `e`, `e + 2` coprime `p`-th powers. -/
theorem odd_pow_add_one_ne_sq (a c p : ℕ) (ha : Odd a) (hp : 3 ≤ p) : a ^ p + 1 ≠ c ^ 2 := by
  intro h
  have hap : Odd (a ^ p) := ha.pow
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨e, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
  have he : e * (e + 2) = a ^ p := by nlinarith [h]
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ⟨t, rfl⟩ | hodd
    · exfalso
      rcases hap with ⟨u, hu⟩
      have : (t + t) * (t + t + 2) = 2 * (2 * t * (t + 1)) := by ring
      omega
    · exact hodd
  have hcop : Nat.Coprime e (e + 2) := by
    rw [Nat.coprime_self_add_right]
    exact (Nat.coprime_two_right).mpr heodd
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop) he
  obtain ⟨t, ht⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm)
    (by rw [mul_comm]; exact he)
  exact pow_add_two_ne_pow s t p hp (by rw [← hs, ← ht])

/-- An odd prime is at least `3`. -/
theorem three_le_of_prime_ne_two {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : 3 ≤ p := by
  have := hp.two_le
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a080262_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 x hx hx1 hnp
  exfalso
  obtain ⟨a0, b0, ha0, hb0, hab⟩ := hx
  obtain ⟨c0, d0, hc0, hd0, hcd⟩ := hx1
  obtain ⟨a, p, hp, hap⟩ := pow_eq_pow_prime a0 b0 hb0
  obtain ⟨c, q, hq, hcq⟩ := pow_eq_pow_prime c0 d0 hd0
  have hxa : x = a ^ p := by rw [← hab, hap]
  have hxc : x + 1 = c ^ q := by rw [← hcd, hcq]
  have hnx : ¬ ∃ k : ℕ, a ^ p = 2 ^ k := fun ⟨k, hk⟩ => hnp (Or.inl ⟨k, hxa ▸ hk⟩)
  have hnc : ¬ ∃ k : ℕ, c ^ q = 2 ^ k := fun ⟨k, hk⟩ => hnp (Or.inr ⟨k, hxc ▸ hk⟩)
  have hx0 : 1 ≤ x := by
    rw [← hab]
    exact Nat.one_le_pow _ _ ha0
  have heq : a ^ p + 1 = c ^ q := by rw [← hxa, hxc]
  -- the bases are at least 2
  have ha2 : 2 ≤ a := by
    rcases (show a = 0 ∨ a = 1 ∨ 2 ≤ a by omega) with h0 | h0 | h0
    · subst h0
      rw [zero_pow hp.ne_zero] at hxa
      omega
    · subst h0
      exact absurd ⟨0, by simp⟩ hnx
    · exact h0
  -- case analysis on the two prime exponents
  rcases hp.eq_two_or_odd' with rfl | hpodd
  · rcases hq.eq_two_or_odd' with rfl | hqodd
    · exact sq_add_one_ne_sq a c (by omega) heq
    · have hq2 : q ≠ 2 := by rintro rfl; exact absurd hqodd (by decide)
      rcases Nat.even_or_odd a with hae | hao
      · exact h1 a c q hq hq2 ha2 hae hnx heq
      · exact odd_sq_add_one_ne_pow a c q hao (three_le_of_prime_ne_two hq hq2) heq
  · have hp2 : p ≠ 2 := by rintro rfl; exact absurd hpodd (by decide)
    have hp3 : 3 ≤ p := three_le_of_prime_ne_two hp hp2
    rcases hq.eq_two_or_odd' with rfl | hqodd
    · rcases Nat.even_or_odd a with hae | hao
      · rcases (show p = 3 ∨ 5 ≤ p by
          rcases hpodd with ⟨t, rfl⟩; omega) with rfl | hp5
        · exact h2 a c ha2 hae hnx heq
        · exact h3 a c p hp hp5 ha2 hae hnx heq
      · exact odd_pow_add_one_ne_sq a c p hao hp3 heq
    · have hq2 : q ≠ 2 := by rintro rfl; exact absurd hqodd (by decide)
      by_cases hpq : p = q
      · subst hpq
        exact pow_add_one_ne_pow a c p (by omega) hp3 heq
      · exact h4 a c p q hp hq hp2 hq2 hpq ha2 hnx hnc heq

end OMA.R_oeis_a080262_R1_H1_R1_H2_R1
