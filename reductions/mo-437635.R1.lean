import OMAStatements.S_mo_437635
import Mathlib

-- Reduction mo-437635.R1 of MathOverflow 437635: every prime q > 5 is x^2 + p y^2 with p < q prime.
-- Credit: @7fff-zip
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Primes `q = x² + p y²` with `p < q` prime: the class-number-one and idoneal forms

Target (`OMA.S_mo_437635.main`): every prime `q > 5` can be written `q = x² + p y²` with
`x, y ∈ ℤ` and `p < q` a prime.

Proved in this file, from `H1` only:
* `p = 3` works for every prime `q ≡ 1 (mod 3)` (Fermat, Euler),
* `p = 2` works for every prime `q ≡ 1, 3 (mod 8)` (Fermat, Euler),
* `p = 7` works for every prime `q ≡ 1, 2, 4 (mod 7)` (the form of discriminant `-28`, class
  number one),
* `p = 5` works for every prime `q ≡ 1, 9 (mod 20)` (`5` is idoneal: the principal genus of
  discriminant `-20`).
The question itself notes the case `p = 3` and that forms of small class number one cover at
least half of the odd primes; this file checks that classical part for `p = 2, 3, 5, 7` and
isolates the exact residual set. The method is the classical one. For `d = 2, 3, 5, 7` the quadratic character of `-d` modulo `q`
is computed from Mathlib's quadratic reciprocity (`legendreSym.quadratic_reciprocity_*`,
`ZMod.exists_sq_eq_neg_two_iff`), so `a² ≡ -d (mod q)` for some `a`. Thue's lemma `H1` then gives
`x ≡ a y (mod q)` with `x, y` not both zero and `x², y² < q` (a prime is not a square), hence
`x² + d y² = k q` with `1 ≤ k ≤ d`. Each value of
`k` other than `1` is removed by a descent or excluded by a congruence modulo `3, 4, 5, 7` or `8`
(for instance `x² + 7 y² = 4 q` forces `x, y` even, and `x² + 7 y² = 3 q` forces `3 ∣ x, y`).

Left as hypotheses:
* `H1` (classical, proved as a step): Thue's lemma. For `q ≥ 1` and any `a` there are integers
  `x, y`, not both zero, with `x² ≤ q`, `y² ≤ q` and `q ∣ x - a y` (pigeonhole on the pairs
  `0 ≤ u, v ≤ ⌊√q⌋`, of which there are more than `q`).
* `H2` (the open part): the statement for the primes not covered above, namely
  `q ≡ 2 (mod 3)`, `q ≡ 3, 5, 6 (mod 7)`, and `q ≡ 7 (mod 8)` or `q ≡ 5 (mod 8)` with
  `q ≡ 2, 3 (mod 5)`; these are 9.4 percent of the primes below `3 · 10^5`. `H2` does not
  mention `H1`. Reasons to believe it: the statement file records that the comments on the
  question report computer checks for every prime `5 < q < 10^6` (repeated here for the primes
  of `H2` below `3 · 10^5`), and with `y = 1` alone
  one needs a prime among the `≈ √q` numbers `q - x²`, of which the Hardy–Littlewood heuristic
  predicts on the order of `√q / log q`. The case `q ≡ 7 (mod 8)` is the heart of it: there
  `x² + p y² = q` forces `p ≡ 3 (mod 4)` (modulo `4`, and `x² + 2 y² ≢ 7 (mod 8)`), and the only
  primes `p ≡ 3 (mod 4)` for which `x² + p y²` has class number one are `3` and `7`.
-/

namespace OMA.R_mo_437635_R1

/-- Thue's lemma: for `q ≥ 1` and any `a`, some `x, y`, not both zero, satisfy `x² ≤ q`,
`y² ≤ q` and `q ∣ x - a y`. -/
def H1 : Prop :=
  ∀ q a : ℕ, 0 < q → ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ x ^ 2 ≤ q ∧ y ^ 2 ≤ q ∧ (q : ℤ) ∣ x - a * y

/-- The open part: the primes `q > 5` that the forms `x² + 2y²`, `x² + 3y²`, `x² + 5y²` and
`x² + 7y²` do not reach are still of the form `x² + p y²` for some prime `p < q`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 5 < q → q % 3 = 2 → (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) →
    (q % 8 = 7 ∨ (q % 8 = 5 ∧ (q % 5 = 2 ∨ q % 5 = 3))) →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ∃ x y : ℤ, x ^ 2 + (p : ℤ) * y ^ 2 = q

-- Quadratic characters, Thue's lemma applied, the four descents, then `main`.

/-- A prime is not the square of an integer. -/
theorem sq_ne_prime {q : ℕ} (hq : q.Prime) (x : ℤ) : x ^ 2 ≠ (q : ℤ) := by
  intro h
  have h' : x.natAbs * x.natAbs = q := by
    have : ((x.natAbs * x.natAbs : ℕ) : ℤ) = q := by
      rw [Nat.cast_mul, ← pow_two, Int.natAbs_sq]; exact h
    exact_mod_cast this
  rw [← h'] at hq
  rcases Nat.prime_mul_iff.mp hq with ⟨hp, h1⟩ | ⟨hp, h1⟩
  · rw [h1] at hp; exact Nat.not_prime_one hp
  · rw [h1] at hp; exact Nat.not_prime_one hp

/-- Euler's criterion via reciprocity: for primes `d ≡ 3 (mod 4)` and odd `q ≠ d`,
`(-d / q) = (q / d)`. -/
theorem leg_neg (d q : ℕ) [Fact d.Prime] [Fact q.Prime] (hd4 : d % 4 = 3) (hq2 : q ≠ 2) :
    legendreSym q (-(d : ℤ)) = legendreSym d q := by
  have hd2 : d ≠ 2 := by omega
  have hmul : legendreSym q (-(d : ℤ)) = legendreSym q (-1) * legendreSym q d := by
    rw [neg_eq_neg_one_mul, legendreSym.mul]
  rw [hmul, legendreSym.at_neg_one hq2]
  have hodd : q % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out)).mpr hq2
  have h4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases h4 with h4 | h4
  · rw [ZMod.χ₄_nat_one_mod_four h4, one_mul]
    exact (legendreSym.quadratic_reciprocity_one_mod_four h4 hd2).symm
  · rw [ZMod.χ₄_nat_three_mod_four h4]
    have := legendreSym.quadratic_reciprocity_three_mod_four h4 hd4
    rw [this]
    ring

theorem sq_neg_of_leg (q : ℕ) [Fact q.Prime] (d : ℕ) (hd : 0 < d) (hdq : d < q)
    (h : legendreSym q (-(d : ℤ)) = 1) : IsSquare (((-(d : ℤ)) : ℤ) : ZMod q) := by
  have hne : (((-(d : ℤ)) : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have : (q : ℤ) ∣ (d : ℤ) := by
      have := dvd_neg.mpr h0
      simpa using this
    have h3 : q ∣ d := by exact_mod_cast this
    have := Nat.le_of_dvd hd h3
    omega
  exact (legendreSym.eq_one_iff (p := q) hne).mp h

/-- From a square root of `-d` modulo `q`, Thue's lemma gives a multiple `k q` of `q`,
`1 ≤ k ≤ d`, represented by `x^2 + d y^2`. -/
theorem key (h1 : H1) (q d : ℕ) (hq : q.Prime) (hd : 0 < d)
    (hsq : IsSquare (((-(d : ℤ)) : ℤ) : ZMod q)) :
    ∃ x y k : ℤ, x ^ 2 + d * y ^ 2 = q * k ∧ 0 < k ∧ k ≤ d := by
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨x, y, hxy, hx, hy, hdvd⟩ := h1 q r.val hq.pos
  have hx' : x ^ 2 < q := lt_of_le_of_ne hx (sq_ne_prime hq x)
  have hy' : y ^ 2 < q := lt_of_le_of_ne hy (sq_ne_prime hq y)
  have hmod : (q : ℤ) ∣ x ^ 2 + d * y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd ⊢
    push_cast at hdvd hr ⊢
    rw [ZMod.natCast_zmod_val] at hdvd
    have hxe : (x : ZMod q) = r * y := by linear_combination hdvd
    rw [hxe]
    linear_combination (-(y : ZMod q) ^ 2) * hr
  obtain ⟨k, hk⟩ := hmod
  have hpos : 0 < x ^ 2 + d * y ^ 2 := by
    rcases hxy with h | h
    · have : 0 < x ^ 2 := by positivity
      have : 0 ≤ (d : ℤ) * y ^ 2 := by positivity
      linarith
    · have : 0 < y ^ 2 := by positivity
      have : (0 : ℤ) < d := by exact_mod_cast hd
      have : 0 ≤ x ^ 2 := by positivity
      nlinarith
  have hlt : x ^ 2 + d * y ^ 2 < q * (d + 1) := by
    have : (d : ℤ) * y ^ 2 ≤ d * q := by
      apply mul_le_mul_of_nonneg_left hy'.le
      positivity
    nlinarith
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
  refine ⟨x, y, k, hk, ?_, ?_⟩
  · by_contra hk0
    push Not at hk0
    have : (q : ℤ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq0.le hk0
    linarith
  · by_contra hk1
    push Not at hk1
    have : (q : ℤ) * (d + 1) ≤ q * k := by
      apply mul_le_mul_of_nonneg_left _ hq0.le
      linarith
    linarith


/-- Reduction modulo `n` of an integer identity. -/
theorem zcast_eq {n : ℕ} {a b : ℤ} (h : a = b) : (a : ZMod n) = (b : ZMod n) := by rw [h]

theorem odd_mod8 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by
  have := (Nat.Prime.mod_two_eq_one_iff_ne_two hq).mpr hq2
  omega

theorem natCast_zmod8 (q : ℕ) : (q : ZMod 8) = ((q % 8 : ℕ) : ZMod 8) :=
  (ZMod.natCast_mod q 8).symm

/-- Descent for `x^2 + 2 y^2`. -/
theorem desc2 (q : ℕ) (x y k : ℤ) (hS : x ^ 2 + 2 * y ^ 2 = q * k) (hk0 : 0 < k) (hk : k ≤ 2) :
    ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = q := by
  interval_cases k
  · exact ⟨x, y, by linarith⟩
  · have hx : (x : ZMod 2) = 0 := by
      have h := zcast_eq (n := 2) hS
      push_cast at h
      revert h
      generalize (x : ZMod 2) = a
      generalize (y : ZMod 2) = b
      generalize (q : ZMod 2) = c
      revert a b c
      decide
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨t, rfl⟩ := hx
    exact ⟨y, t, by push_cast at hS ⊢; linarith⟩

/-- Descent for `x^2 + 3 y^2`. -/
theorem desc3 (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (x y k : ℤ) (hS : x ^ 2 + 3 * y ^ 2 = q * k)
    (hk0 : 0 < k) (hk : k ≤ 3) : ∃ x y : ℤ, x ^ 2 + 3 * y ^ 2 = q := by
  interval_cases k
  · exact ⟨x, y, by linarith⟩
  · exfalso
    have h := zcast_eq (n := 8) hS
    push_cast at h
    rw [natCast_zmod8 q] at h
    rcases odd_mod8 hq hq2 with h8 | h8 | h8 | h8 <;> rw [h8] at h <;> revert h <;>
      generalize (x : ZMod 8) = a <;> generalize (y : ZMod 8) = b <;> revert a b <;> decide
  · have hx : (x : ZMod 3) = 0 := by
      have h := zcast_eq (n := 3) hS
      push_cast at h
      revert h
      generalize (x : ZMod 3) = a
      generalize (y : ZMod 3) = b
      generalize (q : ZMod 3) = c
      revert a b c
      decide
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨t, rfl⟩ := hx
    exact ⟨y, t, by push_cast at hS ⊢; linarith⟩

/-- Descent for `x^2 + 7 y^2`. -/
theorem desc7 (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hq5 : q ≠ 5) (x y k : ℤ)
    (hS : x ^ 2 + 7 * y ^ 2 = q * k) (hk0 : 0 < k) (hk : k ≤ 7) :
    ∃ x y : ℤ, x ^ 2 + 7 * y ^ 2 = q := by
  interval_cases k
  · exact ⟨x, y, by linarith⟩
  · exfalso
    have h := zcast_eq (n := 8) hS
    push_cast at h
    rw [natCast_zmod8 q] at h
    rcases odd_mod8 hq hq2 with h8 | h8 | h8 | h8 <;> rw [h8] at h <;> revert h <;>
      generalize (x : ZMod 8) = a <;> generalize (y : ZMod 8) = b <;> revert a b <;> decide
  · exfalso
    have hxy : (x : ZMod 3) = 0 ∧ (y : ZMod 3) = 0 := by
      have h := zcast_eq (n := 3) hS
      push_cast at h
      revert h
      generalize (x : ZMod 3) = a
      generalize (y : ZMod 3) = b
      generalize (q : ZMod 3) = c
      revert a b c
      decide
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd] at hxy
    obtain ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩ := hxy
    have h3 : (3 : ℤ) ∣ q := ⟨s ^ 2 + 7 * t ^ 2, by push_cast at hS; linarith⟩
    have h3' : 3 ∣ q := by exact_mod_cast h3
    rcases (Nat.dvd_prime hq).mp h3' with h | h
    · omega
    · exact hq3 h.symm
  · have h := zcast_eq (n := 8) hS
    push_cast at h
    rw [natCast_zmod8 q] at h
    have hxy : (x : ZMod 8) * 4 = 0 ∧ (y : ZMod 8) * 4 = 0 := by
      rcases odd_mod8 hq hq2 with h8 | h8 | h8 | h8 <;> rw [h8] at h <;> revert h <;>
        generalize (x : ZMod 8) = a <;> generalize (y : ZMod 8) = b <;> revert a b <;> decide
    have e1 : ((x * 4 : ℤ) : ZMod 8) = 0 := by push_cast; exact hxy.1
    have e2 : ((y * 4 : ℤ) : ZMod 8) = 0 := by push_cast; exact hxy.2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e1 e2
    obtain ⟨s, hs⟩ := e1
    obtain ⟨t, ht⟩ := e2
    have hx2 : x = 2 * s := by push_cast at hs; linarith
    have hy2 : y = 2 * t := by push_cast at ht; linarith
    subst hx2 hy2
    exact ⟨s, t, by linarith⟩
  · exfalso
    have hxy : (x : ZMod 5) = 0 ∧ (y : ZMod 5) = 0 := by
      have h := zcast_eq (n := 5) hS
      push_cast at h
      revert h
      generalize (x : ZMod 5) = a
      generalize (y : ZMod 5) = b
      generalize (q : ZMod 5) = c
      revert a b c
      decide
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd] at hxy
    obtain ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩ := hxy
    have h5 : (5 : ℤ) ∣ q := ⟨s ^ 2 + 7 * t ^ 2, by push_cast at hS; linarith⟩
    have h5' : 5 ∣ q := by exact_mod_cast h5
    rcases (Nat.dvd_prime hq).mp h5' with h | h
    · omega
    · exact hq5 h.symm
  · exfalso
    have h := zcast_eq (n := 8) hS
    push_cast at h
    rw [natCast_zmod8 q] at h
    rcases odd_mod8 hq hq2 with h8 | h8 | h8 | h8 <;> rw [h8] at h <;> revert h <;>
      generalize (x : ZMod 8) = a <;> generalize (y : ZMod 8) = b <;> revert a b <;> decide
  · have hx : (x : ZMod 7) = 0 := by
      have h := zcast_eq (n := 7) hS
      push_cast at h
      revert h
      generalize (x : ZMod 7) = a
      generalize (y : ZMod 7) = b
      generalize (q : ZMod 7) = c
      revert a b c
      decide
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨t, rfl⟩ := hx
    exact ⟨y, t, by push_cast at hS ⊢; linarith⟩


/-- `(-5 / q) = 1` for primes `q ≡ 1, 9 (mod 20)`. -/
theorem leg_neg_five (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (h20 : q % 20 = 1 ∨ q % 20 = 9) :
    legendreSym q (-((5 : ℕ) : ℤ)) = 1 := by
  have hf5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hmul : legendreSym q (-((5 : ℕ) : ℤ)) = legendreSym q (-1) * legendreSym q (5 : ℕ) := by
    rw [neg_eq_neg_one_mul, legendreSym.mul]
  have h4 : q % 4 = 1 := by omega
  rw [hmul, legendreSym.at_neg_one hq2, ZMod.χ₄_nat_one_mod_four h4, one_mul,
    legendreSym.quadratic_reciprocity_one_mod_four (by norm_num : 5 % 4 = 1) hq2,
    legendreSym.mod 5 (q : ℤ)]
  have n4 : ((4 : ℤ) : ZMod 5) ≠ 0 := by
    intro h
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd 4 5).mp h
    omega
  have l4 : legendreSym 5 4 = 1 := (legendreSym.eq_one_iff (p := 5) n4).mpr ⟨2, by rfl⟩
  rcases h20 with c | c
  · have : (q : ℤ) % ((5 : ℕ) : ℤ) = 1 := by push_cast; omega
    rw [this, legendreSym.at_one]
  · have : (q : ℤ) % ((5 : ℕ) : ℤ) = 4 := by push_cast; omega
    rw [this, l4]

theorem natCast_zmod5 (q : ℕ) : (q : ZMod 5) = ((q % 5 : ℕ) : ZMod 5) :=
  (ZMod.natCast_mod q 5).symm

/-- Descent for `x^2 + 5 y^2` on the principal genus `q ≡ 1, 9 (mod 20)`. -/
theorem desc5 (q : ℕ) (h20 : q % 20 = 1 ∨ q % 20 = 9) (x y k : ℤ)
    (hS : x ^ 2 + 5 * y ^ 2 = q * k) (hk0 : 0 < k) (hk : k ≤ 5) :
    ∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = q := by
  have h8 : q % 8 = 1 ∨ q % 8 = 5 := by omega
  have h5 : q % 5 = 1 ∨ q % 5 = 4 := by omega
  interval_cases k
  · exact ⟨x, y, by linarith⟩
  · exfalso
    have h := zcast_eq (n := 8) hS
    push_cast at h
    rw [natCast_zmod8 q] at h
    rcases h8 with c | c <;> rw [c] at h <;> revert h <;>
      generalize (x : ZMod 8) = a <;> generalize (y : ZMod 8) = b <;> revert a b <;> decide
  · exfalso
    have h := zcast_eq (n := 5) hS
    push_cast at h
    rw [natCast_zmod5 q] at h
    rcases h5 with c | c <;> rw [c] at h <;> revert h <;>
      generalize (x : ZMod 5) = a <;> generalize (y : ZMod 5) = b <;> revert a b <;> decide
  · have h := zcast_eq (n := 8) hS
    push_cast at h
    rw [natCast_zmod8 q] at h
    have hxy : (x : ZMod 8) * 4 = 0 ∧ (y : ZMod 8) * 4 = 0 := by
      rcases h8 with c | c <;> rw [c] at h <;> revert h <;>
        generalize (x : ZMod 8) = a <;> generalize (y : ZMod 8) = b <;> revert a b <;> decide
    have e1 : ((x * 4 : ℤ) : ZMod 8) = 0 := by push_cast; exact hxy.1
    have e2 : ((y * 4 : ℤ) : ZMod 8) = 0 := by push_cast; exact hxy.2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e1 e2
    obtain ⟨s, hs⟩ := e1
    obtain ⟨t, ht⟩ := e2
    have hx2 : x = 2 * s := by push_cast at hs; linarith
    have hy2 : y = 2 * t := by push_cast at ht; linarith
    subst hx2 hy2
    exact ⟨s, t, by linarith⟩
  · have hx : (x : ZMod 5) = 0 := by
      have h := zcast_eq (n := 5) hS
      push_cast at h
      revert h
      generalize (x : ZMod 5) = a
      generalize (y : ZMod 5) = b
      generalize (q : ZMod 5) = c
      revert a b c
      decide
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨t, rfl⟩ := hx
    exact ⟨y, t, by push_cast at hS ⊢; linarith⟩

/-- `p = 3` for `q ≡ 1 (mod 3)`. -/
theorem case3 (h1 : H1) (q : ℕ) (hq : q.Prime) (h5 : 5 < q) (c3 : q % 3 = 1) :
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ∃ x y : ℤ, x ^ 2 + (p : ℤ) * y ^ 2 = q := by
  have hfq : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by omega
  have hf3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hleg : legendreSym q (-((3 : ℕ) : ℤ)) = 1 := by
    rw [leg_neg 3 q (by norm_num) hq2, legendreSym.mod 3 (q : ℤ)]
    have : (q : ℤ) % ((3 : ℕ) : ℤ) = 1 := by push_cast; omega
    rw [this, legendreSym.at_one]
  obtain ⟨x, y, k, hS, hk0, hk⟩ := key h1 q 3 hq (by norm_num)
    (sq_neg_of_leg q 3 (by norm_num) (by omega) hleg)
  push_cast at hS hk
  obtain ⟨x, y, hxy⟩ := desc3 q hq hq2 x y k hS hk0 hk
  exact ⟨3, Nat.prime_three, by omega, x, y, by exact_mod_cast hxy⟩

/-- `p = 2` for `q ≡ 1, 3 (mod 8)`. -/
theorem case2 (h1 : H1) (q : ℕ) (hq : q.Prime) (h5 : 5 < q) (c2 : q % 8 = 1 ∨ q % 8 = 3) :
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ∃ x y : ℤ, x ^ 2 + (p : ℤ) * y ^ 2 = q := by
  have hfq : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by omega
  have hsq : IsSquare (((-((2 : ℕ) : ℤ)) : ℤ) : ZMod q) := by
    have := (ZMod.exists_sq_eq_neg_two_iff hq2).mpr c2
    push_cast
    exact this
  obtain ⟨x, y, k, hS, hk0, hk⟩ := key h1 q 2 hq (by norm_num) hsq
  push_cast at hS hk
  obtain ⟨x, y, hxy⟩ := desc2 q x y k hS hk0 hk
  exact ⟨2, Nat.prime_two, by omega, x, y, by exact_mod_cast hxy⟩

/-- `p = 7` for `q ≡ 1, 2, 4 (mod 7)`. -/
theorem case7 (h1 : H1) (q : ℕ) (hq : q.Prime) (h5 : 5 < q)
    (c7 : q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4) :
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ∃ x y : ℤ, x ^ 2 + (p : ℤ) * y ^ 2 = q := by
  have hfq : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ≠ 3 := by omega
  have hq5 : q ≠ 5 := by omega
  have hf7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hq7 : 7 < q := by omega
  have hleg : legendreSym q (-((7 : ℕ) : ℤ)) = 1 := by
    rw [leg_neg 7 q (by norm_num) hq2, legendreSym.mod 7 (q : ℤ)]
    have n2 : ((2 : ℤ) : ZMod 7) ≠ 0 := by
      intro h
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 7).mp h
      omega
    have n4 : ((4 : ℤ) : ZMod 7) ≠ 0 := by
      intro h
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd 4 7).mp h
      omega
    have l2 : legendreSym 7 2 = 1 := (legendreSym.eq_one_iff (p := 7) n2).mpr ⟨3, by rfl⟩
    have l4 : legendreSym 7 4 = 1 := (legendreSym.eq_one_iff (p := 7) n4).mpr ⟨2, by rfl⟩
    rcases c7 with c | c | c
    · have : (q : ℤ) % ((7 : ℕ) : ℤ) = 1 := by push_cast; omega
      rw [this, legendreSym.at_one]
    · have : (q : ℤ) % ((7 : ℕ) : ℤ) = 2 := by push_cast; omega
      rw [this, l2]
    · have : (q : ℤ) % ((7 : ℕ) : ℤ) = 4 := by push_cast; omega
      rw [this, l4]
  obtain ⟨x, y, k, hS, hk0, hk⟩ := key h1 q 7 hq (by norm_num)
    (sq_neg_of_leg q 7 (by norm_num) hq7 hleg)
  push_cast at hS hk
  obtain ⟨x, y, hxy⟩ := desc7 q hq hq2 hq3 hq5 x y k hS hk0 hk
  exact ⟨7, by norm_num, hq7, x, y, by exact_mod_cast hxy⟩

/-- `p = 5` for `q ≡ 1, 9 (mod 20)`. -/
theorem case5 (h1 : H1) (q : ℕ) (hq : q.Prime) (h5 : 5 < q)
    (c5 : q % 20 = 1 ∨ q % 20 = 9) :
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ∃ x y : ℤ, x ^ 2 + (p : ℤ) * y ^ 2 = q := by
  have hfq : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by omega
  have hsq := sq_neg_of_leg q 5 (by norm_num) h5 (leg_neg_five q hq2 c5)
  obtain ⟨x, y, k, hS, hk0, hk⟩ := key h1 q 5 hq (by norm_num) hsq
  push_cast at hS hk
  obtain ⟨x, y, hxy⟩ := desc5 q c5 x y k hS hk0 hk
  exact ⟨5, by norm_num, h5, x, y, by exact_mod_cast hxy⟩

/-- The residue bookkeeping modulo `40` for the classes left to `H2`. -/
theorem resid40 (q : ℕ) (hodd : q % 2 = 1) (c2 : ¬ (q % 8 = 1 ∨ q % 8 = 3)) (h5ne : q % 5 ≠ 0)
    (c5 : ¬ (q % 20 = 1 ∨ q % 20 = 9)) :
    q % 8 = 7 ∨ (q % 8 = 5 ∧ (q % 5 = 2 ∨ q % 5 = 3)) := by
  have e2 : q % 2 = q % 40 % 2 := (Nat.mod_mod_of_dvd q (by norm_num)).symm
  have e8 : q % 8 = q % 40 % 8 := (Nat.mod_mod_of_dvd q (by norm_num)).symm
  have e5 : q % 5 = q % 40 % 5 := (Nat.mod_mod_of_dvd q (by norm_num)).symm
  have e20 : q % 20 = q % 40 % 20 := (Nat.mod_mod_of_dvd q (by norm_num)).symm
  rw [e2] at hodd
  rw [e8] at c2 ⊢
  rw [e5] at h5ne ⊢
  rw [e20] at c5
  have hr : q % 40 < 40 := Nat.mod_lt q (by norm_num)
  generalize q % 40 = r at hodd c2 h5ne c5 hr ⊢
  interval_cases r <;> simp_all

/-- The residue bookkeeping modulo `7`. -/
theorem resid7 (q : ℕ) (h7ne : q % 7 ≠ 0) (c7 : ¬ (q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4)) :
    q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6 := by
  omega

/-- Every prime `q > 5` falls under `p = 3, 2, 7, 5` or under `H2`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_437635.main := by
  intro h1 h2 q hq h5
  have hodd : q % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hq).mpr (by omega)
  have h3ne : q % 3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h5ne : q % 5 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  by_cases c3 : q % 3 = 1
  · exact case3 h1 q hq h5 c3
  by_cases c2 : q % 8 = 1 ∨ q % 8 = 3
  · exact case2 h1 q hq h5 c2
  have h7ne : q % 7 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · omega
    · subst h'; omega
  by_cases c7 : q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4
  · exact case7 h1 q hq h5 c7
  by_cases c5 : q % 20 = 1 ∨ q % 20 = 9
  · exact case5 h1 q hq h5 c5
  exact h2 q hq h5 (by omega) (resid7 q h7ne c7) (resid40 q hodd c2 h5ne c5)

end OMA.R_mo_437635_R1
