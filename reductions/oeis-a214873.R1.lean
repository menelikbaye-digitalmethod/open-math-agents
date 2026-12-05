import OMAStatements.S_oeis_a214873
import Mathlib

-- Reduction oeis-a214873.R1 of oeis-a214873
-- Credit: @7fff-zip
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Lucas numbers and Mersenne numbers at the terms of A214873: why `2p + 1` divides the gcd

The target: for every term `p > 23` of A214873 (`p` and `q = 2p + 1` prime, `p + 1` highly
composite), `gcd(L(p), 2^p - 1) = q`, where `L` is the Lucas sequence.

Proved here (`main`, from `H1`): `q` divides both `L(p)` and `2^p - 1`. This is the classical
quadratic-residue argument.
* `p + 1 ≥ 60`: the primes `p` in `24..58` with `2p + 1` prime are `29, 41, 53`, and
  `p + 1 = 30, 42, 54` is not highly composite, since `d(24) = 8` already.
* By `H1`, `60 ∣ p + 1`, so `p ≡ 3 (mod 4)` and `p ≡ 4 (mod 5)`; hence `q ≡ 7 (mod 8)` and
  `q ≡ 4 (mod 5)`.
* `q ≡ 7 (mod 8)`: `2` is a square mod `q` (second supplement), so `2^p = 2^((q-1)/2) ≡ 1`
  (Euler's criterion) and `q ∣ 2^p - 1`.
* `q ≡ 4 (mod 5)`: by quadratic reciprocity `5` is a square mod `q`, say `s^2 = 5` in `ZMod q`.
  With `α = (1 + s)/2`, `β = (1 - s)/2` one has `α + β = 1`, `αβ = -1`, hence
  `L(n) = α^n + β^n` in `ZMod q` for every `n`. Fermat gives `(α^p)^2 = α^(q-1) = 1`, and
  `α^p β^p = (-1)^p = -1`, so `β^p = -α^p` and `L(p) ≡ 0 (mod q)`.
* With `H2`, `gcd(L(p), 2^p - 1) ∣ q` and `q ∣ gcd(L(p), 2^p - 1)` give the target.

Left as hypotheses:
* `H1` (a consequence of the structure theorem of S. Ramanujan, Highly composite numbers,
  Proc. London Math. Soc. (2) 14 (1915) 347-409, that the exponents are non-increasing):
  every highly composite number `m ≥ 60` is divisible by `60`. The standard exchange argument:
  if a prime `l` does not divide `m` but a larger prime `r` does, then `m l / r < m` has at least
  as many divisors; this forces `5 ∣ m` (the numbers `2^a 3^b ≥ 60` lose to `5m/6`, `5m/8` or
  `5m/9`), then `3 ∣ m`, and `4 ∣ m` (if `2 ∥ m` then `4m/5` wins). A kernel-checked proof is
  held, to be filed as its step.
* `H2`: for the terms `p > 23`, `gcd(L(p), 2^p - 1)` divides `2p + 1`. Given the part proved
  here, this is exactly what is left of the conjecture: no prime other than `q` divides both
  numbers, and `q^2` does not divide both. A common factor `q^2` would make `q` at the same
  time a base-2 Wieferich prime (`2^(q-1) - 1 = (2^p - 1)(2^p + 1)` and `q ∤ 2^p + 1`) and a
  Wall-Sun-Sun prime (`q^2 ∣ L(p)` and `q ∤ F(p)` give `q^2 ∣ F(p) L(p) = F(q-1)`); no prime of
  either kind is known except the Wieferich primes `1093` and `3511`, which are not of this
  form. H2 is open and believed for heuristic reasons: a common prime factor `r ≠ q` must
  satisfy `r ≡ 1 (mod 2p)` (it divides `2^p - 1`) and divide `L(p)`, an event of probability
  about `(2p/r)^2` for each candidate `r = 2kp + 1`, so the expected number of such `r` is
  `O(1/log p)`; and the terms are sparse (they need `p + 1` highly composite and `p, 2p + 1`
  prime). Checked outside Lean (PARI/GP): the gcd equals `q` for the terms
  `p = 179, 239, 359, 719, 5039, 55439`; for the next term `p = 665279`, `q^2` divides neither
  number and no prime `r = 2kp + 1` with `2 ≤ k ≤ 20000` divides both.
-/

namespace OMA.R_oeis_a214873_R1

open OMA.S_oeis_a214873

/-- Every highly composite number `m ≥ 60` is divisible by `60` (after Ramanujan, 1915). -/
def H1 : Prop :=
  ∀ m : ℕ, IsHighlyComposite m → 60 ≤ m → 60 ∣ m

/-- The open part: for the terms `p > 23` of A214873, `gcd(L(p), 2^p - 1)` divides `2p + 1`. -/
def H2 : Prop :=
  ∀ p ∈ terms, 23 < p → Nat.gcd (lucas p) (2 ^ p - 1) ∣ 2 * p + 1

-- Proved part: `2p + 1` divides both `L(p)` and `2^p - 1`.

/-- Binet's formula for the Lucas numbers in any commutative ring, from the two symmetric
functions `α + β = 1` and `α β = -1`. -/
theorem lucas_binet {R : Type*} [CommRing R] (α β : R) (hs : α + β = 1) (hm : α * β = -1) :
    ∀ n : ℕ, (lucas n : R) = α ^ n + β ^ n := by
  have hα : α ^ 2 = α + 1 := by linear_combination α * hs - hm
  have hβ : β ^ 2 = β + 1 := by linear_combination β * hs - hm
  have key : ∀ n : ℕ, (lucas n : R) = α ^ n + β ^ n ∧
      (lucas (n + 1) : R) = α ^ (n + 1) + β ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp only [lucas, pow_zero]; norm_num
      · simp only [lucas, zero_add, pow_one, Nat.cast_one]; exact hs.symm
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hl : lucas (n + 1 + 1) = lucas (n + 1) + lucas n := rfl
      rw [hl, Nat.cast_add, ih.1, ih.2]
      linear_combination (-(α ^ n)) * hα - β ^ n * hβ
  exact fun n => (key n).1

/-- The terms above `23` have `p + 1 ≥ 60`. -/
theorem sixty_le {p : ℕ} (hp : p.Prime) (hq : (2 * p + 1).Prime)
    (hc : IsHighlyComposite (p + 1)) (h23 : 23 < p) : 60 ≤ p + 1 := by
  by_contra hlt
  have hp59 : p < 59 := by omega
  have h24 := hc.2 24 (by norm_num) (by omega)
  interval_cases p <;>
    first
    | (norm_num at hp; done)
    | (norm_num at hq; done)
    | (revert h24; decide)

/-- `2p + 1` divides `2^p - 1` when `2p + 1 ≡ 7 (mod 8)` is prime. -/
theorem dvd_two_pow {p : ℕ} (hq : (2 * p + 1).Prime) (h8 : (2 * p + 1) % 8 = 7) :
    2 * p + 1 ∣ 2 ^ p - 1 := by
  have := Fact.mk hq
  have h2 : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (2 * p + 1)) = 0 := by exact_mod_cast h
    have := (ZMod.natCast_eq_zero_iff 2 (2 * p + 1)).1 h'
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hsq : IsSquare (2 : ZMod (2 * p + 1)) :=
    (ZMod.exists_sq_eq_two_iff (by omega)).2 (Or.inr h8)
  have he := (ZMod.euler_criterion (2 * p + 1) h2).1 hsq
  rw [show (2 * p + 1) / 2 = p by omega] at he
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
    Nat.cast_ofNat, he, Nat.cast_one, sub_self]

/-- `2p + 1` divides `L(p)` when `p` is odd and `2p + 1 ≡ 4 (mod 5)` is prime. -/
theorem dvd_lucas {p : ℕ} (hodd : Odd p) (hq : (2 * p + 1).Prime) (h5 : (2 * p + 1) % 5 = 4) :
    2 * p + 1 ∣ lucas p := by
  have := Fact.mk hq
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h2 : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (2 * p + 1)) = 0 := by exact_mod_cast h
    have := (ZMod.natCast_eq_zero_iff 2 (2 * p + 1)).1 h'
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hq5 : IsSquare (((2 * p + 1 : ℕ)) : ZMod 5) := by
    rw [← ZMod.natCast_mod, h5]
    exact ⟨2, by norm_num⟩
  have h5sq : IsSquare (((5 : ℕ)) : ZMod (2 * p + 1)) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by norm_num) (by omega)).1 hq5
  obtain ⟨s, hs⟩ := h5sq
  push_cast at hs
  set i : ZMod (2 * p + 1) := (2 : ZMod (2 * p + 1))⁻¹ with hi_def
  have hi : 2 * i = 1 := mul_inv_cancel₀ h2
  set α : ZMod (2 * p + 1) := (1 + s) * i with hα
  set β : ZMod (2 * p + 1) := (1 - s) * i with hβ
  have hsum : α + β = 1 := by
    rw [hα, hβ]; linear_combination hi
  have hprod : α * β = -1 := by
    rw [hα, hβ]; linear_combination (-(1 + 2 * i)) * hi + i ^ 2 * hs
  have hbin := lucas_binet α β hsum hprod p
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    have h10 : (1 : ZMod (2 * p + 1)) = 0 := by linear_combination hprod
    exact one_ne_zero h10
  have hferm := ZMod.pow_card_sub_one_eq_one hα0
  rw [show 2 * p + 1 - 1 = p * 2 by omega, pow_mul] at hferm
  have huv : α ^ p * β ^ p = -1 := by
    rw [← mul_pow, hprod, hodd.neg_one_pow]
  have hzero : ((lucas p : ℕ) : ZMod (2 * p + 1)) = 0 := by
    rw [hbin]
    linear_combination α ^ p * huv - β ^ p * hferm
  exact (ZMod.natCast_eq_zero_iff _ _).1 hzero

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214873.main := by
  intro h1 h2 p hp h23
  obtain ⟨hpp, hqp, hhc⟩ := hp
  have h60 : 60 ∣ p + 1 := h1 (p + 1) hhc (sixty_le hpp hqp hhc h23)
  have hodd : Odd p := hpp.odd_of_ne_two (by omega)
  have h8 : (2 * p + 1) % 8 = 7 := by omega
  have h5 : (2 * p + 1) % 5 = 4 := by omega
  exact Nat.dvd_antisymm (h2 p ⟨hpp, hqp, hhc⟩ h23)
    (Nat.dvd_gcd (dvd_lucas hodd hqp h5) (dvd_two_pow hqp h8))

end OMA.R_oeis_a214873_R1
