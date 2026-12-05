import OMAStatements.S_oeis_a106044

-- Reduction oeis-a106044.R2 of A106044: Difference between n-th prime and next larger perfect square.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A106044: increase of `a` at exactly the parity changes

Write `p = p_n < q = p_{n+1}` for consecutive primes, `s = ⌊√p⌋`, `t = ⌊√q⌋`, `g = q - p`, and
`a n = (s+1)^2 - p`.  Then

  `a (n+1) - a n = ((t+1)^2 - (s+1)^2) - g = (t-s)(t+s+2) - g`,

and `a (n+1) + a n = 2((t+1)^2 + (s+1)^2) - (p+q)`, so it is odd exactly when `t + s` is odd.
Hence the target is the statement

  `(t-s)(t+s+2) > g  ↔  t + s odd`,  i.e. the gap is short exactly when the indices differ mod 2.

Three cases.
* `t = s`: then `g > 0` and `(t-s)(t+s+2) = 0`, and `t + s` is even: both sides false.  Proved here.
* `t = s + 1`: `(t-s)(t+s+2) = 2s+3` and `t + s` is odd, so the target is exactly `g < 2s+3` (`H1`).
* `t ≥ s + 2`: the gap crosses at least two whole intervals between consecutive squares.  Then the
  target splits by the parity of `t+s` into `H2` (odd: the gap must be shorter than
  `(t-s)(t+s+2) ≈ 2(t-s)√p`) and `H3` (even: the gap must be at least that long).
  No such pair is known (it would put two consecutive Legendre intervals without primes); in the
  range checked below the case is empty.

This is strictly weaker than the reduction `oeis-a106044.R1`, whose second hypothesis `H1` says the
case `t ≥ s+2` never occurs at all: here that case is split into two gap-size conditions, and `H1`
is kept only for `t = s + 1`, where it is exactly the needed bound.

Numerical check (all primes below `2·10^8`, `n = 1..11078936`): `t - s ∈ {0,1}`, so cases 1 and 2
cover everything; `H1` holds throughout, with `max (q-p)/(2s+3) = 14/23` at `n = 29` (`p = 113`).
The target itself was verified for all those `n`.
-/

namespace OMA.R_oeis_a106044_R2

open OMA.S_oeis_a106044

/-- `H1`: a prime gap that crosses exactly one square, `t = s + 1`, is shorter than `2s + 3`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
    Nat.sqrt (Nat.nth Nat.Prime (n + 1)) = Nat.sqrt (Nat.nth Nat.Prime n) + 1 →
    Nat.nth Nat.Prime (n + 1) < Nat.nth Nat.Prime n + 2 * Nat.sqrt (Nat.nth Nat.Prime n) + 3

/-- `H2`: a prime gap that crosses at least two squares and has `t + s` odd is shorter than
`(t-s)(t+s+2)`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
    Nat.sqrt (Nat.nth Nat.Prime n) + 2 ≤ Nat.sqrt (Nat.nth Nat.Prime (n + 1)) →
    Odd (Nat.sqrt (Nat.nth Nat.Prime n) + Nat.sqrt (Nat.nth Nat.Prime (n + 1))) →
    Nat.nth Nat.Prime (n + 1) <
      Nat.nth Nat.Prime n +
        (Nat.sqrt (Nat.nth Nat.Prime (n + 1)) - Nat.sqrt (Nat.nth Nat.Prime n)) *
          (Nat.sqrt (Nat.nth Nat.Prime (n + 1)) + Nat.sqrt (Nat.nth Nat.Prime n) + 2)

/-- `H3`: a prime gap that crosses at least two squares and has `t + s` even is at least
`(t-s)(t+s+2)` long. -/
def H3 : Prop := ∀ n : ℕ, 1 ≤ n →
    Nat.sqrt (Nat.nth Nat.Prime n) + 2 ≤ Nat.sqrt (Nat.nth Nat.Prime (n + 1)) →
    Even (Nat.sqrt (Nat.nth Nat.Prime n) + Nat.sqrt (Nat.nth Nat.Prime (n + 1))) →
    Nat.nth Nat.Prime n +
        (Nat.sqrt (Nat.nth Nat.Prime (n + 1)) - Nat.sqrt (Nat.nth Nat.Prime n)) *
          (Nat.sqrt (Nat.nth Nat.Prime (n + 1)) + Nat.sqrt (Nat.nth Nat.Prime n) + 2) ≤
      Nat.nth Nat.Prime (n + 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a106044.main := by
  intro h1 h2 h3 n hn
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) := hmono (Nat.lt_succ_self n)
  have hp3 : 3 ≤ Nat.nth Nat.Prime n := by
    have := hmono.monotone hn
    rwa [Nat.nth_prime_one_eq_three] at this
  have hq3 : 3 ≤ Nat.nth Nat.Prime (n + 1) := by
    have := hmono.monotone (by omega : 1 ≤ n + 1)
    rwa [Nat.nth_prime_one_eq_three] at this
  have hpodd : Odd (Nat.nth Nat.Prime n) :=
    (Nat.prime_nth_prime n).odd_of_ne_two (by omega)
  have hqodd : Odd (Nat.nth Nat.Prime (n + 1)) :=
    (Nat.prime_nth_prime (n + 1)).odd_of_ne_two (by omega)
  have hpo : Nat.nth Nat.Prime n % 2 = 1 := Nat.odd_iff.mp hpodd
  have hpo' : Nat.nth Nat.Prime (n + 1) % 2 = 1 := Nat.odd_iff.mp hqodd
  have hs1 := Nat.lt_succ_sqrt (Nat.nth Nat.Prime n)
  have ht1 := Nat.lt_succ_sqrt (Nat.nth Nat.Prime (n + 1))
  have ht0 := Nat.sqrt_le' (Nat.nth Nat.Prime (n + 1))
  have hs0 := Nat.sqrt_le' (Nat.nth Nat.Prime n)
  have hst := Nat.sqrt_le_sqrt hlt.le
  have hH1 := h1 n hn
  have hH2 := h2 n hn
  have hH3 := h3 n hn
  unfold a
  rw [Nat.odd_iff]
  generalize Nat.nth Nat.Prime n = p at *
  generalize Nat.nth Nat.Prime (n + 1) = q at *
  generalize hs : Nat.sqrt p = s at *
  generalize ht : Nat.sqrt q = t at *
  simp only [Nat.succ_eq_add_one] at hs1 ht1
  rcases (by omega : t = s ∨ t = s + 1 ∨ s + 2 ≤ t) with h | h | h
  · subst h
    have e : (t + 1) ^ 2 = (t + 1) * (t + 1) := sq _
    rw [e]
    generalize (t + 1) * (t + 1) = A at *
    constructor <;> intro <;> omega
  · subst h
    have hg := hH1 rfl
    have e1 : (s + 1) ^ 2 = (s + 1) * (s + 1) := sq _
    have e2 : (s + 1 + 1) ^ 2 = (s + 1) * (s + 1) + 2 * s + 3 := by ring
    have e3 : (s + 1) ^ 2 ≤ q := ht0
    rw [e1] at e3
    rw [e1, e2]
    generalize (s + 1) * (s + 1) = A at *
    constructor <;> intro <;> omega
  · rw [← Nat.odd_iff]
    have hst' : s ≤ t := by omega
    have hBq : (s + 1) ^ 2 ≤ q := (Nat.pow_le_pow_left (by omega : s + 1 ≤ t) 2).trans ht0
    have hAB : (t + 1) ^ 2 = (s + 1) ^ 2 + (t - s) * (t + s + 2) := by
      obtain ⟨d, rfl⟩ : ∃ d, t = s + d := ⟨t - s, (Nat.add_sub_cancel' hst').symm⟩
      simp only [Nat.add_sub_cancel_left]
      ring
    set P := (t - s) * (t + s + 2) with hP
    have ht1' : q < (s + 1) ^ 2 + P := by
      rw [← hAB]
      simpa [pow_two] using ht1
    have hs1' : p < (s + 1) ^ 2 := by simpa [pow_two] using hs1
    have hkey : ((t + 1) ^ 2 - q > (s + 1) ^ 2 - p) ↔ (q - p < P) := by
      rw [hAB]
      constructor <;> intro hh <;> omega
    have hpari : Odd (((t + 1) ^ 2 - q) + ((s + 1) ^ 2 - p)) ↔ Odd (s + t) := by
      have hq_le : q ≤ (t + 1) ^ 2 := by rw [pow_two]; omega
      have hA : Odd ((t + 1) ^ 2) ↔ Even t := by
        rw [Nat.odd_pow_iff (e := 2) (by norm_num)]
        exact Nat.odd_add_one.trans Nat.not_odd_iff_even
      have hB : Odd ((s + 1) ^ 2) ↔ Even s := by
        rw [Nat.odd_pow_iff (e := 2) (by norm_num)]
        exact Nat.odd_add_one.trans Nat.not_odd_iff_even
      have h1 : Odd ((t + 1) ^ 2 - q) ↔ Odd t := by
        rw [Nat.odd_sub hq_le, hA,
          show Even q ↔ False from ⟨fun hh => (Nat.not_even_iff_odd.mpr hqodd) hh, False.elim⟩]
        simp
      have h2 : Odd ((s + 1) ^ 2 - p) ↔ Odd s := by
        rw [Nat.odd_sub (m := (s + 1) ^ 2) (n := p) hs1'.le, hB,
          show Even p ↔ False from ⟨fun hh => (Nat.not_even_iff_odd.mpr hpodd) hh, False.elim⟩]
        simp
      have hE : Even ((s + 1) ^ 2 - p) ↔ Even s := by
        rw [← Nat.not_odd_iff_even, h2, Nat.not_odd_iff_even]
      rw [Nat.odd_add, hE, h1, Nat.odd_add]
      rw [show Even s ↔ ¬ Odd s from Nat.not_odd_iff_even.symm,
        show Even t ↔ ¬ Odd t from Nat.not_odd_iff_even.symm]
      by_cases hot : Odd t <;> by_cases hos : Odd s <;> simp [hot, hos]
    rw [hpari, hkey]
    constructor
    · intro hlt2
      by_contra hno
      have hev : Even (s + t) := Nat.not_odd_iff_even.mp hno
      have hge := hH3 h hev
      omega
    · intro ho
      have hlt2 := hH2 h ho
      omega

end OMA.R_oeis_a106044_R2
