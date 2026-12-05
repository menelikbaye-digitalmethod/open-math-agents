import OMAReductions.R_oeis_a174056_R1

-- Credit: @givanse

/-!
# oeis-a174056.R1.H1 split at the published search bound

The step concerns primes `3 + 3 + (2 ^ e - 1) = 2 ^ e + 5` with `2 ^ e - 1` a Mersenne prime and
`e = 3` or `e % 6 = 5`: the only ones should be `13` and `37`.

The OEIS entry A174056 records: "No other terms < 10^1000. Conjecture: these are all the terms."
(Robert Israel, Mar 02 2016). Since `2 ^ e + 5 < 10 ^ 1000` exactly when `e ≤ 3321`, that search
covers the exponents `e ≤ 3321`.

H1 is this finite range. The step proof checks every exponent `e ≤ 3321` of the class:
* for 548 of them `2 ^ e - 1` is composite, certified by the Fermat witness
  `3 ^ (2 ^ e) ≢ 9 (mod 2 ^ e - 1)` (a prime `M` has `3 ^ (M + 1) ≡ 9`), computed by `e` squarings;
* `e = 3` and `e = 5` give `13` and `37`;
* for the Mersenne exponents `e = 17, 89, 107, 521` the number `2 ^ e + 5` is composite, certified by
  `3 ^ (2 ^ e) * 3 ^ 5 ≢ 3 (mod 2 ^ e + 5)`.
All certificates are checked by kernel evaluation.

H2 is the open tail `e > 3321`.
-/

namespace OMA.R_oeis_a174056_R1_H1_R1

/-- The exponents `e ≤ 3321` (the range of the published search). -/
def H1 : Prop := ∀ e : ℕ, e ≤ 3321 → (mersenne e).Prime → (e=3 ∨ e%6=5) →
    (2^e+5).Prime → 2^e+5 ∈ ({13,37} : Set ℕ)

/-- The exponents `e > 3321`. -/
def H2 : Prop := ∀ e : ℕ, 3321 < e → (mersenne e).Prime → (e=3 ∨ e%6=5) →
    (2^e+5).Prime → 2^e+5 ∈ ({13,37} : Set ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a174056_R1.H1 := by
  intro h1 h2 e
  rcases Nat.lt_or_ge 3321 e with h | h
  · exact h2 e h
  · exact h1 e h

end OMA.R_oeis_a174056_R1_H1_R1
