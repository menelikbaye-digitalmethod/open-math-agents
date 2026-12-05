import FormalConjectures.Wikipedia.ButsonHadamardMatrix

/-!
# Butson's prime divisibility theorem

Rows `0` and `1` are orthogonal, so `∑ j, ζ ^ f j = 0` for a primitive `p`-th root of unity `ζ`
and exponents `f j`. Hence the minimal polynomial of `ζ` over `ℤ`, which is the `p`-th cyclotomic
polynomial, divides `∑ j, X ^ f j`. Evaluating both at `1` gives `p ∣ n`. No counting of
exponent multiplicities is needed.
-/

open Polynomial

theorem OMA.solution : type_of% @ButsonHadamardMatrix.butson_prime_divisibility := by
  rintro p (_ | _ | n) hp hn ⟨M, _, hpow, horth⟩ <;> try omega
  have := Fact.mk hp
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne_zero
  choose f hf using fun j => hζ.eq_pow_of_pow_eq_one (show (M 0 j * star (M 1 j)) ^ p = 1 by
    simp [mul_pow, ← map_pow, hpow])
  zify
  simpa [← cyclotomic_eq_minpoly hζ hp.pos, eval_finsetSum] using eval_dvd (x := 1)
    (minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp.pos) (p := ∑ j, X ^ f j) (by
      simpa [Matrix.mul_apply, hf] using congr_fun (congr_fun horth 0) 1))
