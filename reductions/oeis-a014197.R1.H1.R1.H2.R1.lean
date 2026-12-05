import OMAReductions.R_oeis_a014197_R1_H1_R1
import Mathlib

/-!
# The residual step `oeis-a014197.R1.H1.R1.H2`: splitting by 5 and 11

Target: step `oeis-a014197.R1.H1.R1.H2`, i.e. for `x > 0` with `1806² ∣ x`, `8 ∣ x`, and every
listed prime dividing `x` at least squared, a second preimage of `x` under `φ`.

Besides the `down` switch used in `H1` (`x = p m`, `p ∤ m`, `rad (p - 1) ⊆ rad m` gives the partner
`(p - 1) m`), there is an `up` switch: if `q` is prime, `q ∤ x`, `q - 1 ∣ x` and
`rad (q - 1) ⊆ rad (x / (q - 1))`, then `y = q * (x / (q - 1))` has
`φ(y) = (q - 1) * φ(x / (q - 1)) = φ(x)`.

* `H1`: `5 ∤ x`; the up switch at `q = 5` works because `q - 1 = 4` and `8 ∣ x`.
* `H2`: `5 ∣ x`, `11 ∤ x`; the up switch at `q = 11` works because `q - 1 = 10` and `5² ∣ x`
  (5 is listed, so `5 ∣ x` gives `5² ∣ x`).
* `H3`: `5 ∣ x`, `11 ∣ x`, `11² ∤ x`; the down switch at `p = 11` works because `rad 10 ⊆ rad (x/11)`.
* `H4`: the residual `5 ∣ x`, `11² ∣ x`.
-/

namespace OMA.R_oeis_a014197_R1_H1_R1_H2_R1

/-- If every prime factor of `a` divides `m`, then `φ (a m) = a φ(m)`. -/
theorem tot_mul_sub (a m : ℕ) (ha : a ≠ 0) (hm : m ≠ 0)
    (h : a.primeFactors ⊆ m.primeFactors) : Nat.totient (a * m) = a * Nat.totient m := by
  have e : (a * m).primeFactors = m.primeFactors := by
    rw [Nat.primeFactors_mul ha hm, Finset.union_eq_right.2 h]
  have h1 := Nat.totient_mul_prod_primeFactors (a * m)
  have h2 := Nat.totient_mul_prod_primeFactors m
  rw [e] at h1
  have hP : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  apply Nat.eq_of_mul_eq_mul_right hP
  rw [h1, mul_assoc a (Nat.totient m), h2]
  ring

def H1 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x) →
  ¬ 5 ∣ x →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

def H2 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x) →
  5 ∣ x → ¬ 11 ∣ x →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

def H3 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x) →
  5 ∣ x → 11 ∣ x → ¬ 11 ^ 2 ∣ x →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

def H4 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x) →
  5 ∣ x → 11 ^ 2 ∣ x →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a014197_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 x hx hd h8 hP
  by_cases h5 : 5 ∣ x
  · by_cases h11 : 11 ∣ x
    · by_cases h121 : 11 ^ 2 ∣ x
      · exact h4 x hx hd h8 hP h5 h121
      · exact h3 x hx hd h8 hP h5 h11 h121
    · exact h2 x hx hd h8 hP h5 h11
  · exact h1 x hx hd h8 hP h5

end OMA.R_oeis_a014197_R1_H1_R1_H2_R1
