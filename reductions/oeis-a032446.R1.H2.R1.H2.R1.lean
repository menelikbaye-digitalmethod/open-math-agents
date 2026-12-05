import OMAReductions.R_oeis_a032446_R1_H2_R1

/-!
# Splitting `oeis-a032446.R1.H2.R1.H2` by the 2-adic valuation of `x`

The residual step `R1.H2.R1.H2` asks for a totient partner of a multiple `x` of
`1764 = 4·9·49` whose listed primes occur only to square-or-higher powers.
This reduction splits that step along the 2-adic valuation of `x`, and the case `8 ∣ x`
further along divisibility by `5` and `11`:

* `H1`: `8 ∣ x` and `5 ∤ x`. Then `y = 5·(x/4)` has `φ y = φ x`; proved below (`H1_proof`).
* `H2`: `8 ∣ x`, `5 ∣ x`, `11 ∤ x`. Then `y = 11·(x/10)` has `φ y = φ x`; proved below
  (`H2_proof`). Note `25 ∣ x` follows from the square hypothesis, which is what makes
  `φ (10 w) = 10 φ w` hold.
* `H3`: `8 ∣ x`, `5 ∣ x`, `11 ∣ x`; then `8 · 25 · 121 ∣ x`.
* `H4`: `8 ∤ x`, so `4 ‖ x` because `1764 ∣ x`. By Klee's results this is the hard case
  (a smallest counterexample is not divisible by `8`).
-/

namespace OMA.R_oeis_a032446_R1_H2_R1_H2_R1

/-- `8 ∣ x` and `5 ∤ x`: the Fermat-prime-`5` partner `5·(x/4)`. -/
def H1 : Prop := ∀ m x : ℕ, 0 < x → Nat.totient x = 2 * m → 1764 ∣ x →
    (∀ p ∈ ([5, 13, 17, 19, 29, 37, 43, 73, 97, 109, 113, 127, 163, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x) →
    8 ∣ x → ¬ 5 ∣ x → ∃ y : ℕ, 0 < y ∧ Nat.totient y = 2 * m ∧ y ≠ x

/-- `8 ∣ x`, `5 ∣ x`, `11 ∤ x`: the partner `11·(x/10)`. -/
def H2 : Prop := ∀ m x : ℕ, 0 < x → Nat.totient x = 2 * m → 1764 ∣ x →
    (∀ p ∈ ([5, 13, 17, 19, 29, 37, 43, 73, 97, 109, 113, 127, 163, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x) →
    8 ∣ x → 5 ∣ x → ¬ 11 ∣ x → ∃ y : ℕ, 0 < y ∧ Nat.totient y = 2 * m ∧ y ≠ x

/-- `8 ∣ x`, `5 ∣ x`, `11 ∣ x`: then `8 · 25 · 121 ∣ x`. -/
def H3 : Prop := ∀ m x : ℕ, 0 < x → Nat.totient x = 2 * m → 1764 ∣ x →
    (∀ p ∈ ([5, 13, 17, 19, 29, 37, 43, 73, 97, 109, 113, 127, 163, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x) →
    8 ∣ x → 5 ∣ x → 11 ∣ x → ∃ y : ℕ, 0 < y ∧ Nat.totient y = 2 * m ∧ y ≠ x

/-- `4 ‖ x` (so `x ≡ 4 (mod 8)`): the hard case. -/
def H4 : Prop := ∀ m x : ℕ, 0 < x → Nat.totient x = 2 * m → 1764 ∣ x →
    (∀ p ∈ ([5, 13, 17, 19, 29, 37, 43, 73, 97, 109, 113, 127, 163, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x) →
    ¬ 8 ∣ x → ∃ y : ℕ, 0 < y ∧ Nat.totient y = 2 * m ∧ y ≠ x

/-- `φ (10 w) = φ (8 w)` when `5 ∤ w`: both equal `4 * φ (2 w)`. -/
lemma tot_ten_eq_tot_eight (w : ℕ) (h5 : ¬ 5 ∣ w) :
    Nat.totient (10 * w) = Nat.totient (8 * w) := by
  have h8 : Nat.totient (8 * w) = 4 * Nat.totient (2 * w) := by
    rw [show 8 * w = 2 * (4 * w) by ring,
      Nat.totient_two_mul_of_even (show Even (4 * w) from ⟨2 * w, by ring⟩)]
    rw [show 4 * w = 2 * (2 * w) by ring,
      Nat.totient_two_mul_of_even (show Even (2 * w) from ⟨w, by ring⟩)]
    ring
  have h10 : Nat.totient (10 * w) = 4 * Nat.totient (2 * w) := by
    rw [show 10 * w = 2 * (5 * w) by ring]
    rcases Nat.even_or_odd w with hw | hw
    · rw [Nat.totient_two_mul_of_even (hw.mul_left 5),
        Nat.totient_mul_of_prime_of_not_dvd Nat.prime_five h5,
        Nat.totient_two_mul_of_even hw]
      ring
    · rw [Nat.totient_two_mul_of_odd (Odd.mul (by norm_num) hw),
        Nat.totient_mul_of_prime_of_not_dvd Nat.prime_five h5,
        Nat.totient_two_mul_of_odd hw]
  rw [h10, h8]

/-- `φ (11 w) = φ (10 w)` when `4 ∣ w`, `5 ∣ w` and `11 ∤ w`: both equal `10 * φ w`. -/
lemma tot_eleven_eq_ten (w : ℕ) (h4 : 4 ∣ w) (h5 : 5 ∣ w) (h11 : ¬ 11 ∣ w) :
    Nat.totient (11 * w) = Nat.totient (10 * w) := by
  have he : Even w := (show Even 4 by norm_num).trans_dvd h4
  have h10 : Nat.totient (10 * w) = 10 * Nat.totient w := by
    rw [show 10 * w = 2 * (5 * w) by ring,
      Nat.totient_two_mul_of_even (he.mul_left 5),
      Nat.totient_mul_of_prime_of_dvd Nat.prime_five h5]
    ring
  have h11' : Nat.totient (11 * w) = 10 * Nat.totient w := by
    rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_eleven h11]
  rw [h10, h11']

/-- `H1` holds: `y = 5 · (x / 4)` is a partner when `8 ∣ x` and `5 ∤ x`. -/
lemma H1_proof : H1 := by
  intro m x hx hφ hd hsq h8 h5
  obtain ⟨w, rfl⟩ := h8
  have hw5 : ¬ 5 ∣ w := fun h => h5 (dvd_mul_of_dvd_right h 8)
  have hw : 0 < w := by omega
  refine ⟨10 * w, by omega, ?_, by omega⟩
  rw [tot_ten_eq_tot_eight w hw5, hφ]

/-- `H2` holds: `y = 11 · (x / 10)` is a partner when `8 ∣ x`, `5 ∣ x` and `11 ∤ x`. -/
lemma H2_proof : H2 := by
  intro m x hx hφ hd hsq h8 h5 h11
  have h25 : 25 ∣ x := hsq 5 (by simp) h5
  have h2 : 2 ∣ x := dvd_trans (by norm_num : 2 ∣ 1764) hd
  have h10 : 10 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 5) h2 h5
  obtain ⟨w, rfl⟩ := h10
  have h11w : ¬ 11 ∣ w := fun h => h11 (dvd_mul_of_dvd_right h 10)
  have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
  obtain ⟨v, hv⟩ := h8
  obtain ⟨t, ht⟩ := h25
  clear h5 h2 h11 hsq hd
  have h4w : 4 ∣ w := (Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 4 5)).1 ⟨v, by omega⟩
  have h5w : 5 ∣ w := (Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 5 2)).1 ⟨t, by omega⟩
  refine ⟨11 * w, Nat.mul_pos (by norm_num) hw, ?_, by omega⟩
  rw [tot_eleven_eq_ten w h4w h5w h11w, hφ]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a032446_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 m x hx hφ hd hsq
  by_cases h8 : 8 ∣ x
  · by_cases h5 : 5 ∣ x
    · by_cases h11 : 11 ∣ x
      · exact h3 m x hx hφ hd hsq h8 h5 h11
      · exact h2 m x hx hφ hd hsq h8 h5 h11
    · exact h1 m x hx hφ hd hsq h8 h5
  · exact h4 m x hx hφ hd hsq h8

end OMA.R_oeis_a032446_R1_H2_R1_H2_R1
