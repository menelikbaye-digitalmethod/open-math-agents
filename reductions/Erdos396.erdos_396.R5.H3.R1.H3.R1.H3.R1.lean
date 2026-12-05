import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1_H3_R1
import Mathlib

/-!
# Uniform Exponential Contraction & Mid-Band `r = 0` Digit Elimination (`R5.H3.R1.H3.R1.H3.R1`)

Reduces `OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R1.H3` by eliminating the variable exponent function
`R : ℕ → ℕ`, the auxiliary prime-power cap `Z`, and the medium-large prime band
`p ^ 2 < 2 * (n - i) < 2 * p ^ 2`:

1. **Automatic `r = 0` upper-half digit on the mid-band (`auto_upper_digit_mid_band`)**:
   for every prime `p ∣ m` with `p ^ 2 < 2 * m` and `m < p ^ 2`, the cofactor `q = m / p` already
   satisfies `p / 2 < q < p`, so its zeroth base-`p` digit `(q / p ^ 0) % p = q` automatically
   exceeds `p / 2`.
2. **Exactness of the sharpened exclusion threshold (`no_upper_digit_of_two_mul_le_sq`)**:
   conversely, whenever an odd prime `p ∣ m` satisfies `2 * m ≤ p ^ 2`, the cofactor `m / p` is
   strictly below `p / 2` and admits no upper-half base-`p` digit at any position `r`. Thus
   sharpening `2 * n < p ^ 2 → ¬ p ∣ n - i` to `2 * (n - i) ≤ p ^ 2 → ¬ p ∣ n - i` loses no
   generality while isolating the exact regime `p ^ 2 ≤ n - i` where higher base-`p` digits are
   genuinely needed.
3. **Uniform constant-exponent contraction (`H1`)**: choosing a single `T`-independent exponent
   `R₀` with `∑_{p ∈ (B, Y]} (2 ^ R₀ * (T / p)) / 3 ^ R₀ ≤ T / B` and setting `Z = Y ^ (R₀ + 1)`
   absorbs the entire medium-prime `(2 / 3) ^ R` sum into `4 * (k + 1) * (T / B)` and removes
   `R` and `Z` from the asymptotic core `H2`.
-/

namespace OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R1_H3_R1

open Finset
open scoped BigOperators

/-- Uniform constant-exponent `(2 / 3) ^ R₀` contraction of the medium-prime digit-sieve sum:
for every `2 ≤ B ≤ Y`, there exists a `T`-independent exponent `R₀` making the entire sum over
primes `p ∈ (B, Y]` at most `T / B`. -/
def H1 : Prop :=
  ∀ B Y : ℕ, 2 ≤ B → B ≤ Y →
    ∃ R₀ : ℕ, ∀ T : ℕ,
      ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
        (2 ^ R₀ * (T / p)) / 3 ^ R₀ ≤ T / B

/-- Parameter-free (`R`-free, `Z`-free) asymptotic large-prime core with density threshold
`4 * (k + 1) * (T / B) < G.card` and the automatic mid-band `(√(n - i), √(2(n - i)))` removed. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∃ Y : ℕ, B ≤ Y ∧
    ∀ T₀ : ℕ, ∃ T : ℕ, T₀ ≤ T ∧ ∃ G : Finset ℕ, G ⊆ range T ∧
      4 * (k + 1) * (T / B) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → Y < p →
        let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
        ∀ i ≤ k,
          (2 * (n - i) ≤ p ^ 2 → ¬ p ∣ n - i) ∧
          (p ^ 2 ≤ n - i → p ∣ n - i →
            ∃ r : ℕ, p < 2 * ((((n - i) / p) / p ^ r) % p))

/-- Mid-band automatic carry: whenever `p ∣ m` with `p ^ 2 < 2 * m` and `m < p ^ 2`, the `r = 0`
base-`p` digit of the cofactor `m / p` already exceeds `p / 2`. -/
lemma auto_upper_digit_mid_band {p m : ℕ} (hp : 0 < p) (hdvd : p ∣ m)
    (hlo : p ^ 2 < 2 * m) (hhi : m < p ^ 2) :
    ∃ r : ℕ, p < 2 * (((m / p) / p ^ r) % p) := by
  obtain ⟨q, rfl⟩ := hdvd
  have hdiv : p * q / p = q := Nat.mul_div_right q hp
  have hq_lt : q < p := by nlinarith
  have h2q : p < 2 * q := by nlinarith
  refine ⟨0, ?_⟩
  rw [hdiv, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hq_lt]
  exact h2q

/-- Exactness converse: for any odd prime `p` dividing `m` with `2 * m ≤ p ^ 2`, the cofactor
`m / p` satisfies `2 * (m / p) < p` and therefore has no upper-half base-`p` digit at any `r`. -/
lemma no_upper_digit_of_two_mul_le_sq {p m : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hdvd : p ∣ m) (hle : 2 * m ≤ p ^ 2) (r : ℕ) :
    2 * (((m / p) / p ^ r) % p) < p := by
  obtain ⟨q, rfl⟩ := hdvd
  have hdiv : p * q / p = q := Nat.mul_div_right q hp.pos
  have h2q_le : 2 * q ≤ p := by nlinarith
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hp_odd
  have h2q_lt : 2 * q < p := by omega
  have hq_lt : q < p := by omega
  rw [hdiv]
  rcases r with _ | r
  · rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt hq_lt]
    exact h2q_lt
  · have hpr : p ≤ p ^ (r + 1) := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (r + 1) := Nat.pow_le_pow_right hp.pos (Nat.succ_le_succ (Nat.zero_le r))
    have hzero : q / p ^ (r + 1) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hq_lt hpr)
    rw [hzero, Nat.zero_mod, mul_zero]
    exact hp.pos

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R1.H3 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, Y, hBY, hT⟩ := h2 k
  obtain ⟨R₀, hR₀⟩ := h1 B Y hB2 hBY
  let Z : ℕ := Y ^ (R₀ + 1)
  let T₀ : ℕ := max (9 * B ^ 2 * B.factorial ^ ((k + 1) ^ 2)) (B * Y * Z)
  obtain ⟨T, hTge, G, hGT, hGcard, hG⟩ := hT T₀
  refine ⟨B, hB2, hkB, T, Y, Z, fun _ => R₀, G, hGT, hBY,
    (le_max_left _ _).trans hTge, (le_max_right _ _).trans hTge, ?_, ?_, ?_⟩
  · intro p hp
    exact Nat.pow_le_pow_left (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2 (R₀ + 1)
  · have hsum := hR₀ T
    have hmul := Nat.mul_le_mul_left (k + 1) hsum
    linarith
  · intro t ht p hp hYp
    dsimp only
    set n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
    intro i hik
    obtain ⟨hlow, hhigh⟩ := hG t ht p hp hYp i hik
    constructor
    · intro h2n
      exact hlow (by omega)
    · intro _h2n hdvd
      by_cases h1case : 2 * (n - i) ≤ p ^ 2
      · exact absurd hdvd (hlow h1case)
      · by_cases h2case : p ^ 2 ≤ n - i
        · exact hhigh h2case hdvd
        · exact auto_upper_digit_mid_band hp.pos hdvd (by omega) (by omega)

end OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R1_H3_R1
