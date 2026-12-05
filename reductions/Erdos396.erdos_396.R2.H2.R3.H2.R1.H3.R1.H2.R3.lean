import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1

/-!
# Square-Root Smooth Decomposition and Interior Cofactor-Digit Reduction

We reduce `Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H2` by eliminating all primes above
`√n` (`M * (t + 1) - 1 < p ^ 2`) and reducing arbitrary-length shifted cofactor carries
to single base-`p` digit bounds on `(n - i) / p` for primes `p ^ 2 ≤ n`:

1. `smooth_large_prime_carry`: whenever `n = M * (t + 1) - 1` satisfies the square-root
   smoothness bound `p ^ 2 ≤ 2 * n` at a prime `p > B ≥ 2 * k + 2` dividing `n - i` (`i ≤ k`)
   with `n < p ^ 2`, the cofactor `q = (n - i) / p` satisfies `q < p`, so `q % p ^ 1 = q` and
   `2 * (p * (q % p ^ 1) + i) = 2 * n ≥ p ^ 2` holds automatically at `j = 1`.
2. `cofactor_digit_to_shifted_carry`: whenever `p ≤ 2 * ((q / p ^ r) % p)` holds at some digit
   index `r`, setting `j = r + 1 ≥ 1` yields `p ^ (j + 1) ≤ 2 * (p * (q % p ^ j) + i)`.
3. Combining multiplicative smooth-window density (`H1`) with positive-proportion survival of
   the `p ^ 2 ≤ n` cofactor-digit test on smooth windows (`H2`) yields the exceptional set
   `E = range T \ G` with `E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T`.
-/

-- Credit: @AllInStride

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3

open Finset
open scoped Classical

/-- Square-root smooth progressions `n = M * (t + 1) - 1` exceed any fixed multiple `c` of the
sieve loss `(k + 1) * (T / B + Nat.sqrt (M * T) + 1)` once `B` and `T` are sufficiently large. -/
def H1 : Prop :=
  ∀ k c : ℕ, 1 ≤ c → ∃ B₁ : ℕ, 2 * k + 2 ≤ B₁ ∧
    ∀ B : ℕ, B₁ ≤ B → ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T →
        c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) <
          ((range T).filter fun t => ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card

/-- A positive fraction `1 / d` of square-root smooth parameters `t < T` satisfy an upper-half
base-`p` digit condition on `(n - i) / p` for every prime `B < p` with `p ^ 2 ≤ n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ d B₂ : ℕ, 1 ≤ d ∧ 2 * k + 2 ≤ B₂ ∧
    ∀ B : ℕ, B₂ ≤ B → ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T₂ : ℕ, ∀ T : ℕ, T₂ ≤ T →
        ((range T).filter fun t => ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card ≤
        d * ((range T).filter fun t =>
          (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
          (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i →
            ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1 - i) / p / p ^ r) % p))).card

lemma smooth_large_prime_carry {n p i : ℕ} (hi_le : i ≤ n) (hip : i < p)
    (hdvd : p ∣ n - i) (hlt : n < p ^ 2) (hsm : p ^ 2 ≤ 2 * n) :
    p ^ 2 ≤ 2 * (p * ((n - i) / p % p) + i) := by
  have hmul : p * ((n - i) / p) = n - i := Nat.mul_div_cancel' hdvd
  have hn_eq : p * ((n - i) / p) + i = n := by omega
  have hq_lt : (n - i) / p < p := by
    nlinarith [sq p]
  rw [Nat.mod_eq_of_lt hq_lt, hn_eq]
  exact hsm

lemma cofactor_digit_to_shifted_carry {q p i r : ℕ}
    (hdig : p ≤ 2 * ((q / p ^ r) % p)) :
    p ^ (r + 2) ≤ 2 * (p * (q % p ^ (r + 1)) + i) := by
  have hlb := Nat.div_mul_le_self (q % (p ^ r * p)) (p ^ r)
  rw [Nat.mod_mul_right_div_self] at hlb
  have hmul := Nat.mul_le_mul_right (p ^ r) hdig
  have hstep : p ^ (r + 1) ≤ 2 * (q % p ^ (r + 1)) := by
    rw [pow_succ]
    nlinarith only [hlb, hmul]
  have hp_mul := Nat.mul_le_mul_left p hstep
  have hexp : p * p ^ (r + 1) = p ^ (r + 2) := (pow_succ' p (r + 1)).symm
  nlinarith only [hp_mul, hexp]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1.H2 := by
  intro h1 h2 k
  obtain ⟨d, B₂, hd1, hB₂k, hH2⟩ := h2 k
  obtain ⟨B₁, hB₁k, hH1⟩ := h1 k d hd1
  let B := max B₁ B₂
  refine ⟨B, le_trans hB₁k (le_max_left _ _), fun M hMk hMsmooth => ?_⟩
  obtain ⟨T₁, hT₁⟩ := hH1 B (le_max_left _ _) M hMk hMsmooth
  obtain ⟨T₂, hT₂⟩ := hH2 B (le_max_right _ _) M hMk hMsmooth
  let T := max T₁ T₂
  have hcard1 := hT₁ T (le_max_left _ _)
  have hcard2 := hT₂ T (le_max_right _ _)
  let G := (range T).filter fun t =>
    (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
      p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
    (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
      p ∣ M * (t + 1) - 1 - i →
      ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1 - i) / p / p ^ r) % p))
  have hG_gt : (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card := by
    have hlt : d * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < d * G.card :=
      lt_of_lt_of_le hcard1 hcard2
    exact Nat.lt_of_mul_lt_mul_left hlt
  let E := range T \ G
  have hGsub : G ⊆ range T := filter_subset _ _
  have hEG : E.card + G.card = T := by
    dsimp only [E]
    rw [card_sdiff_of_subset hGsub, card_range]
    have hle : G.card ≤ T := by simpa [card_range] using card_le_card hGsub
    omega
  refine ⟨T, E, sdiff_subset, by omega, ?_⟩
  intro t htT htE p hp hBp i hik hdvd
  have htG : t ∈ G := by
    by_contra hnotG
    exact htE (mem_sdiff.mpr ⟨mem_range.mpr htT, hnotG⟩)
  obtain ⟨hsm_all, hdig_all⟩ := (mem_filter.mp htG).2
  by_cases hp2 : p ^ 2 ≤ M * (t + 1) - 1
  · obtain ⟨r, hr⟩ := hdig_all p hp hBp hp2 i hik hdvd
    exact ⟨r + 1, by omega, cofactor_digit_to_shifted_carry hr⟩
  · replace hp2 : M * (t + 1) - 1 < p ^ 2 := Nat.lt_of_not_ge hp2
    have hsm := hsm_all p hp hBp i hik hdvd
    have hn_ge : k + 1 ≤ M * (t + 1) - 1 := by
      have := Nat.mul_le_mul_left M (by omega : 1 ≤ t + 1)
      omega
    have hB_ge : 2 * k + 2 ≤ B := le_trans hB₁k (le_max_left _ _)
    refine ⟨1, le_refl 1, ?_⟩
    simpa [pow_one] using smooth_large_prime_carry (by omega) (by omega) hdvd hp2 hsm

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3
