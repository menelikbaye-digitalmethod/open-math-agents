import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R4
import Mathlib

/-!
# Medium/Large Prime Splitting, Shift-Digit Invariance, and Square-Sieve Loss Absorption (`R2.H2.R2.H2.R4.H2.R1`)

Reduces `OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4.H2` by proving unconditionally four arithmetic
components:

1. **Shift extraction (`prime_dvd_descFactorial_exists_shift`)**: every prime `p ∣ n.descFactorial (k + 1)`
   divides `n - i` for some `i ≤ k`.
2. **Higher base-`p` digit shift invariance (`shift_higher_digit_eq`)**: whenever `p.Prime`, `i < p`,
   `i ≤ n`, and `p ∣ n - i`, every shifted quotient digit agrees with the `(r + 1)`-th base-`p`
   digit of `n`: `((n - i) / p) / p ^ r = n / p ^ (r + 1)`.
3. **Automatic mid-band upper-half digit (`auto_mid_band_digit`)**: whenever `p ∣ n - i` lies in
   the mid-band `p ^ 2 < 2 * (n - i) < 2 * p ^ 2`, the `r = 1` digit `(n / p) % p` automatically
   exceeds `p / 2`.
4. **Square-sieve loss absorption (`sqrt_loss_absorb`)**: once `9 * B ^ 2 * M ≤ T` (`2 ≤ B`, `1 ≤ M`),
   `T / B + Nat.sqrt (M * T) + 1 ≤ 2 * (T / B)`.

Splitting bad indices `E = E_med ∪ E_large` at a prime cutoff `Y ≥ B` decouples the problem into:
- `H1`: modular medium-prime digit-sieve bound `|E_med| ≤ (k + 1) * (T / B)` for `p ∈ (B, Y]`
  and all sufficiently large `T ≥ T₀`;
- `H2`: large-prime quotient-digit exceptional-set bound `|E_large| + 3 * (k + 1) * (T / B) < T`
  for primes `p > Y`, with the mid-band `(√(n - i), √(2(n - i)))` removed and `Nat.sqrt (M * T)`
  absorbed.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R1

open Finset

/-- Medium-prime modular digit-sieve bound: for any `2 ≤ B ≤ Y`, `k < B`, and `B`-smooth `M > k + 1`,
for all sufficiently large `T ≥ T₀`, at most `(k + 1) * (T / B)` indices `t < T` fail to have an
upper-half base-`p` digit for some prime `p ∈ (B, Y]` dividing `(M * (t + 1) - 1) - i` (`i ≤ k`). -/
def H1 : Prop :=
  ∀ k B M Y : ℕ, 2 ≤ B → k < B → B ≤ Y → k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∃ E_med : Finset ℕ, E_med ⊆ range T ∧
        E_med.card ≤ (k + 1) * (T / B) ∧
        ∀ t < T, t ∉ E_med → ∀ p : ℕ, p.Prime → B < p → p ≤ Y →
          ∀ i ≤ k, p ∣ (M * (t + 1) - 1) - i →
            ∃ r : ℕ, p < 2 * (((M * (t + 1) - 1) / p ^ r) % p)

/-- Asymptotic large-prime quotient-digit exceptional-set core for primes `p > Y`, with the
mid-band `(√(n - i), √(2(n - i)))` eliminated and square-sieve loss absorbed. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∃ Y : ℕ, B ≤ Y ∧
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∀ T₀ : ℕ, ∃ T : ℕ, T₀ ≤ T ∧ ∃ E_large : Finset ℕ, E_large ⊆ range T ∧
        E_large.card + 3 * (k + 1) * (T / B) < T ∧
        ∀ t < T, t ∉ E_large → ∀ p : ℕ, p.Prime → Y < p →
          let n := M * (t + 1) - 1
          ∀ i ≤ k,
            (2 * (n - i) ≤ p ^ 2 → ¬ p ∣ n - i) ∧
            (p ^ 2 ≤ n - i → p ∣ n - i →
              ∃ r : ℕ, p < 2 * ((((n - i) / p) / p ^ r) % p))

lemma prime_dvd_descFactorial_exists_shift {n k p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ n.descFactorial (k + 1)) :
    ∃ i ≤ k, p ∣ n - i := by
  rw [Nat.descFactorial_eq_prod_range] at hdvd
  obtain ⟨i, hi_mem, hi_dvd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
  exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem), hi_dvd⟩

lemma shift_higher_digit_eq {n i p : ℕ} (hp : p.Prime) (hi_lt : i < p) (hi_le : i ≤ n)
    (hdvd : p ∣ n - i) (r : ℕ) :
    ((n - i) / p) / p ^ r = n / p ^ (r + 1) := by
  obtain ⟨q, hq⟩ := hdvd
  have hn_eq : n = i + q * p := by rw [mul_comm]; omega
  have hdiv1 : n / p = (n - i) / p := by
    rw [hq, Nat.mul_div_right q hp.pos, hn_eq, Nat.add_mul_div_right i q hp.pos,
      Nat.div_eq_zero_iff.mpr (Or.inr hi_lt), zero_add]
  rw [← hdiv1, Nat.div_div_eq_div_mul, mul_comm, ← Nat.pow_succ]

lemma auto_mid_band_digit {n i p : ℕ} (hp : p.Prime) (hi_lt : i < p) (hi_le : i ≤ n)
    (hdvd : p ∣ n - i) (hlo : p ^ 2 < 2 * (n - i)) (hhi : n - i < p ^ 2) :
    ∃ r : ℕ, p < 2 * ((n / p ^ r) % p) := by
  obtain ⟨q, hq⟩ := hdvd
  have hdiv : (n - i) / p = q := by rw [hq, Nat.mul_div_right q hp.pos]
  have hq_lt : q < p := by nlinarith [hq]
  have h2q : p < 2 * q := by nlinarith [hq]
  refine ⟨1, ?_⟩
  rw [← shift_higher_digit_eq hp hi_lt hi_le ⟨q, hq⟩ 0, hdiv, pow_zero, Nat.div_one,
    Nat.mod_eq_of_lt hq_lt]
  exact h2q

lemma sqrt_loss_absorb {B M T : ℕ} (hB : 2 ≤ B) (hM : 1 ≤ M) (hT : 9 * B ^ 2 * M ≤ T) :
    T / B + Nat.sqrt (M * T) + 1 ≤ 2 * (T / B) := by
  set u := T / B
  have hBpos : 0 < B := by omega
  have hmod : T % B < B := Nat.mod_lt T hBpos
  have hdm : B * u + T % B = T := Nat.div_add_mod T B
  have hu_ge : 9 * B * M ≤ u := by
    have : 9 * B * M * B ≤ T := by nlinarith
    exact (Nat.le_div_iff_mul_le hBpos).mpr this
  have hT_lt : T < 2 * B * u := by nlinarith
  have hMT_lt : M * T < u * u := by nlinarith
  have hsqrt_lt : Nat.sqrt (M * T) < u := Nat.sqrt_lt.mpr hMT_lt
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4.H2 := by
  classical
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, Y, hBY, hBM⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hkM hsmooth => ?_⟩
  obtain ⟨T₁, hmed⟩ := h1 k B M Y hB2 hkB hBY hkM hsmooth
  let T₀ : ℕ := max T₁ (9 * B ^ 2 * M)
  obtain ⟨T, hTge, E_large, hEl_sub, hEl_card, hEl_good⟩ := hBM M hkM hsmooth T₀
  obtain ⟨E_med, hEm_sub, hEm_card, hEm_good⟩ := hmed T ((le_max_left _ _).trans hTge)
  refine ⟨T, E_med ∪ E_large, Finset.union_subset hEm_sub hEl_sub, ?_, ?_⟩
  · have hcard_union : (E_med ∪ E_large).card ≤ E_med.card + E_large.card :=
      Finset.card_union_le E_med E_large
    have hsqrt := sqrt_loss_absorb hB2 (by omega) ((le_max_right _ _).trans hTge)
    have hmul_sqrt := Nat.mul_le_mul_left (k + 1) hsqrt
    linarith
  · intro t ht hnotE p hp hBp hdvd
    have hnotEm : t ∉ E_med := fun h => hnotE (Finset.mem_union_left _ h)
    have hnotEl : t ∉ E_large := fun h => hnotE (Finset.mem_union_right _ h)
    obtain ⟨i, hik, hdvd_i⟩ := prime_dvd_descFactorial_exists_shift hp hdvd
    by_cases hpY : p ≤ Y
    · exact hEm_good t ht hnotEm p hp hBp hpY i hik hdvd_i
    · have hYp : Y < p := by omega
      set n := M * (t + 1) - 1
      have hi_lt : i < p := by omega
      have hi_le : i ≤ n := by
        have hMge : k + 2 ≤ M := by omega
        have h1le : 1 ≤ t + 1 := Nat.succ_pos t
        have hmul : k + 2 ≤ M * (t + 1) := le_trans hMge (Nat.le_mul_of_pos_right M h1le)
        omega
      obtain ⟨hlow, hhigh⟩ := hEl_good t ht hnotEl p hp hYp i hik
      by_cases h1case : 2 * (n - i) ≤ p ^ 2
      · exact absurd hdvd_i (hlow h1case)
      · by_cases h2case : p ^ 2 ≤ n - i
        · obtain ⟨r, hr⟩ := hhigh h2case hdvd_i
          refine ⟨r + 1, ?_⟩
          rwa [← shift_higher_digit_eq hp hi_lt hi_le hdvd_i r]
        · exact auto_mid_band_digit hp hi_lt hi_le hdvd_i (by omega) (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R1
