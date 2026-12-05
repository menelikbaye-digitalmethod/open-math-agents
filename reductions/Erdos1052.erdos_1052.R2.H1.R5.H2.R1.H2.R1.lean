import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1
import Mathlib

/-!
# Ternary Exponent Split (`v₃(n) = 2` vs `3 ≤ v₃(n)`), `5`-Cascade, and Sharp `32 / 27` Core Upgrade (`R2.H1.R5.H2.R1.H2.R1`)

Reduces `OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1.H2` (the `3 ∈ R₃`, `2 ≤ n.factorization 3`
repeated-core regime) by peeling `3 ^ v₃(n)` from `c₃` and splitting along `v₃(n) = 2` vs `3 ≤ v₃(n)`:

1. **Exact `3`-peeling restoring the `8 / 7` ceiling on `R₃ \ {3}` (`peel_three_abundance`)**:
   every `p ∈ R₃.erase 3` satisfies `p ≥ 5` and `2 ≤ v_p(n)`, so
   `7 * (∏ p ∈ R₃.erase 3, (1 + p ^ v_p(n))) ≤ 8 * (∏ p ∈ R₃.erase 3, p ^ v_p(n))`.
2. **Case `n.factorization 3 = 2` (`H1`)**:
   - `1 + 3 ^ 2 = 10 ∣ 2 * n` forces `5 ∈ n.primeFactors` (`5 ∣ n`).
   - `c₃ = 9 * c₃'` with `7 * σ*(c₃') ≤ 8 * c₃'`, and `3 ∉ R₃_odd`.
3. **Case `3 ≤ n.factorization 3` (`H2`)**:
   - Since `27 ≤ 3 ^ v₃(n)`, `27 * (1 + 3 ^ v₃(n)) ≤ 28 * 3 ^ v₃(n)`.
   - Combining with `7 * σ*(c₃') ≤ 8 * c₃'` cancels the common factor of `7` and sharpens the
     `c₃`-abundance ceiling strictly from `80 / 63 ≈ 1.270` down to **`32 / 27 ≈ 1.185`**:
     `27 * (∏ p ∈ R₃, (1 + p ^ v_p(n))) ≤ 32 * c₃`, and jointly
     `189 * σ*(c₁) * σ*(c₃) ≤ 256 * c₁ * c₃`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H1_R5 (balance_eq)
open OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1
  (core_abundance_no_three two_le_val_of_mem_primeFactors_ne_one)

/-- Regime `n.factorization 3 = 2`: forces `5 ∈ n.primeFactors`, `3 ∉ R₃_odd`, exact peeling
`c₃ = 9 * c₃'`, and the sharp `8 / 7` ceiling on both `c₁` and `c₃'`. -/
def H1 : Prop :=
  ∃ B₁ B₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
    let R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
    let R₃_odd := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p))
    let c₁ := ∏ p ∈ R₁, p ^ n.factorization p
    let c₃' := ∏ p ∈ R₃.erase 3, p ^ n.factorization p
    4 ≤ S₁.card → 3 ∈ R₃ → n.factorization 3 = 2 → 3 ∉ R₃_odd →
    5 ∈ n.primeFactors → 3 ≤ n.factorization 2 →
    S₁.card + R₁.card + R₃.card + R₃_odd.card ≤ n.factorization 2 + 1 →
    7 * (∏ p ∈ R₁, (1 + p ^ n.factorization p)) ≤ 8 * c₁ →
    7 * (∏ p ∈ R₃.erase 3, (1 + p ^ n.factorization p)) ≤ 8 * c₃' →
    c₁ ≤ B₁ ∧ c₃' ≤ B₃

/-- Regime `3 ≤ n.factorization 3`: upgrades the `c₃`-abundance ceiling from `80 / 63` to the
sharper `32 / 27` (`27 * σ*(c₃) ≤ 32 * c₃`) and joint core ceiling `189 * σ*(c₁) * σ*(c₃) ≤ 256 * c₁ * c₃`. -/
def H2 : Prop :=
  ∃ B₁ B₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
    let R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
    let R₃_odd := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p))
    let c₁ := ∏ p ∈ R₁, p ^ n.factorization p
    let c₃ := ∏ p ∈ R₃, p ^ n.factorization p
    4 ≤ S₁.card → 3 ∈ R₃ → 3 ≤ n.factorization 3 → 3 ≤ n.factorization 2 →
    S₁.card + R₁.card + R₃.card + R₃_odd.card ≤ n.factorization 2 + 1 →
    7 * (∏ p ∈ R₁, (1 + p ^ n.factorization p)) ≤ 8 * c₁ →
    27 * (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤ 32 * c₃ →
    189 * (∏ p ∈ R₁, (1 + p ^ n.factorization p)) * (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤
      256 * (c₁ * c₃) →
    c₁ ≤ B₁ ∧ c₃ ≤ B₃

lemma peel_three_abundance {n : ℕ} :
    let R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
    7 * (∏ p ∈ R₃.erase 3, (1 + p ^ n.factorization p)) ≤
      8 * (∏ p ∈ R₃.erase 3, p ^ n.factorization p) := by
  dsimp only
  refine core_abundance_no_three _ n.factorization fun p hp => ?_
  obtain ⟨hpne3, hpR⟩ := Finset.mem_erase.mp hp
  obtain ⟨hpmem, hp2, hpfac, _⟩ := Finset.mem_filter.mp hpR
  exact ⟨Nat.prime_of_mem_primeFactors hpmem, hp2, hpne3,
    two_le_val_of_mem_primeFactors_ne_one hpmem hpfac⟩

lemma five_mem_of_v3_eq_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3mem : 3 ∈ n.primeFactors) (hv3 : n.factorization 3 = 2) :
    5 ∈ n.primeFactors := by
  have hprod := balance_eq hn
  have h10_dvd : 1 + 3 ^ 2 ∣ 2 * n := by
    rw [← hprod, ← hv3]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h3mem
  have h5_dvd_2n : 5 ∣ 2 * n := (by decide : 5 ∣ 1 + 3 ^ 2).trans h10_dvd
  have h5_dvd_n : 5 ∣ n := (by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left h5_dvd_2n
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5_dvd_n, hn.2.ne'⟩

lemma sharp_32_27_bound {n : ℕ}
    (h3R3 : 3 ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3))
    (hv3 : 3 ≤ n.factorization 3) :
    let R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
    27 * (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤ 32 * (∏ p ∈ R₃, p ^ n.factorization p) := by
  set R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
  have hpeel_sig : ∏ p ∈ R₃, (1 + p ^ n.factorization p) =
      (1 + 3 ^ n.factorization 3) * ∏ p ∈ R₃.erase 3, (1 + p ^ n.factorization p) :=
    (Finset.mul_prod_erase R₃ (fun p => 1 + p ^ n.factorization p) h3R3).symm
  have hpeel_c : ∏ p ∈ R₃, p ^ n.factorization p =
      3 ^ n.factorization 3 * ∏ p ∈ R₃.erase 3, p ^ n.factorization p :=
    (Finset.mul_prod_erase R₃ (fun p => p ^ n.factorization p) h3R3).symm
  have hpow27 : 27 ≤ 3 ^ n.factorization 3 := by
    calc 27 = 3 ^ 3 := by decide
      _ ≤ 3 ^ n.factorization 3 := Nat.pow_le_pow_right (by decide) hv3
  have h3_bound : 27 * (1 + 3 ^ n.factorization 3) ≤ 28 * 3 ^ n.factorization 3 := by omega
  have hrest : 7 * (∏ p ∈ R₃.erase 3, (1 + p ^ n.factorization p)) ≤
      8 * (∏ p ∈ R₃.erase 3, p ^ n.factorization p) := peel_three_abundance
  have hmul := Nat.mul_le_mul h3_bound hrest
  dsimp only
  rw [hpeel_sig, hpeel_c]
  linarith

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1.H2 := by
  rintro ⟨B₁a, B₃a, h1⟩ ⟨B₁b, B₃b, h2⟩
  refine ⟨max B₁a B₁b, max (9 * B₃a) B₃b, fun n hn hS4 h3R3 hv3 ha3 h2ad _hv2R1 _hhalf hab1 _hab3 => ?_⟩
  set R₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
  set R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
  by_cases hv3_eq2 : n.factorization 3 = 2
  · have h3mem : 3 ∈ n.primeFactors := (Finset.mem_filter.mp h3R3).1
    have h5mem : 5 ∈ n.primeFactors := five_mem_of_v3_eq_two hn h3mem hv3_eq2
    have h3_not_odd : 3 ∉ n.primeFactors.filter
        (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p)) := by
      intro h
      have hodd := (Finset.mem_filter.mp h).2.2.2.2
      rw [hv3_eq2] at hodd
      exact absurd hodd (by decide)
    have hpeel_ab : 7 * (∏ p ∈ R₃.erase 3, (1 + p ^ n.factorization p)) ≤
        8 * (∏ p ∈ R₃.erase 3, p ^ n.factorization p) := peel_three_abundance
    obtain ⟨hc1, hc3'⟩ := h1 n hn hS4 h3R3 hv3_eq2 h3_not_odd h5mem ha3 h2ad hab1 hpeel_ab
    have hc3_eq : ∏ p ∈ R₃, p ^ n.factorization p =
        9 * ∏ p ∈ R₃.erase 3, p ^ n.factorization p := by
      rw [← Finset.mul_prod_erase R₃ (fun p => p ^ n.factorization p) h3R3, hv3_eq2]
      rfl
    refine ⟨hc1.trans (le_max_left _ _), ?_⟩
    rw [hc3_eq]
    exact (Nat.mul_le_mul_left 9 hc3').trans (le_max_left _ _)
  · have hv3_ge3 : 3 ≤ n.factorization 3 := by omega
    have h32_27 : 27 * (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤
        32 * (∏ p ∈ R₃, p ^ n.factorization p) := sharp_32_27_bound h3R3 hv3_ge3
    have hjoint : 189 * (∏ p ∈ R₁, (1 + p ^ n.factorization p)) *
        (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤
        256 * ((∏ p ∈ R₁, p ^ n.factorization p) * (∏ p ∈ R₃, p ^ n.factorization p)) := by
      have hmul := Nat.mul_le_mul hab1 h32_27
      linarith
    obtain ⟨hc1, hc3⟩ := h2 n hn hS4 h3R3 hv3_ge3 ha3 h2ad hab1 h32_27 hjoint
    exact ⟨hc1.trans (le_max_right _ _), hc3.trans (le_max_right _ _)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1
