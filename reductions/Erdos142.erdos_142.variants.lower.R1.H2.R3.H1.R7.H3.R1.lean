import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R7.H3.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R7.H3
-- Credit: @TheBarLab

/-!
# Prime-Cyclic `ZMod p` Transfer and Small-Scale Elimination for `(k - 1)`-AP-Rich Ternary Sets (`R1.H2.R3.H1.R7.H3.R1`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7.H3` by proving unconditionally:
1. `1 ≤ Real.log 3`, hence `(m : ℝ) ≤ Real.log (p : ℝ)` whenever `2 * k * 3^m < p` (`m_le_log_p`);
2. Complete elimination of all bounded scales `1 ≤ m < M₀` via constant inflation
   `C = max (4 * k * C₀) (Real.exp (c₀ * M₀ ^ ε₀))`;
3. Reduction from ternary integer intervals `[1, 3^m]` to `k`-AP-free subsets `E ⊆ ZMod p` of
   prime cyclic groups (`H2`) via the no-wraparound Bertrand prime embedding (`H1`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7_H3_R1

open Erdos142 Finset Real

/-- No-wraparound prime-modulus embedding: every `k`-AP-free `S ⊆ Icc 1 N` (`k ≥ 2`, `N ≥ 1`)
embeds injectively into a `k`-AP-free subset `E ⊆ ZMod p` for a prime `p ∈ (2 k N, 4 k N]`. -/
def H1 : Prop :=
  ∀ k N : ℕ, 2 ≤ k → 1 ≤ N →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree k →
    ∃ p : ℕ, p.Prime ∧ 2 * k * N < p ∧ p ≤ 4 * k * N ∧
      ∃ E : Finset (ZMod p), E.card = S.card ∧
        ∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin k, a + (j.val : ZMod p) * d ∉ E

/-- Core: stretched-exponential density bound for `k`-AP-free subsets `E ⊆ ZMod p` of sufficiently
large prime cyclic groups (`k ≥ 4`). -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C₀ c₀ ε₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 0 < ε₀ ∧ ∃ P₀ : ℕ,
    ∀ p : ℕ, p.Prime → P₀ ≤ p →
      ∀ E : Finset (ZMod p),
        (∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin k, a + (j.val : ZMod p) * d ∉ E) →
        (E.card : ℝ) ≤ C₀ * (p : ℝ) * Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀)

lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h2 := Real.log_lt_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

lemma m_le_log_p {k m p : ℕ} (hk : 4 ≤ k) (hp : 2 * k * 3 ^ m < p) :
    (m : ℝ) ≤ Real.log (p : ℝ) := by
  have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have h3m_lt : (3 : ℝ) ^ m < (p : ℝ) := by
    have hnat : 3 ^ m < p := by
      have hpos : 0 < 3 ^ m := pow_pos (by decide) m
      nlinarith
    exact_mod_cast hnat
  have hlog : Real.log ((3 : ℝ) ^ m) ≤ Real.log (p : ℝ) :=
    Real.log_le_log h3m_pos h3m_lt.le
  rw [Real.log_pow] at hlog
  have h1 : (m : ℝ) ≤ (m : ℝ) * Real.log 3 := by
    nlinarith [one_lt_log_three, Nat.cast_nonneg (α := ℝ) m]
  exact h1.trans hlog

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7.H3 := by
  intro hembed hcore k hk
  obtain ⟨C₀, c₀, ε₀, hC₀, hc₀, hε₀, P₀, hP₀⟩ := hcore k hk
  let M₀ : ℕ := P₀ + 1
  let C : ℝ := max (4 * (k : ℝ) * C₀) (Real.exp (c₀ * (M₀ : ℝ) ^ ε₀))
  have hC : 0 < C := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  refine ⟨C, c₀, ε₀, hC, hc₀, hε₀, ?_⟩
  intro m hm S hSIcc hfree _
  by_cases hmM : M₀ ≤ m
  · have h3m_pos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    obtain ⟨p, hp, hlt, hle, E, hEcard, hEfree⟩ := hembed k (3 ^ m) (by omega) h3m_pos S hSIcc hfree
    have hP₀p : P₀ ≤ p := by
      have h1 : m ≤ 3 ^ m := le_of_lt (Nat.lt_pow_self (by decide : 1 < 3))
      have h2 : 3 ^ m ≤ 2 * k * 3 ^ m := Nat.le_mul_of_pos_left _ (by omega)
      dsimp only [M₀] at hmM
      omega
    have hbound := hP₀ p hp hP₀p E hEfree
    have hmlog : (m : ℝ) ≤ Real.log (p : ℝ) := m_le_log_p hk hlt
    have hpow_le : (m : ℝ) ^ ε₀ ≤ (Real.log (p : ℝ)) ^ ε₀ :=
      Real.rpow_le_rpow (Nat.cast_nonneg m) hmlog hε₀.le
    have hexp_le : Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀) ≤ Real.exp (-c₀ * (m : ℝ) ^ ε₀) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hp_le : (p : ℝ) ≤ 4 * (k : ℝ) * (3 : ℝ) ^ m := by exact_mod_cast hle
    have hC0_le : 4 * (k : ℝ) * C₀ ≤ C := le_max_left _ _
    have hE_eq : (S.card : ℝ) = (E.card : ℝ) := by exact_mod_cast hEcard.symm
    rw [hE_eq]
    calc (E.card : ℝ)
        ≤ C₀ * (p : ℝ) * Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀) := hbound
      _ ≤ C₀ * (4 * (k : ℝ) * (3 : ℝ) ^ m) * Real.exp (-c₀ * (m : ℝ) ^ ε₀) := by
          have h1 : C₀ * (p : ℝ) ≤ C₀ * (4 * (k : ℝ) * (3 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left hp_le hC₀.le
          exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
      _ = (4 * (k : ℝ) * C₀) * (3 : ℝ) ^ m * Real.exp (-c₀ * (m : ℝ) ^ ε₀) := by ring
      _ ≤ C * (3 : ℝ) ^ m * Real.exp (-c₀ * (m : ℝ) ^ ε₀) := by
          have h1 : (4 * (k : ℝ) * C₀) * (3 : ℝ) ^ m ≤ C * (3 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hC0_le (by positivity)
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  · have hm_le : (m : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (le_of_not_ge hmM)
    have hpow_le : (m : ℝ) ^ ε₀ ≤ (M₀ : ℝ) ^ ε₀ :=
      Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le hε₀.le
    have hS_le : (S.card : ℝ) ≤ (3 : ℝ) ^ m := by
      have h1 : S.card ≤ (Finset.Icc 1 (3 ^ m)).card := Finset.card_le_card hSIcc
      rw [Nat.card_Icc] at h1
      have h3p : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
      have h2 : S.card ≤ 3 ^ m := by omega
      exact_mod_cast h2
    have hone : (1 : ℝ) ≤ Real.exp (c₀ * (M₀ : ℝ) ^ ε₀) * Real.exp (-c₀ * (m : ℝ) ^ ε₀) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have hC_ge : Real.exp (c₀ * (M₀ : ℝ) ^ ε₀) ≤ C := le_max_right _ _
    calc (S.card : ℝ)
        ≤ (3 : ℝ) ^ m := hS_le
      _ = 1 * (3 : ℝ) ^ m := (one_mul _).symm
      _ ≤ (Real.exp (c₀ * (M₀ : ℝ) ^ ε₀) * Real.exp (-c₀ * (m : ℝ) ^ ε₀)) * (3 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hone (by positivity)
      _ = Real.exp (c₀ * (M₀ : ℝ) ^ ε₀) * (3 : ℝ) ^ m * Real.exp (-c₀ * (m : ℝ) ^ ε₀) := by ring
      _ ≤ C * (3 : ℝ) ^ m * Real.exp (-c₀ * (m : ℝ) ^ ε₀) := by
          have h1 : Real.exp (c₀ * (M₀ : ℝ) ^ ε₀) * (3 : ℝ) ^ m ≤ C * (3 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hC_ge (by positivity)
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7_H3_R1
