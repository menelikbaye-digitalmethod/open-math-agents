import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1
import Mathlib

/-!
# Dyadic Interval-Submultiplicative Stretched-Exponential Reduction (`k ≥ 4`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1.H1` into:

1. `H1` (interval covering submultiplicativity): `4 ≤ k → N ≤ q * M → r k N ≤ q * r k M`.
2. `H2` (dyadic stretched-exponential saving): for each `k ≥ 4`,
   `r k (2 ^ m) ≤ C * 2 ^ m * exp(-c * m^ε)` for all `m ≥ 1`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3

open Erdos142 Real

/-- Interval covering submultiplicativity of `r k` for `k ≥ 4`. -/
def H1 : Prop :=
  ∀ k q M N : ℕ, 4 ≤ k → N ≤ q * M → r k N ≤ q * r k M

/-- Stretched-exponential upper bound on `r k (2 ^ m)` along dyadic scales `m ≥ 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ m : ℕ, 1 ≤ m → (r k (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * exp (-c * (m : ℝ) ^ ε)

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

private lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hk
  obtain ⟨C, c, ε, hC, hc, hε, hdyad⟩ := h2 k hk
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  let c' : ℝ := c / (2 * log 2) ^ ε
  have hc' : 0 < c' := by positivity
  refine ⟨2 * C, c', ε, by positivity, hc', hε, ?_⟩
  intro M S hM2 hS hgt
  by_contra hno
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega : 1 < k)]
    rintro ⟨a, d, hd, hmem⟩
    exact hno ⟨a, d, hd, fun i hi => Finset.mem_coe.mp (hmem i hi)⟩
  have hScard : (S.card : ℝ) ≤ (r k M : ℝ) := by exact_mod_cast card_le_r hS hfree
  let m : ℕ := Nat.log 2 M
  have hm1 : 1 ≤ m :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 1 ≤ M)
  have h2m_le : 2 ^ m ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hM_lt : M < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) M
  have hM_le_2 : M ≤ 2 * 2 ^ m := by
    have heq : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega
  have hr_sub : (r k M : ℝ) ≤ 2 * (r k (2 ^ m) : ℝ) := by
    exact_mod_cast h1 k 2 (2 ^ m) M hk hM_le_2
  have hr_dyad : (r k (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * exp (-c * (m : ℝ) ^ ε) := hdyad m hm1
  have h2m_r : (2 : ℝ) ^ m ≤ (M : ℝ) := by exact_mod_cast h2m_le
  have hM_le_pow : M ≤ 2 ^ (2 * m) :=
    hM_lt.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlogM_pos : 0 < log (M : ℝ) := log_pos (by exact_mod_cast (show 1 < M by omega))
  have hlogM_le : log (M : ℝ) ≤ (2 * log 2) * (m : ℝ) := by
    have hl := log_le_log (by exact_mod_cast (show 0 < M by omega))
      (by exact_mod_cast hM_le_pow : (M : ℝ) ≤ (2 : ℝ) ^ (2 * m))
    rw [log_pow] at hl
    push_cast at hl
    linarith
  have hdiv_le : log (M : ℝ) / (2 * log 2) ≤ (m : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hrpow : (log (M : ℝ) / (2 * log 2)) ^ ε ≤ (m : ℝ) ^ ε :=
    rpow_le_rpow (by positivity) hdiv_le hε.le
  rw [div_rpow hlogM_pos.le (by positivity) ε] at hrpow
  have hexp_le : exp (-c * (m : ℝ) ^ ε) ≤ exp (-c' * log (M : ℝ) ^ ε) := by
    apply exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hrpow hc.le
    have heq : c * (log (M : ℝ) ^ ε / (2 * log 2) ^ ε) = c' * log (M : ℝ) ^ ε := by
      dsimp [c']; ring
    linarith
  have hrM_le : (r k M : ℝ) ≤ 2 * C * (M : ℝ) * exp (-c' * log (M : ℝ) ^ ε) := by
    calc
      (r k M : ℝ) ≤ 2 * (r k (2 ^ m) : ℝ) := hr_sub
      _ ≤ 2 * (C * (2 : ℝ) ^ m * exp (-c * (m : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left hr_dyad (by norm_num)
      _ ≤ 2 * (C * (M : ℝ) * exp (-c * (m : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2m_r hC.le) (exp_nonneg _))
            (by norm_num)
      _ = (2 * C * (M : ℝ)) * exp (-c * (m : ℝ) ^ ε) := by ring
      _ ≤ (2 * C * (M : ℝ)) * exp (-c' * log (M : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3
