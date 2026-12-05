import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1

/-!
# Full-Density Elimination, Bertrand Prime Modulus Embedding, and `k = 4` vs. `k ≥ 5` Split

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1.H1` (forcing a
`k`-term arithmetic progression inside `2 ^ (-i)`-dense locally uniform subsets `B ⊆ range n`) by:

1. **Unconditional full-density discharge (`i = 0`, `ap_of_index_zero`)**:
   When `i = 0`, `n ≤ B.card` and `B ⊆ range n` force `B = range n` via
   `Finset.eq_of_subset_of_card_le`. Enlarging `D` to `max D₀ k` ensures `k < 2 ^ k ≤ 2 ^ D ≤ log n < n`,
   so `(a, d) = (0, 1)` lies entirely in `B`.
2. **Unconditional scale lower bound and Bertrand prime cyclic modulus (`scale_gt_two_mul`)**:
   For `1 ≤ i` and `k ≤ D`, `(i + 2) ^ D ≥ 2 ^ k > 2 * k` forces `2 * k < n`, and
   `Nat.exists_prime_lt_and_le_two_mul` supplies an ambient prime modulus `p` with
   `k * n < p ≤ 2 * k * n` (preventing wrap-around of `ℕ`-progressions in `ZMod p`).
3. **Length-4 (`U³`) vs. higher-length (`k ≥ 5`, `U^{k-1}`) separation**:
   Splits the remaining `1 ≤ i` regime with ambient Bertrand prime `p` into the four-term base case
   `k = 4` (`H1`) and longer progressions `5 ≤ k` (`H2`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1_H1_R1

open Finset Real

private lemma two_mul_lt_two_pow : ∀ m : ℕ, 3 ≤ m → 2 * m < 2 ^ m
  | 3, _ => by decide
  | 4, _ => by decide
  | m + 5, _ => by
    have ih := two_mul_lt_two_pow (m + 4) (by omega)
    rw [pow_succ]
    omega

private lemma scale_gt_two_mul {k i n D : ℕ} (hk : 4 ≤ k) (hkD : k ≤ D)
    (hlog : ((i : ℝ) + 2) ^ D ≤ Real.log (n : ℝ)) : 2 * k < n := by
  have hbase : (2 : ℝ) ≤ (i : ℝ) + 2 := by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ (i : ℝ))]
  have hpow : (2 : ℝ) ^ k ≤ ((i : ℝ) + 2) ^ D := by
    calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ D := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkD
      _ ≤ ((i : ℝ) + 2) ^ D := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hbase D
  have hgt_nat : 2 * k < 2 ^ k := two_mul_lt_two_pow k (by omega)
  have hgt_r : (2 * (k : ℝ)) < (2 : ℝ) ^ k := by exact_mod_cast hgt_nat
  have hlog_gt : (2 * (k : ℝ)) < Real.log (n : ℝ) := lt_of_lt_of_le hgt_r (hpow.trans hlog)
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, Real.log_zero] at hlog_gt
    have : (0 : ℝ) < 2 * (k : ℝ) := by exact_mod_cast (show 0 < 2 * k by omega)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hlog_le_self : Real.log (n : ℝ) < (n : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hn_pos
    linarith
  have hlt_r : (2 * (k : ℝ)) < (n : ℝ) := lt_trans hlog_gt hlog_le_self
  exact_mod_cast hlt_r

private lemma ap_of_index_zero {k n : ℕ} {B : Finset ℕ}
    (hk_lt : 2 * k < n) (hB : B ⊆ Finset.range n) (hdens : n ≤ 2 ^ 0 * B.card) :
    ∃ a d : ℕ, 0 < d ∧ ∀ j : Fin k, a + j.val * d ∈ B := by
  have hBeq : B = Finset.range n :=
    Finset.eq_of_subset_of_card_le hB (by simpa using hdens)
  refine ⟨0, 1, zero_lt_one, fun j => ?_⟩
  rw [hBeq, Finset.mem_range]
  have hj := j.isLt
  omega

/-- Four-term progression forcing (`k = 4`) for `1 ≤ i` at locally uniform dyadic density with
Bertrand prime modulus `4 * n < p ≤ 8 * n`. -/
def H1 : Prop :=
  ∃ D : ℕ, 1 ≤ D ∧
    ∀ i n p : ℕ, 1 ≤ i → 8 < n → p.Prime → 4 * n < p → p ≤ 8 * n →
      ((i : ℝ) + 2) ^ D ≤ Real.log (n : ℝ) →
      ∀ B : Finset ℕ, B ⊆ Finset.range n → n ≤ 2 ^ i * B.card →
        (∀ t M : ℕ, n ≤ 2 * 2 ^ i * M → 2 ^ i * (B ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        ∃ a d : ℕ, 0 < d ∧ ∀ j : Fin 4, a + j.val * d ∈ B

/-- Higher-length progression forcing (`5 ≤ k`) for `1 ≤ i` at locally uniform dyadic density with
Bertrand prime modulus `k * n < p ≤ 2 * k * n`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ D : ℕ, 1 ≤ D ∧
    ∀ i n p : ℕ, 1 ≤ i → 2 * k < n → p.Prime → k * n < p → p ≤ 2 * k * n →
      ((i : ℝ) + 2) ^ D ≤ Real.log (n : ℝ) →
      ∀ B : Finset ℕ, B ⊆ Finset.range n → n ≤ 2 ^ i * B.card →
        (∀ t M : ℕ, n ≤ 2 * 2 ^ i * M → 2 ^ i * (B ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        ∃ a d : ℕ, 0 < d ∧ ∀ j : Fin k, a + j.val * d ∈ B

/-- Main reduction bridge. -/
theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1.H1 := by
  intro h1 h2 k hk
  by_cases hk4 : k = 4
  · subst hk4
    obtain ⟨D₁, _, force1⟩ := h1
    let D := max D₁ 4
    refine ⟨D, fun i n hlog B hB hdens hunif => ?_⟩
    have hn8 : 8 < n := scale_gt_two_mul (by decide : 4 ≤ 4) (le_max_right D₁ 4) hlog
    by_cases hi0 : i = 0
    · subst hi0
      exact ap_of_index_zero hn8 hB hdens
    · have hi1 : 1 ≤ i := by omega
      obtain ⟨p, hp_pr, hp_gt, hp_le⟩ :=
        Nat.exists_prime_lt_and_le_two_mul (4 * n) (by omega : 4 * n ≠ 0)
      have hpow : ((i : ℝ) + 2) ^ D₁ ≤ ((i : ℝ) + 2) ^ D :=
        pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (i : ℝ) + 2) (le_max_left D₁ 4)
      exact force1 i n p hi1 hn8 hp_pr hp_gt (by omega) (hpow.trans hlog) B hB hdens hunif
  · have hk5 : 5 ≤ k := by omega
    obtain ⟨D₂, _, force2⟩ := h2 k hk5
    let D := max D₂ k
    refine ⟨D, fun i n hlog B hB hdens hunif => ?_⟩
    have hnk : 2 * k < n := scale_gt_two_mul hk (le_max_right D₂ k) hlog
    by_cases hi0 : i = 0
    · subst hi0
      exact ap_of_index_zero hnk hB hdens
    · have hi1 : 1 ≤ i := by omega
      obtain ⟨p, hp_pr, hp_gt, hp_le⟩ :=
        Nat.exists_prime_lt_and_le_two_mul (k * n) (Nat.mul_ne_zero (by omega) (by omega))
      have hpow : ((i : ℝ) + 2) ^ D₂ ≤ ((i : ℝ) + 2) ^ D :=
        pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (i : ℝ) + 2) (le_max_left D₂ k)
      exact force2 i n p hi1 hnk hp_pr hp_gt (by simpa [mul_assoc] using hp_le) (hpow.trans hlog) B hB hdens hunif

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1_H1_R1
