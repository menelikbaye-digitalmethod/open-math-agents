import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R2
import Mathlib

/-!
# Step H2: a sequence with `4 f(j) ≤ f(j / 2)` whenever `j f(j) > ε` has `j f(j) → 0`

For `0 ≤ f ≤ 1`: along `j → j / 2` the quantity `(j + 1)² f(j)` does not decrease while `j f(j) > δ`, so it stays
below `(2 J)²` (`E142Iter.iter`).
-/

namespace E142Iter

/-- If `4 f(j) ≤ f(j / 2)` whenever `j f(j) > ε` and `j` is large, and `0 ≤ f ≤ 1`, then `j f(j) → 0`.
Along `j → j / 2` the condition `j f(j) > δ` persists and `(j + 1)² f(j)` does not decrease, so
`(j + 1)² f(j) ≤ (2 J)²` where `J` is the threshold; hence `j f(j) > δ` fails for `j > (2 J)² / δ`. -/
theorem iter : ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j ∧ f j ≤ 1) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in Filter.atTop, ε < (j : ℝ) * f j → 4 * f j ≤ f (j / 2)) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in Filter.atTop, (j : ℝ) * f j ≤ δ := by
  intro f hf hstep δ hδ
  obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atTop.1 (hstep δ hδ)
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = max J₁ 2 := ⟨_, rfl⟩
  have hJ2 : 2 ≤ J := by
    rw [hJ]
    exact le_max_right _ _
  have hJstep : ∀ j, J ≤ j → δ < (j : ℝ) * f j → 4 * f j ≤ f (j / 2) :=
    fun j hj => hJ₁ j (le_trans (by rw [hJ]; exact le_max_left _ _) hj)
  have key : ∀ j : ℕ, J ≤ j → δ < (j : ℝ) * f j → ((j : ℝ) + 1) ^ 2 * f j ≤ (2 * (J : ℝ)) ^ 2 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj hlt
      have hfj := hf j
      by_cases hhalf : J ≤ j / 2
      · have h4 := hJstep j hj hlt
        have hj2 : j / 2 < j := Nat.div_lt_self (by omega) (by norm_num)
        have hdiv : (j : ℝ) - 1 ≤ 2 * ((j / 2 : ℕ) : ℝ) := by
          have h1 : j ≤ 2 * (j / 2) + 1 := by omega
          have h2 : (j : ℝ) ≤ 2 * ((j / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
          linarith
        have hjr : (2 : ℝ) ≤ j := by exact_mod_cast (le_trans hJ2 hj)
        have hh0 : (0 : ℝ) ≤ ((j / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hlt2 : δ < ((j / 2 : ℕ) : ℝ) * f (j / 2) := by
          have h5 : ((j / 2 : ℕ) : ℝ) * (4 * f j) ≤ ((j / 2 : ℕ) : ℝ) * f (j / 2) :=
            mul_le_mul_of_nonneg_left h4 hh0
          have h6 : (0 : ℝ) ≤ (4 * ((j / 2 : ℕ) : ℝ) - j) * f j :=
            mul_nonneg (by linarith) hfj.1
          nlinarith
        have h7 := ih (j / 2) hj2 hhalf hlt2
        have hsq : ((j : ℝ) + 1) ^ 2 ≤ (2 * ((j / 2 : ℕ) : ℝ) + 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h8 : ((j : ℝ) + 1) ^ 2 * f j ≤ (2 * ((j / 2 : ℕ) : ℝ) + 2) ^ 2 * f j :=
          mul_le_mul_of_nonneg_right hsq hfj.1
        have h9 : (((j / 2 : ℕ) : ℝ) + 1) ^ 2 * (4 * f j) ≤ (((j / 2 : ℕ) : ℝ) + 1) ^ 2 * f (j / 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        nlinarith
      · have hj' : j + 1 ≤ 2 * J := by omega
        have hj'' : (j : ℝ) + 1 ≤ 2 * (J : ℝ) := by exact_mod_cast hj'
        have hsq : ((j : ℝ) + 1) ^ 2 ≤ (2 * (J : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hj'' 2
        have h1 := mul_le_mul_of_nonneg_left hfj.2 (sq_nonneg ((j : ℝ) + 1))
        linarith
  filter_upwards [Filter.eventually_ge_atTop (max J (⌈(2 * (J : ℝ)) ^ 2 / δ⌉₊ + 1))] with j hj
  by_contra hcon
  have hlt : δ < (j : ℝ) * f j := not_le.1 hcon
  have hjJ : J ≤ j := le_trans (le_max_left _ _) hj
  have h1 := key j hjJ hlt
  have hjbig : (2 * (J : ℝ)) ^ 2 / δ < j := by
    have h2 : ⌈(2 * (J : ℝ)) ^ 2 / δ⌉₊ + 1 ≤ j := le_trans (le_max_right _ _) hj
    have h3 : ((⌈(2 * (J : ℝ)) ^ 2 / δ⌉₊ : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast h2
    have := Nat.le_ceil ((2 * (J : ℝ)) ^ 2 / δ)
    linarith
  rw [div_lt_iff₀ hδ] at hjbig
  have hfj := hf j
  have hjr : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hlt.le hjr, mul_nonneg hjr hfj.1]

end E142Iter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2.H2 :=
  E142Iter.iter
