import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2
import Mathlib

/-!
# Bridge step `Erdos626.erdos_626.variants.h_odd_conjecture.R2.H1`

The two-sided integer power bounds for `h(m,n)` give `log h / log n → 2/(m+1)`: after taking
logarithms and dividing by `k(m+1) log n` they read `2/(m+1) - 1/k ≤ log h/log n ≤ 2/(m+1) + 1/k`,
and `k` is chosen with `1/k < ε`.
-/

open Filter
open scoped Topology

theorem OMA.solution :
    OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2.H1 := by
  intro H m hm
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk1, hk2, hk3⟩ : ∃ k : ℕ, 0 < k ∧ m + 1 < 2 * k ∧ 1 / (k : ℝ) < ε := by
    have hpos : (0 : ℝ) < ε := hε
    obtain ⟨K, hK⟩ := exists_nat_gt (max (1 / ε) ((m : ℝ) + 2))
    have hKm : ((m : ℝ) + 2) < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
    have hKinv : 1 / ε < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
    have hKposR : (0 : ℝ) < (K : ℝ) := lt_trans (by positivity) hKinv
    have hKpos : 0 < K := by exact_mod_cast hKposR
    refine ⟨K, hKpos, ?_, ?_⟩
    · have h1 : ((m : ℝ) + 1) < (K : ℝ) := by linarith
      have h2 : m + 1 < K := by exact_mod_cast h1
      omega
    · rw [div_lt_iff₀ hKposR]
      rw [div_lt_iff₀ hpos] at hKinv
      simpa [mul_comm] using hKinv
  obtain ⟨N, hN⟩ := H m hm k hk1
  refine ⟨max N 3, ?_⟩
  intro n hn
  obtain ⟨hb1, hb2⟩ := hN n (le_trans (le_max_left _ _) hn)
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  set l : ℝ := Real.log (n : ℝ) with hl_def
  set g : ℝ := Real.log (Erdos626.h m n : ℝ) with hg_def
  set A : ℝ := (k : ℝ) * ((m : ℝ) + 1) with hA_def
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hl : 0 < l := by
    rw [hl_def]
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < n)
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hmR : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hA : 0 < A := by rw [hA_def]; positivity
  have hAne : A ≠ 0 := ne_of_gt hA
  -- h > 0, forced by the first bound
  have hhpos : (0 : ℝ) < (Erdos626.h m n : ℝ) := by
    rcases Nat.eq_zero_or_pos (Erdos626.h m n) with h0 | h0
    · exfalso
      rw [h0] at hb1
      rw [Nat.zero_pow (by positivity : 0 < k * (m + 1)), Nat.zero_mul] at hb1
      have hp : 0 < n ^ (2 * k) := by positivity
      omega
    · exact_mod_cast h0
  -- logs of the two integer bounds
  have hU : g * A ≤ (2 * (k : ℝ) + ((m : ℝ) + 1)) * l := by
    have h2' : ((Erdos626.h m n ^ (k * (m + 1)) : ℕ) : ℝ) ≤ ((n ^ (2 * k + (m + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hb2
    rw [Nat.cast_pow, Nat.cast_pow] at h2'
    have hl2 := Real.log_le_log (by positivity) h2'
    rw [Real.log_pow, Real.log_pow] at hl2
    have hcast1 : ((k * (m + 1) : ℕ) : ℝ) = A := by rw [hA_def]; push_cast; ring
    have hcast2 : ((2 * k + (m + 1) : ℕ) : ℝ) = 2 * (k : ℝ) + ((m : ℝ) + 1) := by push_cast; ring
    rw [hcast1, hcast2, ← hg_def, ← hl_def] at hl2
    linarith
  have hL : (2 * (k : ℝ) - ((m : ℝ) + 1)) * l ≤ g * A := by
    have h1' : ((n ^ (2 * k) : ℕ) : ℝ) ≤ ((Erdos626.h m n ^ (k * (m + 1)) * n ^ (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast hb1
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at h1'
    have hl1 := Real.log_le_log (by positivity) h1'
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hl1
    have hcast1 : ((k * (m + 1) : ℕ) : ℝ) = A := by rw [hA_def]; push_cast; ring
    have hcast2 : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    have hcast3 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast1, hcast2, hcast3, ← hg_def, ← hl_def] at hl1
    linarith
  have hupper : g / l ≤ 2 / ((m : ℝ) + 1) + 1 / (k : ℝ) := by
    rw [div_le_iff₀ hl]
    have hexp : (2 / ((m : ℝ) + 1) + 1 / (k : ℝ)) * l * A
        = (2 * (k : ℝ) + ((m : ℝ) + 1)) * l := by
      rw [hA_def]
      first | (field_simp; ring) | field_simp
    have hkey : g * A ≤ ((2 / ((m : ℝ) + 1) + 1 / (k : ℝ)) * l) * A :=
      calc g * A ≤ (2 * (k : ℝ) + ((m : ℝ) + 1)) * l := hU
        _ = ((2 / ((m : ℝ) + 1) + 1 / (k : ℝ)) * l) * A := hexp.symm
    exact le_of_mul_le_mul_right hkey hA
  have hlower : 2 / ((m : ℝ) + 1) - 1 / (k : ℝ) ≤ g / l := by
    rw [le_div_iff₀ hl]
    have hexp : ((2 / ((m : ℝ) + 1) - 1 / (k : ℝ)) * l) * A
        = (2 * (k : ℝ) - ((m : ℝ) + 1)) * l := by
      rw [hA_def]
      first | (field_simp; ring) | field_simp
    have hkey : ((2 / ((m : ℝ) + 1) - 1 / (k : ℝ)) * l) * A ≤ g * A :=
      calc ((2 / ((m : ℝ) + 1) - 1 / (k : ℝ)) * l) * A
          = (2 * (k : ℝ) - ((m : ℝ) + 1)) * l := hexp
        _ ≤ g * A := hL
    exact le_of_mul_le_mul_right hkey hA
  rw [Real.dist_eq]
  have hbound : |g / l - 2 / ((m : ℝ) + 1)| ≤ 1 / (k : ℝ) := by
    rw [abs_sub_le_iff]
    constructor <;> linarith
  exact lt_of_le_of_lt hbound hk3
