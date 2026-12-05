import OMAStatements.S_oeis_a301719
import Mathlib

namespace OMA.S_oeis_a301719

lemma shell_rec (n : ℕ) : shell (n + 7) = shell (n + 6) + shell (n + 2) - shell (n + 1) := by
  rw [shell]

lemma shell_per (m : ℕ) : shell (m + 6) = shell (m + 1) + 28 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 6 with h | h
    · interval_cases m <;> simp [shell]
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 6 := ⟨m - 6, by omega⟩
      have e1 : shell (n + 12) = shell (n + 11) + shell (n + 7) - shell (n + 6) := shell_rec (n + 5)
      have e2 : shell (n + 11) = shell (n + 6) + 28 := ih (n + 5) (by omega)
      show shell (n + 12) = shell (n + 7) + 28
      omega

lemma shell_bound (m : ℕ) : -5 ≤ 5 * (shell m : ℤ) - 28 * m ∧ 5 * (shell m : ℤ) - 28 * m ≤ 5 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 6 with h | h
    · interval_cases m <;> simp [shell]
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 6 := ⟨m - 6, by omega⟩
      have e2 : shell (n + 6) = shell (n + 1) + 28 := shell_per n
      have := ih (n + 1) (by omega)
      push_cast at this
      rw [e2]
      push_cast
      constructor <;> linarith [this.1, this.2]

lemma a_bound (n : ℕ) : |5 * (a n : ℤ) - 14 * (n : ℤ) * (n + 1)| ≤ 5 * (n + 1) := by
  have h : ∀ n : ℕ, -(5 * ((n : ℤ) + 1)) ≤ 5 * (a n : ℤ) - 14 * (n : ℤ) * (n + 1) ∧
      5 * (a n : ℤ) - 14 * (n : ℤ) * (n + 1) ≤ 5 * ((n : ℤ) + 1) := by
    intro n
    induction n with
    | zero => simp [a, shell]
    | succ n ih =>
      have e : a (n + 1) = a n + shell (n + 1) := by simp [a, Finset.sum_range_succ]
      have := shell_bound (n + 1)
      rw [e]
      push_cast at *
      constructor <;> nlinarith [ih.1, ih.2, this.1, this.2]
  rw [abs_le]
  exact h n

end OMA.S_oeis_a301719

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a301719.main := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨⌈2 / ε⌉₊ + 1, fun n hn => ?_⟩
  have hnr : (2 / ε : ℝ) + 1 ≤ n := by
    have h1 : (⌈2 / ε⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have h2 := Nat.le_ceil (2 / ε)
    linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : (0 : ℝ) < 2 / ε := by positivity
    linarith
  have hb := OMA.S_oeis_a301719.a_bound n
  obtain ⟨b1, b2⟩ := abs_le.mp hb
  have b1' : -(5 * ((n : ℝ) + 1)) ≤ 5 * (OMA.S_oeis_a301719.a n : ℝ) - 14 * (n : ℝ) * (n + 1) := by exact_mod_cast b1
  have b2' : 5 * (OMA.S_oeis_a301719.a n : ℝ) - 14 * (n : ℝ) * (n + 1) ≤ 5 * ((n : ℝ) + 1) := by exact_mod_cast b2
  have hD : (0 : ℝ) < 14 * (n : ℝ) ^ 2 / 5 := by positivity
  rw [Real.dist_eq, show (OMA.S_oeis_a301719.a n : ℝ) / (14 * (n : ℝ) ^ 2 / 5) - 1 =
      ((OMA.S_oeis_a301719.a n : ℝ) - 14 * (n : ℝ) ^ 2 / 5) / (14 * (n : ℝ) ^ 2 / 5) by field_simp,
    abs_div, abs_of_pos hD, div_lt_iff₀ hD, abs_lt]
  have hεn : 2 + ε ≤ ε * n := by
    have : (2 / ε) * ε = 2 := by field_simp
    nlinarith
  constructor <;> nlinarith
