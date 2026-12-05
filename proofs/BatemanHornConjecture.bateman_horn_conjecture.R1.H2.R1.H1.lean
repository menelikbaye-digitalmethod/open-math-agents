import OMAReductions.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H2_R1
import Mathlib

/-!
# Step `BatemanHornConjecture.bateman_horn_conjecture.R1.H2.R1.H1`

The integer-threshold Cauchy condition on the prime tails implies convergence of the partial
sums over `Nat.primesBelow N`: the tails are differences of partial sums, so the partial
sums form a Cauchy sequence in the complete space `ℝ`.
-/

namespace OMAStepBatemanHornR1H2R1H1

open Filter Topology

theorem primesBelow_mono {m n : ℕ} (h : m ≤ n) : Nat.primesBelow m ⊆ Nat.primesBelow n := by
  intro x hx
  rw [Nat.mem_primesBelow] at hx ⊢
  exact ⟨by omega, hx.2⟩

theorem conv (a : ℕ → ℝ)
    (h : ∀ k : ℕ, 1 ≤ k → ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n →
      (k : ℝ) * |∑ p ∈ Nat.primesBelow n \ Nat.primesBelow m, a p| ≤ 1) :
    ∃ c : ℝ, Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesBelow N, a p) atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨M, hM⟩ := h (⌈1 / ε⌉₊ + 1) (by omega)
  refine ⟨M, fun n hn => ?_⟩
  have hk := hM M n le_rfl hn
  rw [Real.dist_eq, ← Finset.sum_sdiff (primesBelow_mono hn), add_sub_cancel_right]
  have hpos : (0 : ℝ) < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by positivity
  have hgt : 1 / ε < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
  rw [div_lt_iff₀ hε] at hgt
  set t := |∑ p ∈ Nat.primesBelow n \ Nat.primesBelow M, a p|
  have ht : 0 ≤ t := abs_nonneg _
  by_contra hcon
  push_neg at hcon
  have : ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) * ε ≤ ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) * t :=
    mul_le_mul_of_nonneg_left hcon hpos.le
  linarith

end OMAStepBatemanHornR1H2R1H1

theorem OMA.solution : OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H2_R1.H1 := by
  intro h f hf hd
  exact OMAStepBatemanHornR1H2R1H1.conv _ (h f hf hd)
