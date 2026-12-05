import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R2

/-! Coordinate vertices project under a weighted sum to successive terms of a progression. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R2_H1_R1

open Real

/-- A quantitative corners estimate in a box of side N. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∃ C : ℝ, ∀ (N : ℕ) (A : Finset (Fin k → ℕ)),
    2 ≤ N → (∀ x ∈ A, ∀ j, x j < N) → 0 < A.card →
    log ((N : ℝ) ^ k / A.card) + C ≤ 8 * log (log (N : ℝ)) →
    ∃ x : Fin k → ℕ, ∃ d : ℕ, 0 < d ∧
      ∀ i : Fin k, (fun j ↦ x j + if i = j then d else 0) ∈ A

/-- Averaging translates of a weighted coordinate sum loses only a
dimension-dependent additive constant in log inverse density. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ D : ℝ, ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N →
    S ⊆ Finset.Icc 1 N → 0 < S.card →
    ∃ (t : ℤ) (A : Finset (Fin k → ℕ)), 0 < A.card ∧
      (∀ x ∈ A, ∀ j, x j < N) ∧
      (∀ x ∈ A, ∃ s ∈ S, (s : ℤ) = t + ↑(∑ j : Fin k, j.val * x j)) ∧
      log ((N : ℝ) ^ k / A.card) ≤ log (2 * (N : ℝ) / S.card) + D

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R2.H1 := by
  intro corners lift k hk hodd
  obtain ⟨C, hc⟩ := corners k hk hodd
  obtain ⟨D, hl⟩ := lift k
  refine ⟨2, D + C, ?_⟩
  intro N S hN hS hm hfree p _ hbudget
  obtain ⟨t, A, hA, hbox, hf, hdens⟩ := hl N S hN hS hm
  have hp : log (2 * (N : ℝ) / S.card) ≤ p := le_max_right _ _
  obtain ⟨x, d, hd, hx⟩ := hc N A hN hbox hA (by linarith)
  have vertex (i : Fin k) : ∃ s ∈ S,
      (s : ℤ) = t + ↑(∑ j : Fin k, j.val * x j) + ↑(i.val * d) := by
    obtain ⟨s, hs, he⟩ := hf _ (hx i)
    refine ⟨s, hs, ?_⟩
    simp only [Nat.mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Nat.cast_add] at he
    simpa [add_assoc] using he
  let z : Fin k := ⟨0, by omega⟩
  obtain ⟨a, _, ha⟩ := vertex z
  simp only [z, zero_mul, Nat.cast_zero, add_zero] at ha
  exfalso
  apply hfree
  refine ⟨a, d, hd, fun i hi ↦ ?_⟩
  obtain ⟨s, hs, he⟩ := vertex ⟨i, hi⟩
  change (s : ℤ) = _ + ↑(i * d) at he
  rw [← ha] at he
  have heq : s = a + i * d := by exact_mod_cast he
  simpa [← heq] using hs

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R2_H1_R1
