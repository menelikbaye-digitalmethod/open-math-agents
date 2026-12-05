import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R1

/-! Invert a quantitative progression threshold at integer density levels. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2

open Real

/-- Quantitative Szemerédi threshold at the discrete density levels exp (-m). -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ m N : ℕ, 1 ≤ m → exp (A * (m : ℝ) ^ B) ≤ N →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → N * exp (-(m : ℝ)) ≤ S.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

/-- Integer-scale inversion. For large x one can take m near
(log x / A) raised to the power 1 / B. The constant covers small x. -/
def H2 : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, 3 ≤ x →
    let w := D * exp (-((log (log x)) ^ (2 : ℝ)))
    1 ≤ w ∨ ∃ m : ℕ, 1 ≤ m ∧ exp (A * (m : ℝ) ^ B) ≤ x ∧ exp (-(m : ℝ)) ≤ w

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1.H1 := by
  intro hprog hinv k hk
  obtain ⟨A, B, hA, hB, h⟩ := hprog k hk
  obtain ⟨D, hD, hscale⟩ := hinv A B hA hB
  refine ⟨D, 1, 1, hD, zero_lt_one, zero_lt_one, ?_⟩
  intro N hN S hS hfree
  let w := D * exp (-((log (log (N : ℝ))) ^ (2 : ℝ)))
  have hn : (0 : ℝ) ≤ N := by positivity
  have hsize : (S.card : ℝ) ≤ N * w := by
    rcases hscale N (by exact_mod_cast hN) with hsmall | ⟨m, hm, hlength, hw⟩
    · have hc : S.card ≤ N := (Finset.card_mono hS).trans_eq (Nat.card_Icc 1 N)
      exact (show (S.card : ℝ) ≤ N by exact_mod_cast hc).trans
        (le_mul_of_one_le_right hn hsmall)
    · have hthin : (S.card : ℝ) < N * exp (-(m : ℝ)) :=
        lt_of_not_ge fun hd => hfree (h m N hm hlength S hS hd)
      exact hthin.le.trans (mul_le_mul_of_nonneg_left hw hn)
  convert hsize using 1 <;> simp [w, mul_assoc, mul_left_comm, one_add_one_eq_two]

end OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2
