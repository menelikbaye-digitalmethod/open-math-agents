import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2
import Mathlib

/-!
Inside each nine-term window, the even offsets are a coarser certificate than all nine.
A uniform overlap turns a positive density of even-offset windows into the full count.
-/

open Finset

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H1_R2

/-- Even offsets in the nine-term window occupy a positive fraction at arbitrarily large scales. -/
def H1 : Prop := by
  classical
  exact ∃ C : ℕ, ∀ J : ℕ, ∃ Y ≥ J, 2 ≤ Y ∧
    Y^3 < C * ((Icc (Y^3 + 9) (2*Y^3 - 9)).filter (fun m =>
      ∀ i < 9, i % 2 = 0 → ∃ a b c : ℕ, a ≤ Y ∧ b ≤ Y ∧ c ≤ Y ∧
        2*Y^2 ≤ a*b*c ∧ a*b*c ∣ m-i)).card

/-- A positive fraction of the even-offset windows are certified at every offset. -/
def H2 : Prop := by
  classical
  exact ∃ D : ℕ, ∀ Y : ℕ, 2 ≤ Y →
    ((Icc (Y^3 + 9) (2*Y^3 - 9)).filter (fun m =>
      ∀ i < 9, i % 2 = 0 → ∃ a b c : ℕ, a ≤ Y ∧ b ≤ Y ∧ c ≤ Y ∧
        2*Y^2 ≤ a*b*c ∧ a*b*c ∣ m-i)).card ≤
    D * ((Icc (Y^3 + 9) (2*Y^3 - 9)).filter (fun m =>
      ∀ i < 9, ∃ a b c : ℕ, a ≤ Y ∧ b ≤ Y ∧ c ≤ Y ∧
        2*Y^2 ≤ a*b*c ∧ a*b*c ∣ m-i)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2.H1 := by
  classical
  intro hEven hAll
  obtain ⟨C, hC⟩ := hEven
  obtain ⟨D, hD⟩ := hAll
  refine ⟨C * D, ?_⟩
  intro J
  obtain ⟨Y, hYJ, hY2, hcount⟩ := hC J
  have hfrac := hD Y hY2
  refine ⟨Y, hYJ, hY2, ?_⟩
  simpa [Nat.mul_assoc] using hcount.trans_le (Nat.mul_le_mul_left C hfrac)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H1_R2
