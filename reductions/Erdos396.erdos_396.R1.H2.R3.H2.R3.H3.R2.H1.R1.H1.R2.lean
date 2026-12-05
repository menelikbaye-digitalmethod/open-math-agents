import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1
import Mathlib

/-!
Inside each block, the even offsets are a coarser smoothness condition than every offset.
A uniform overlap turns a positive count of even-offset blocks into the full count.
-/

open Finset

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H1_R2

private theorem cancel_left {C D X y e f : ℕ} (hC : 0 < C)
    (hcount : (D * C) * X < y * e) (hfrac : e ≤ C * f) : D * X < y * f := by
  have hineq : C * (D * X) < C * (y * f) := by
    calc
      C * (D * X) = (C * D) * X := (Nat.mul_assoc C D X).symm
      _ = (D * C) * X := by rw [Nat.mul_comm C D]
      _ < y * e := hcount
      _ ≤ y * (C * f) := Nat.mul_le_mul_left y hfrac
      _ = (y * C) * f := (Nat.mul_assoc y C f).symm
      _ = (C * y) * f := by rw [Nat.mul_comm y C]
      _ = C * (y * f) := Nat.mul_assoc C y f
  exact (Nat.mul_lt_mul_left hC).mp hineq

/-- Even offsets in the block occupy a positive fraction at arbitrarily large scales. -/
def H1 : Prop := by
  classical
  exact ∀ k : ℕ, 6 ≤ k → ∀ D Y : ℕ, ∃ y ≥ max (2 * k + 1) Y, ∀ B : ℕ, ∃ X ≥ B,
    D * X < y * ((range X).filter fun t =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∀ i ≤ k, i % 2 = 0 → ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n).card

/-- A positive fraction of the even-offset blocks are smooth at every offset. -/
def H2 : Prop := by
  classical
  exact ∀ k : ℕ, 6 ≤ k → ∃ C : ℕ, 0 < C ∧ ∀ y : ℕ, 2 * k + 1 ≤ y → ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ((range X).filter fun t =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∀ i ≤ k, i % 2 = 0 → ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n).card ≤
    C * ((range X).filter fun t =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n).card

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1.H1 := by
  classical
  intro hEven hRatio
  intro k hk D Y
  obtain ⟨C, hCpos, hC⟩ := hRatio k hk
  obtain ⟨y, hy, hX⟩ := hEven k hk (D * C) Y
  refine ⟨y, hy, ?_⟩
  intro B
  have hy2 : 2 * k + 1 ≤ y := le_trans (le_max_left (2 * k + 1) Y) hy
  obtain ⟨X₀, hX₀⟩ := hC y hy2
  obtain ⟨X, hXB, hcount⟩ := hX (max B X₀)
  refine ⟨X, le_trans (le_max_left B X₀) hXB, ?_⟩
  intro smooth
  exact cancel_left hCpos hcount (hX₀ X (le_trans (le_max_right B X₀) hXB))

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H1_R2
