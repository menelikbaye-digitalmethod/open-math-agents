import OMAStatements.S_mo_261015
import Mathlib

-- Problem mo-261015: the conditional-expectation Gronwall inequality is false.
-- Upstream: statements/mo-261015.lean (declaration OMA.S_mo_261015.main)
-- Credit: @marcusbuffett (the asker noted in an answer that it fails even for deterministic
-- sequences)
--
-- Counterexample on the one-point probability space: a = 2, U_k = 1/2, X_k = (1/2)^k for k ≠ 1,
-- X_1 = 3/2, T = 1. Then sum_(k ≤ n) U_k X_k + X_(n+1) ≤ 2 for every n, but
-- X_1 = 3/2 > 2 * (1 - 1/2) = 1.

open MeasureTheory

namespace OMA.P_mo_261015

noncomputable def X (n : ℕ) (_ : Unit) : ℝ := (1 / 2 : ℝ) ^ n + if n = 1 then 1 else 0

noncomputable def U (_ : ℕ) (_ : Unit) : ℝ := 1 / 2

def F : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
  ⟨fun _ => ⊥, fun _ _ _ => le_rfl, fun _ => bot_le⟩

theorem sum_eq (n : ℕ) : ∑ k ∈ Finset.range (n + 1), U k () * X k () =
    1 - (1 / 2 : ℝ) ^ (n + 1) + if 1 ≤ n then 1 / 2 else 0 := by
  induction n with
  | zero => simp [U, X]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [U, X]; norm_num
    · have h1 : 1 ≤ n := h
      have h2 : n + 1 ≠ 1 := by omega
      simp only [U, X, h1, h2, if_true, if_false, show 1 ≤ n + 1 by omega]
      ring

theorem key (n : ℕ) : X (n + 1) () ≤ 2 - ∑ k ∈ Finset.range (n + 1), U k () * X k () := by
  rw [sum_eq]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [X]; norm_num
  · have h1 : 1 ≤ n := h
    have h2 : n + 1 ≠ 1 := by omega
    simp only [X, h1, h2, if_true, if_false]
    have : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
    linarith

end OMA.P_mo_261015

open OMA.P_mo_261015 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261015.main) := by
  intro h
  have hX : Adapted F X := fun n => measurable_const
  have hU : Adapted F U := fun n => measurable_const
  have H := h Unit inferInstance (Measure.dirac ()) inferInstance F X U 2 (fun _ => 1) hX hU
    (fun n => integrable_const _)
    (fun n ω => by unfold X; positivity)
    (fun n ω => by unfold U; norm_num)
    (fun n => by
      have hc : (Measure.dirac ())[X (n + 1) | F n] = fun _ => X (n + 1) () := by
        have : X (n + 1) = fun _ => X (n + 1) () := rfl
        rw [this, condExp_const (F.le n)]
      rw [hc]
      exact Filter.Eventually.of_forall (fun ω => by cases ω; exact key n))
    (isStoppingTime_const F 1) ⟨1, fun _ => le_rfl⟩
  simp [X, U] at H
  norm_num at H
