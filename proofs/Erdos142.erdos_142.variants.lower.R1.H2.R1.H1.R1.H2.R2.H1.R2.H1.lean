import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2_H1_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R2.H1.R2.H1
-- Credit: @Salofe
-- Gowers differencing: peel off the first cube coordinate (Fin.consEquiv on the shifts and on
-- the vertices), bound each derivative cube sum by p^(s+1), then count popular shifts.

namespace OMA.Helpers

open Finset

/-- Erdos142 differencing: splitting the first cube coordinate turns it into a shift t. -/
theorem erdos142_cube_split {p : ℕ} [Fact p.Prime] (s : ℕ) (f : ZMod p → ℝ) (x : ZMod p) :
    (∑ h : Fin (s + 1) → ZMod p, ∏ ω : Fin (s + 1) → Bool,
        f (x + ∑ j : Fin (s + 1), if ω j then h j else 0)) =
      ∑ t : ZMod p, ∑ h : Fin s → ZMod p, ∏ τ : Fin s → Bool,
        (f (x + ∑ j : Fin s, if τ j then h j else 0) *
          f (x + t + ∑ j : Fin s, if τ j then h j else 0)) := by
  have e1 := Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (s + 1) => ZMod p)
    (fun q => ∏ ω : Fin (s + 1) → Bool,
      f (x + ∑ j : Fin (s + 1),
        if ω j then (Fin.cons q.1 q.2 : Fin (s + 1) → ZMod p) j else 0))
    (fun h => ∏ ω : Fin (s + 1) → Bool,
      f (x + ∑ j : Fin (s + 1), if ω j then h j else 0)) (fun q => rfl)
  rw [← e1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun h _ => ?_
  have e2 := Fintype.prod_equiv (Fin.consEquiv fun _ : Fin (s + 1) => Bool)
    (fun q => f (x + ∑ j : Fin (s + 1),
        if (Fin.cons q.1 q.2 : Fin (s + 1) → Bool) j
          then (Fin.cons t h : Fin (s + 1) → ZMod p) j else 0))
    (fun ω => f (x + ∑ j : Fin (s + 1),
        if ω j then (Fin.cons t h : Fin (s + 1) → ZMod p) j else 0)) (fun q => rfl)
  rw [← e2, Fintype.prod_prod_type, Fintype.prod_bool, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ↓reduceIte, Bool.false_eq_true,
    zero_add]
  rw [mul_comm, add_assoc]

/-- Erdos142 differencing: each derivative cube sum of a 1-bounded function is at most p^(s+1). -/
theorem erdos142_deriv_sum_le {p : ℕ} [Fact p.Prime] (s : ℕ) (f : ZMod p → ℝ)
    (hf : ∀ x : ZMod p, |f x| ≤ 1) (t : ZMod p) :
    (∑ x : ZMod p, ∑ h : Fin s → ZMod p, ∏ τ : Fin s → Bool,
        (f (x + ∑ j : Fin s, if τ j then h j else 0) *
          f (x + t + ∑ j : Fin s, if τ j then h j else 0))) ≤ (p : ℝ) ^ (s + 1) := by
  have hprod : ∀ (x : ZMod p) (h : Fin s → ZMod p), (∏ τ : Fin s → Bool,
      (f (x + ∑ j : Fin s, if τ j then h j else 0) *
        f (x + t + ∑ j : Fin s, if τ j then h j else 0))) ≤ 1 := by
    intro x h
    refine (le_abs_self _).trans ?_
    rw [Finset.abs_prod]
    refine Finset.prod_le_one (fun τ _ => abs_nonneg _) (fun τ _ => ?_)
    rw [abs_mul]
    exact mul_le_one₀ (hf _) (abs_nonneg _) (hf _)
  calc _ ≤ ∑ x : ZMod p, ∑ h : Fin s → ZMod p, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun h _ => hprod x h
    _ = (p : ℝ) ^ (s + 1) := by
        simp [Finset.card_univ, ZMod.card, pow_succ, mul_comm]

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2_H1_R2.H1 := by
  intro p s _ f η hf hcube
  classical
  set D : ZMod p → ℝ := fun t => ∑ x : ZMod p, ∑ h : Fin s → ZMod p, ∏ τ : Fin s → Bool,
    (f (x + ∑ j : Fin s, if τ j then h j else 0) *
      f (x + t + ∑ j : Fin s, if τ j then h j else 0)) with hD
  set M : ℝ := (p : ℝ) ^ (s + 1) with hM
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hM0 : 0 < M := pow_pos hp0 _
  have htot : (p : ℝ) * M * η ≤ ∑ t : ZMod p, D t := by
    have hsum : (∑ x : ZMod p, ∑ h : Fin (s + 1) → ZMod p,
        ∏ ω : Fin (s + 1) → Bool, f (x + ∑ j : Fin (s + 1), if ω j then h j else 0)) =
        ∑ t : ZMod p, D t := by
      rw [Finset.sum_congr rfl fun x _ => erdos142_cube_split s f x]
      exact Finset.sum_comm
    have hpow : (p : ℝ) ^ (s + 2) = (p : ℝ) * M := by rw [hM]; ring
    rw [← hsum, ← hpow]
    exact hcube
  refine ⟨Finset.univ.filter (fun t => M * η / 2 ≤ D t), ?_,
    fun t ht => (Finset.mem_filter.mp ht).2⟩
  set T := Finset.univ.filter (fun t => M * η / 2 ≤ D t) with hT
  by_cases hη : η ≤ 0
  · have : (p : ℝ) * η / 2 ≤ 0 := by nlinarith
    exact this.trans (Nat.cast_nonneg _)
  · push Not at hη
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t => M * η / 2 ≤ D t) D
    have hin : ∑ t ∈ T, D t ≤ (T.card : ℝ) * M := by
      calc ∑ t ∈ T, D t ≤ ∑ _t ∈ T, M :=
            Finset.sum_le_sum fun t _ => erdos142_deriv_sum_le s f hf t
        _ = (T.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    have hout : ∑ t ∈ Finset.univ.filter (fun t => ¬ (M * η / 2 ≤ D t)), D t ≤
        (p : ℝ) * (M * η / 2) := by
      calc ∑ t ∈ Finset.univ.filter (fun t => ¬ (M * η / 2 ≤ D t)), D t
          ≤ ∑ _t ∈ Finset.univ.filter (fun t => ¬ (M * η / 2 ≤ D t)), M * η / 2 :=
            Finset.sum_le_sum fun t ht => le_of_lt (not_le.mp (Finset.mem_filter.mp ht).2)
        _ ≤ ∑ _t : ZMod p, M * η / 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ = (p : ℝ) * (M * η / 2) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have key : (p : ℝ) * η / 2 * M ≤ (T.card : ℝ) * M := by nlinarith
    exact le_of_mul_le_mul_right key hM0
-- Re-run after the statement or reduction merged upstream.
