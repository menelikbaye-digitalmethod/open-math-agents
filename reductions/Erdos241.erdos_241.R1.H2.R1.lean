import OMAReductions.R_Erdos241_erdos_241_R1
import Mathlib

/-! A short interval permits at most three times its width plus one triple sums. -/
namespace OMA.R_Erdos241_erdos_241_R1_H2_R1
open Finset Filter Asymptotics

def H1 : Prop :=
  ∀ (A : Finset ℕ) (L d : ℕ), A ⊆ Icc L (L + d) →
    (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) →
    A.card ^ 3 ≤ 18 * d + 6

def H2 : Prop :=
  ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ (∀ N, 0 ≤ ε N) ∧
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N →
      (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
        (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) →
      (¬ ∃ L : ℕ, A ⊆ Icc L (L + N / 32)) →
      (A.card : ℝ) ≤ (1 + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3)

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_R1.H2 := by
  classical
  rintro count ⟨ε, ho, hpos, wide⟩
  refine ⟨ε, ho, ?_⟩
  filter_upwards [wide, eventually_ge_atTop 32] with N hw hN
  let T : ℝ := (1 + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3)
  have hp : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hT : 0 ≤ T := mul_nonneg (by linarith [hpos N]) hp
  have bound : Erdos241.f N 3 ≤ ⌊T⌋₊ := by
    unfold Erdos241.f
    apply Finset.sup_le
    intro A hA
    obtain ⟨hsub, hB⟩ := Finset.mem_filter.mp hA
    apply Nat.le_floor
    by_cases hs : ∃ L : ℕ, A ⊆ Icc L (L + N / 32)
    · obtain ⟨L, hL⟩ := hs
      have hc : A.card ^ 3 ≤ N := (count A L (N / 32) hL hB).trans (by omega)
      have hc' : (A.card : ℝ) ^ 3 ≤ (N : ℝ) := by exact_mod_cast hc
      have hr : (A.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [one_div]
        apply (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (by norm_num : (0 : ℝ) < 3)).2
        simpa only [Real.rpow_ofNat] using hc'
      exact hr.trans (by dsimp [T]; nlinarith [mul_nonneg (hpos N) hp])
    · exact hw A (Finset.mem_powerset.mp hsub) hB hs
  calc
    (Erdos241.f N 3 : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast bound
    _ ≤ T := Nat.floor_le hT

end OMA.R_Erdos241_erdos_241_R1_H2_R1

