import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @overhex
open Finset


private theorem slice_nat {m N : ℕ} (A : Finset (Fin (m+1) → ℕ)) (hN : 2 ≤ N)
    (hbox : ∀ x ∈ A, ∀ j, x j < N) (hA : 0 < A.card) :
    ∃ s : ℕ, ∃ B : Finset (Fin m → ℕ), 0 < B.card ∧
      (∀ y ∈ B, ∀ j, y j < N) ∧
      (∀ y ∈ B, ∃ a : ℕ, Fin.cons a y ∈ A ∧ a + ∑ j, y j = s) ∧
      A.card ≤ ((m+1)*N) * B.card := by
  classical
  let key : (Fin (m+1) → ℕ) → ℕ := fun x => ∑ j, x j
  let F := fun s => A.filter fun x => key x = s
  let R := range ((m+1)*N)
  have hR : R.Nonempty := ⟨0, mem_range.mpr (Nat.mul_pos (Nat.succ_pos _) (by omega))⟩
  have hmaps : (A : Set (Fin (m+1) → ℕ)).MapsTo key R := by
    intro x hx
    apply mem_range.mpr
    calc
      ∑ j, x j < ∑ _j : Fin (m+1), N := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => hbox x hx j)
      _ = _ := by simp
  obtain ⟨s, _, hs⟩ := R.exists_max_image (fun s => (F s).card) hR
  have hlarge : A.card ≤ ((m+1)*N) * (F s).card := calc
    A.card = ∑ t ∈ R, (F t).card := card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _t ∈ R, (F s).card := sum_le_sum hs
    _ = _ := by simp [R]
  let B := (F s).image (fun x => Fin.tail x)
  have hcard : B.card = (F s).card := by
    apply card_image_of_injOn
    intro x hx y hy he
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    change Fin.tail x = Fin.tail y at he
    have hsum (z : Fin (m+1) → ℕ) : key z = z 0 + ∑ j, Fin.tail z j := Fin.sum_univ_succ z
    rw [hsum, he] at hx'
    rw [hsum] at hy'
    have hzero : x 0 = y 0 := by omega
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, hzero, he]
  rw [← hcard] at hlarge
  refine ⟨s, B, ?_, ?_, ?_, hlarge⟩
  · by_cases hz : B.card = 0
    · rw [hz, Nat.mul_zero] at hlarge
      omega
    · omega
  · intro y hy j
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hbox x (mem_filter.mp hx).1 j.succ
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hxA,hxs⟩ := mem_filter.mp hx
    refine ⟨x 0, by rwa [Fin.cons_self_tail], ?_⟩
    exact (Fin.sum_univ_succ x).symm.trans hxs

private theorem slice_log {m N a b : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b)
    (hc : a ≤ ((m + 1) * N) * b) :
    Real.log ((N : ℝ)^m / b) ≤ Real.log ((N : ℝ)^(m+1) / a) + Real.log (m+1 : ℝ) := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hapos : 0 < (a : ℝ) := by exact_mod_cast ha
  have hbpos : 0 < (b : ℝ) := by exact_mod_cast hb
  have hcast : (a : ℝ) ≤ ((m : ℝ) + 1) * N * b := by exact_mod_cast hc
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hbpos hapos, pow_succ]
  calc
    (N : ℝ)^m * a ≤ (N : ℝ)^m * (((m : ℝ) + 1) * N * b) :=
      mul_le_mul_of_nonneg_left hcast (by positivity)
    _ = _ := by ring

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R2_H1_R1_H1_R1.H1 := by
  intro m N A hN hbox hA
  obtain ⟨s, B, hB, hcoords, hlift, hcard⟩ := slice_nat A hN hbox hA
  exact ⟨s, B, hB, hcoords, hlift, slice_log hN hA hB hcard⟩
