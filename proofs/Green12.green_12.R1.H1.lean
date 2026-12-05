import OMAReductions.R_Green12_green_12_R1
import Mathlib

-- Step Green12.green_12.R1.H1: hypothesis H1 of reduction Green12.green_12.R1 (strict additive-energy Cauchy-Schwarz)
-- Credit: @ehsanmok

open Finset

theorem OMA.solution : OMA.R_Green12_green_12_R1.H1 := by
  intro G _ _ _ A hA hlt
  have hsum : ∑ z : G, ((A ×ˢ A).filter (fun t => t.1 - t.2 = z)).card = A.card ^ 2 := by
    have h := Finset.card_eq_sum_card_fiberwise (s := A ×ˢ A) (t := (Finset.univ : Finset G))
      (f := fun t => t.1 - t.2) (fun _ _ => Finset.mem_univ _)
    rw [card_product] at h
    rw [sq]; exact h.symm
  have hr0 : ((A ×ˢ A).filter (fun t => t.1 - t.2 = (0 : G))).card = A.card := by
    have h : (A ×ˢ A).filter (fun t => t.1 - t.2 = (0 : G)) = A.diag := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_diag, sub_eq_zero]
      constructor
      · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨hx, rfl⟩
      · rintro ⟨hx, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
    rw [h, Finset.diag_card]
  by_contra hcon'
  have hcon := not_lt.mp hcon'
  set r : G → ℕ := fun z => ((A ×ˢ A).filter (fun t => t.1 - t.2 = z)).card with hr
  set n := Fintype.card G with hn
  set a := A.card with ha
  have hs : ∑ z, (r z : ℤ) = (a : ℤ)^2 := by exact_mod_cast hsum
  have hcz : (n : ℤ) * ∑ z, (r z : ℤ)^2 ≤ (a : ℤ)^4 := by exact_mod_cast hcon
  have key : ∑ z, ((n : ℤ) * r z - (a : ℤ)^2)^2 = n * (n * ∑ z, (r z : ℤ)^2 - (a : ℤ)^4) := by
    have e : ∑ z, ((n : ℤ) * r z - (a : ℤ)^2)^2
        = ∑ z, ((n : ℤ)^2 * (r z : ℤ)^2 - (2 * n * (a : ℤ)^2) * r z + (a : ℤ)^4) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs,
      Finset.sum_const, Finset.card_univ, ← hn]
    simp only [nsmul_eq_mul]
    ring
  have hle : ∑ z, ((n : ℤ) * r z - (a : ℤ)^2)^2 ≤ 0 := by
    rw [key]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    linarith
  have hzero : ∑ z, ((n : ℤ) * r z - (a : ℤ)^2)^2 = 0 :=
    le_antisymm hle (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hzero
  have h0 := hzero 0 (Finset.mem_univ _)
  have h0' : (n : ℤ) * r 0 = (a : ℤ)^2 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
    linarith
  have hr0' : r 0 = a := hr0
  rw [hr0'] at h0'
  have hapos : 0 < a := Finset.card_pos.mpr hA
  have : (n : ℤ) = a := by
    have hap : (0 : ℤ) < a := by exact_mod_cast hapos
    have : ((n : ℤ) - a) * a = 0 := by linarith [h0']
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have : n = a := by exact_mod_cast this
  omega
