import OMAStatements.S_mo_198141
import Mathlib

open OMA.S_mo_198141
open Polynomial

section Helpers

private lemma block_mul_sub_one (q : ℂ[X]) (m : ℕ) :
    block q m * (q - 1) = q ^ m - 1 := by
  simp [block, geom_sum_mul]

private lemma X_sub_one_ne_zero : (X : ℂ[X]) - 1 ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp at this

private lemma block_X_mul_block_pow (s k : ℕ) :
    block (X ^ s) k * block X s = block X (s * k) := by
  apply mul_right_cancel₀ X_sub_one_ne_zero
  rw [mul_assoc, block_mul_sub_one, block_mul_sub_one, block_mul_sub_one, ← pow_mul]

private lemma block_X_ne_zero {s : ℕ} (hs : 0 < s) : block X s ≠ 0 := by
  intro h
  have h1 := congrArg (Polynomial.eval 1) h
  simp [block] at h1
  omega

private lemma X_pow_sub_one_ne_zero {m : ℕ} (hm : 0 < m) : (X : ℂ[X]) ^ m - 1 ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  simp [zero_pow hm.ne'] at h0

private lemma natDegree_X_pow_sub_one {m : ℕ} (hm : 0 < m) :
    ((X : ℂ[X]) ^ m - 1).natDegree = m := by
  have hlt : (1 : ℂ[X]).natDegree < ((X : ℂ[X]) ^ m).natDegree := by
    simp [hm]
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt]
  simp

private lemma part1 :
    ∀ s N : ℕ, 0 < s → s ≤ N → ∀ W : ℂ[X],
      W * block X s = C ((s : ℂ) / N) * block X N ↔
        s ∣ N ∧ W = C ((s : ℂ) / N) * block (X ^ s) (N / s) := by
  intro s N hs hle W
  constructor
  · intro h
    have hN : 0 < N := lt_of_lt_of_le hs hle
    have hc : ((s : ℂ) / (N : ℂ)) ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr hs.ne') (Nat.cast_ne_zero.mpr hN.ne')
    have h1 : W * (X ^ s - 1) = C ((s : ℂ) / N) * (X ^ N - 1) := by
      calc
        W * (X ^ s - 1) = W * (block X s * (X - 1)) := by rw [block_mul_sub_one]
        _ = (W * block X s) * (X - 1) := by rw [mul_assoc]
        _ = (C ((s : ℂ) / N) * block X N) * (X - 1) := by rw [h]
        _ = C ((s : ℂ) / N) * (block X N * (X - 1)) := by rw [mul_assoc]
        _ = C ((s : ℂ) / N) * (X ^ N - 1) := by rw [block_mul_sub_one]
    have hdvd_poly : (X : ℂ[X]) ^ s - 1 ∣ X ^ N - 1 := by
      refine ⟨C (((s : ℂ) / N)⁻¹) * W, ?_⟩
      have hC : C (((s : ℂ) / N)⁻¹) * C ((s : ℂ) / N) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hc, map_one]
      calc
        (X : ℂ[X]) ^ N - 1
            = C (((s : ℂ) / N)⁻¹) * (C ((s : ℂ) / N) * (X ^ N - 1)) := by
          rw [← mul_assoc, hC, one_mul]
        _ = C (((s : ℂ) / N)⁻¹) * (W * (X ^ s - 1)) := by rw [← h1]
        _ = (X ^ s - 1) * (C (((s : ℂ) / N)⁻¹) * W) := by ring
    let q := N / s
    let r := N % s
    have hN_eq : N = s * q + r := (Nat.div_add_mod N s).symm
    have hr_lt : r < s := Nat.mod_lt N hs
    have hdvd_sq : (X : ℂ[X]) ^ s - 1 ∣ X ^ (s * q) - 1 :=
      ⟨block (X ^ s) q, by rw [mul_comm (X ^ s - 1), block_mul_sub_one, ← pow_mul]⟩
    have hrem : (X : ℂ[X]) ^ r - 1 = (X ^ N - 1) - X ^ r * (X ^ (s * q) - 1) := by
      have hpow : (X : ℂ[X]) ^ N = X ^ r * X ^ (s * q) := by
        rw [hN_eq, add_comm, pow_add]
      rw [hpow]
      ring
    have hdvd_r : (X : ℂ[X]) ^ s - 1 ∣ X ^ r - 1 := by
      rw [hrem]
      exact dvd_sub hdvd_poly (dvd_mul_of_dvd_right hdvd_sq _)
    have hr0 : r = 0 := by
      by_contra hr_ne
      have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_ne
      have hdeg := Polynomial.natDegree_le_of_dvd hdvd_r (X_pow_sub_one_ne_zero hr_pos)
      rw [natDegree_X_pow_sub_one hs, natDegree_X_pow_sub_one hr_pos] at hdeg
      omega
    have hdvd : s ∣ N := Nat.dvd_of_mod_eq_zero hr0
    refine ⟨hdvd, ?_⟩
    apply mul_right_cancel₀ (block_X_ne_zero hs)
    rw [h, mul_assoc, block_X_mul_block_pow, Nat.mul_div_cancel' hdvd]
  · rintro ⟨hdvd, rfl⟩
    rw [mul_assoc, block_X_mul_block_pow, Nat.mul_div_cancel' hdvd]

private lemma part2 : exactFair := by
  let w : Finset (Fin 3) → ℝ := fun S => if S = {0} ∨ S = {1, 2} then 1 / 2 else 0
  have hne : ({0} : Finset (Fin 3)) ≠ {1, 2} := by decide
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro S
    dsimp [w]
    split_ifs <;> norm_num
  · have hsum : (∑ S : Finset (Fin 3), w S) = w {0} + w {1, 2} := by
      rw [← Finset.sum_pair hne]
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro S _ hS
      dsimp [w]
      rw [if_neg]
      simpa [Finset.mem_insert, Finset.mem_singleton] using hS
    rw [hsum]
    dsimp [w]
    norm_num
  · intro S hS
    dsimp [w] at hS
    split_ifs at hS with h
    · rcases h with rfl | rfl <;> simp [sizes]
    · linarith
  · intro i
    let f : Finset (Fin 3) → ℝ := fun S => if i ∈ S then w S else 0
    have hsum_i : (∑ S : Finset (Fin 3), f S) = f {0} + f {1, 2} := by
      rw [← Finset.sum_pair hne]
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro S _ hS
      have hw0 : w S = 0 := by
        dsimp [w]
        rw [if_neg]
        simpa [Finset.mem_insert, Finset.mem_singleton] using hS
      simp [f, hw0]
    change (∑ S : Finset (Fin 3), f S) = 1 / 2
    rw [hsum_i]
    fin_cases i <;> simp [f, w]

private lemma part3 : ¬ fairOrder := by
  rintro ⟨w, _, _, hfair⟩
  have h00 := hfair 0 0
  have h01 := hfair 0 1
  have h02 := hfair 0 2
  have h03 := hfair 0 3
  have h20 := hfair 2 0
  have h22 := hfair 2 2
  simp [Fin.sum_univ_six, starts, sizes] at h00 h01 h02 h03 h20 h22
  linarith

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_198141.main :=
  ⟨part1, part2, part3⟩
