import OMAStatements.S_mo_416532
import Mathlib
open Finset

open OMA.S_mo_416532

theorem mo416532_symm (g : ℤ → ℕ) (hg : ∀ x, g (-x) = g x) : ∀ R : ℕ,
    ∑ x ∈ Icc (-(R : ℤ)) R, g x = g 0 + 2 * ∑ k ∈ Icc 1 R, g k := by
  intro R
  induction R with
  | zero => simp
  | succ R ih =>
    have e : Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ) =
        insert (-((R + 1 : ℕ) : ℤ)) (insert ((R + 1 : ℕ) : ℤ) (Icc (-(R : ℤ)) R)) := by
      ext x; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [e, sum_insert (by simp; omega), sum_insert (by simp), ih,
      sum_Icc_succ_top (by omega), hg]
    ring

theorem mo416532_abs (x : ℤ) (n : ℕ) : x.natAbs ≤ n ↔ (-(n : ℤ) ≤ x ∧ x ≤ n) := by omega

theorem mo416532_floor (a : ℝ) (ha : 0 ≤ a) (x : ℤ) :
    |(x : ℝ)| ≤ a ↔ (-(⌊a⌋₊ : ℤ) ≤ x ∧ x ≤ ⌊a⌋₊) := by
  rw [← mo416532_abs, Nat.le_floor_iff ha, Nat.cast_natAbs, Int.cast_abs]

theorem OMA.solution : type_of% @OMA.S_mo_416532.main := by
  intro r hr
  set R := ⌊r⌋₊ with hR
  let M : ℤ → ℕ := fun x => ⌊Real.sqrt (r ^ 2 - (x : ℝ) ^ 2)⌋₊
  have hmem : ∀ x y : ℤ, (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ r ^ 2 ↔
      (-(R : ℤ) ≤ x ∧ x ≤ R) ∧ (-(M x : ℤ) ≤ y ∧ y ≤ M x) := by
    intro x y
    have hx : (x : ℝ) ^ 2 ≤ r ^ 2 ↔ (-(R : ℤ) ≤ x ∧ x ≤ R) := by
      rw [sq_le_sq, abs_of_nonneg hr, hR]
      exact mo416532_floor r hr x
    constructor
    · intro h
      have h1 : (x : ℝ) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (y : ℝ)]
      refine ⟨hx.mp h1, ?_⟩
      rw [← mo416532_floor _ (Real.sqrt_nonneg _) y, Real.le_sqrt (abs_nonneg _), sq_abs]
      all_goals linarith
    · rintro ⟨h1, h2⟩
      have h1' := hx.mpr h1
      have h0 : 0 ≤ r ^ 2 - (x : ℝ) ^ 2 := by linarith
      rw [← mo416532_floor _ (Real.sqrt_nonneg _) y, Real.le_sqrt (abs_nonneg _), sq_abs] at h2
      all_goals linarith
  let F : Finset (ℤ × ℤ) := (Icc (-(R : ℤ)) R).biUnion
    (fun x => (Icc (-(M x : ℤ)) (M x)).image (fun y => (x, y)))
  have hS : {p : ℤ × ℤ | (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ r ^ 2} = ↑F := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, mem_coe, F, mem_biUnion, mem_image,
      mem_Icc, Prod.mk.injEq, hmem]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨x, h1, y, h2, rfl, rfl⟩
    · rintro ⟨a, h1, b, h2, rfl, rfl⟩; exact ⟨h1, h2⟩
  rw [hS, Set.ncard_coe_finset]
  have hcard : F.card = ∑ x ∈ Icc (-(R : ℤ)) R, (2 * M x + 1) := by
    rw [card_biUnion]
    · refine sum_congr rfl (fun x _ => ?_)
      rw [card_image_of_injective _ (Prod.mk_right_injective x), Int.card_Icc]
      omega
    · intro x _ x' _ hxx'
      simp only [Function.onFun]
      rw [disjoint_left]
      intro p hp hp'
      simp only [mem_image] at hp hp'
      obtain ⟨_, _, rfl⟩ := hp
      obtain ⟨_, _, h⟩ := hp'
      exact hxx' (congrArg Prod.fst h).symm
  have hsymm : ∀ x, 2 * M (-x) + 1 = 2 * M x + 1 := by
    intro x; simp only [M, Int.cast_neg, neg_sq]
  have hM0 : M 0 = R := by
    simp only [M, Int.cast_zero]
    rw [show r ^ 2 - (0 : ℝ) ^ 2 = r ^ 2 by ring, Real.sqrt_sq hr]
  rw [hcard, mo416532_symm (fun x => 2 * M x + 1) hsymm R, hM0]
  have hfl : ∀ k ∈ Icc 1 R, ⌊Real.sqrt (r ^ 2 - (k : ℝ) ^ 2)⌋ = ((M k : ℕ) : ℤ) := by
    intro k _
    simp only [M, Int.cast_natCast]
    exact (Int.natCast_floor_eq_floor (Real.sqrt_nonneg _)).symm
  rw [sum_congr rfl hfl]
  push_cast
  rw [sum_add_distrib, sum_const, Nat.card_Icc, ← mul_sum]
  simp only [nsmul_eq_mul, Nat.add_sub_cancel, mul_one]
  ring
