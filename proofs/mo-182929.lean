import OMAStatements.S_mo_182929
import Mathlib

namespace MO182929

open OMA.S_mo_182929

variable {m : ℕ}

lemma q_nonneg {x : ℝ × EuclideanSpace ℝ (Fin m)} (hx : x ∈ K m) : 0 ≤ q x := by
  have h0 : 0 ≤ ‖x.2‖ := norm_nonneg _
  have h1 : ‖x.2‖ ≤ x.1 := hx
  unfold q; nlinarith

lemma add_mem {x y : ℝ × EuclideanSpace ℝ (Fin m)} (hx : x ∈ K m) (hy : y ∈ K m) :
    x + y ∈ K m := by
  have h1 : ‖x.2‖ ≤ x.1 := hx
  have h2 : ‖y.2‖ ≤ y.1 := hy
  show ‖(x + y).2‖ ≤ (x + y).1
  simp only [Prod.snd_add, Prod.fst_add]
  exact (norm_add_le _ _).trans (by linarith)

lemma q_add (x y : ℝ × EuclideanSpace ℝ (Fin m)) :
    q (x + y) = q x + q y + 2 * (x.1 * y.1 - inner ℝ x.2 y.2) := by
  unfold q
  simp only [Prod.fst_add, Prod.snd_add]
  rw [norm_add_sq_real]; ring

/-- Reverse triangle inequality for the Lorentz form on the future cone. -/
lemma rev {x y : ℝ × EuclideanSpace ℝ (Fin m)} (hx : x ∈ K m) (hy : y ∈ K m) :
    Real.sqrt (q x) + Real.sqrt (q y) ≤ Real.sqrt (q (x + y)) := by
  have h1 : ‖x.2‖ ≤ x.1 := hx
  have h2 : ‖y.2‖ ≤ y.1 := hy
  have a0 : 0 ≤ ‖x.2‖ := norm_nonneg _
  have b0 : 0 ≤ ‖y.2‖ := norm_nonneg _
  have hin : inner ℝ x.2 y.2 ≤ ‖x.2‖ * ‖y.2‖ := real_inner_le_norm _ _
  have qx := q_nonneg hx
  have qy := q_nonneg hy
  have qxy := q_nonneg (add_mem hx hy)
  -- √(qx qy) ≤ x.1 y.1 - ‖v‖‖w‖
  have hprod : Real.sqrt (q x) * Real.sqrt (q y) ≤ x.1 * y.1 - ‖x.2‖ * ‖y.2‖ := by
    rw [← Real.sqrt_mul qx]
    apply Real.sqrt_le_iff.mpr
    constructor
    · nlinarith [mul_le_mul h1 h2 b0 (a0.trans h1)]
    · unfold q; nlinarith [sq_nonneg (x.1 * ‖y.2‖ - y.1 * ‖x.2‖)]
  apply Real.le_sqrt_of_sq_le
  rw [q_add, add_sq, Real.sq_sqrt qx, Real.sq_sqrt qy]
  nlinarith

theorem solution : type_of% @OMA.S_mo_182929.main := by
  intro m x y z hx hy hz
  have hxy := add_mem hx hy
  have hyz := add_mem hy hz
  have hzx := add_mem hz hx
  set a := Real.sqrt (q x) with ha
  set b := Real.sqrt (q y) with hb
  set c := Real.sqrt (q z) with hc
  set d := Real.sqrt (q (x + y + z)) with hd
  set e := Real.sqrt (q (x + y)) with he
  set f := Real.sqrt (q (y + z)) with hf
  set g := Real.sqrt (q (z + x)) with hg
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have b0 : 0 ≤ b := Real.sqrt_nonneg _
  have c0 : 0 ≤ c := Real.sqrt_nonneg _
  have d0 : 0 ≤ d := Real.sqrt_nonneg _
  have e0 : 0 ≤ e := Real.sqrt_nonneg _
  have f0 : 0 ≤ f := Real.sqrt_nonneg _
  have g0 : 0 ≤ g := Real.sqrt_nonneg _
  have r1 : a + b ≤ e := rev hx hy
  have r2 : b + c ≤ f := rev hy hz
  have r3 : c + a ≤ g := rev hz hx
  have r4 : e + c ≤ d := rev hxy hz
  have r5 : a + f ≤ d := by
    have := rev hx hyz; rwa [← add_assoc] at this
  have r6 : g + b ≤ d := by
    have := rev hzx hy
    rwa [show z + x + y = x + y + z by abel] at this
  -- the quadratic identity
  have hid : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = e ^ 2 + f ^ 2 + g ^ 2 := by
    rw [ha, hb, hc, hd, he, hf, hg, Real.sq_sqrt (q_nonneg hx), Real.sq_sqrt (q_nonneg hy),
      Real.sq_sqrt (q_nonneg hz), Real.sq_sqrt (q_nonneg (add_mem hxy hz)),
      Real.sq_sqrt (q_nonneg hxy), Real.sq_sqrt (q_nonneg hyz), Real.sq_sqrt (q_nonneg hzx)]
    rw [q_add (x + y) z, q_add x y, q_add y z, q_add z x]
    simp only [Prod.fst_add, Prod.snd_add, inner_add_left, real_inner_comm z.2 x.2,
      real_inner_comm z.2 y.2, real_inner_comm y.2 x.2]
    ring
  have key : (a + b + c + d - e - f - g) * (a + b + c + d) =
      (a + b - e) * (c + d - e) + (b + c - f) * (a + d - f) + (c + a - g) * (b + d - g) := by
    nlinarith [hid]
  have t1 : (a + b - e) * (c + d - e) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have t2 : (b + c - f) * (a + d - f) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have t3 : (c + a - g) * (b + d - g) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  show e + f + g ≥ a + b + c + d
  by_contra hcon
  push Not at hcon
  have hS : 0 < a + b + c + d := by linarith
  have : 0 < (a + b + c + d - e - f - g) * (a + b + c + d) := mul_pos (by linarith) hS
  linarith

end MO182929

theorem OMA.solution : type_of% @OMA.S_mo_182929.main := MO182929.solution
