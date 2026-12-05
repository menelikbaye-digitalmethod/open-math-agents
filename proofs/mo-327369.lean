import OMAStatements.S_mo_327369
import Mathlib

open OMA.S_mo_327369

private theorem coord (x t y : ℝ) : x - Real.sinh (y + t) = 0 ↔ Real.arsinh x - t = y := by
  constructor
  · intro h
    rw [sub_eq_zero.mp h, Real.arsinh_sinh]; ring
  · intro h
    have he : Real.arsinh x = y + t := by linarith
    rw [← he, Real.sinh_arsinh, sub_self]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327369.main) := by
  intro h
  let u : V 1 → V 1 → ℝ := fun y t => Real.sinh (y 0 + t 0)
  let f : ℝ → V 1 → V 1 → ℝ := fun x t y => x - u y t
  have hd (x : ℝ) (t y : V 1) : deriv (fun w => f w t y) x ≠ 0 := by
    simp [f]
  have hh := h 1 0 0 (fun x t => Real.arsinh x - t 0) (fun y => y 0) (fun z => z 0)
    f f (fun y z => y 0 - z 0) u u (fun x t y => coord x (t 0) (y 0))
    (fun x t z => coord x (t 0) (z 0)) (fun _ _ => sub_eq_zero) hd hd
    (fun _ _ _ => sub_eq_zero) (fun _ _ _ => sub_eq_zero)
  obtain ⟨a, b, s, r, ha, hu, -⟩ := hh.mp (by
    intro t y z
    simp [u, sub_eq_zero, Real.sinh_injective.eq_iff])
  let c : ℝ → V 1 := fun v _ => v
  have e (y t : ℝ) : Real.sinh (y+t) = a (c t) * s (c y) + b (c t) := hu (c y) (c t)
  have e0 := e 0 0
  have ep := e 1 0
  have em := e (-1) 0
  simp only [add_zero, Real.sinh_zero, Real.sinh_neg] at e0 ep em
  have hz : a (c 0) * (s (c 1) + s (c (-1)) - 2*s (c 0)) = 0 := by
    linear_combination 2*e0 - ep - em
  have hz' := (mul_eq_zero.mp hz).resolve_left (ha _)
  have h0 := e 0 1
  have hp := e 1 1
  have hm := e (-1) 1
  simp only [zero_add, neg_add_cancel, Real.sinh_zero] at h0 hm
  rw [Real.sinh_add] at hp
  have hbad : Real.sinh 1 * (Real.cosh 1 - 1) = 0 := by
    linear_combination (hp + hm - 2*h0 + a (c 1)*hz') / 2
  exact (mul_ne_zero (ne_of_gt (Real.sinh_pos_iff.mpr (by norm_num)))
    (ne_of_gt (sub_pos.mpr (Real.one_lt_cosh.mpr (by norm_num))))) hbad
