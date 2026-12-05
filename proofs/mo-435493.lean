import OMAStatements.S_mo_435493
import Mathlib

noncomputable def OMA.t : ℝ := (1 + Real.sqrt 5) / 2

theorem OMA.t_sq : OMA.t ^ 2 = OMA.t + 1 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  unfold OMA.t
  linear_combination (1/4 : ℝ) * h

theorem OMA.t_lo : (1.618 : ℝ) < OMA.t := by
  have h : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold OMA.t; linarith

theorem OMA.t_hi : OMA.t < (1.6181 : ℝ) := by
  have h : Real.sqrt 5 < (2.2362 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold OMA.t; linarith

theorem OMA.sub2 (a b c d e f : ℝ) :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) - !₂[d, e, f] = !₂[a - d, b - e, c - f] := by
  ext i; fin_cases i <;> simp

theorem OMA.smul2 (r a b c : ℝ) :
    r • (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) = !₂[r * a, r * b, r * c] := by
  ext i; fin_cases i <;> simp

theorem OMA.nsq (a b c : ℝ) : ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a^2 + b^2 + c^2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

theorem OMA.inn (a b c d e f : ℝ) :
    inner ℝ (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) (!₂[d, e, f]) = a * d + b * e + c * f := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring

theorem OMA.eq2 {a b c d e f : ℝ} (h1 : a = d) (h2 : b = e) (h3 : c = f) :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) = !₂[d, e, f] := by
  subst h1 h2 h3; rfl

theorem OMA.inj2 {a b c d e f : ℝ} (h : (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) = !₂[d, e, f]) :
    a = d ∧ b = e ∧ c = f := by
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp at h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem OMA.norm2 (a b c : ℝ) :
    ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt (a^2 + b^2 + c^2) := by
  rw [← OMA.nsq, Real.sqrt_sq (norm_nonneg _)]

noncomputable def OMA.X : Fin 10 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, -OMA.t, 0], !₂[OMA.t, 0, 1], !₂[0, 1, -OMA.t], !₂[-1, OMA.t, 0], !₂[-1, -OMA.t, 0],
    !₂[0, -1, OMA.t], !₂[OMA.t, 0, -1], !₂[1, OMA.t, 0], !₂[-OMA.t, 0, -1], !₂[-OMA.t, 0, 1]]

def OMA.sg : Equiv.Perm (Fin 10) := Equiv.swap 1 5 * Equiv.swap 2 8 * Equiv.swap 4 6 * Equiv.swap 7 9

theorem OMA.hX0 : OMA.X 0 = !₂[1, -OMA.t, 0] := rfl
theorem OMA.hX1 : OMA.X 1 = !₂[OMA.t, 0, 1] := rfl
theorem OMA.hX2 : OMA.X 2 = !₂[0, 1, -OMA.t] := rfl
theorem OMA.hX3 : OMA.X 3 = !₂[-1, OMA.t, 0] := rfl
theorem OMA.hX4 : OMA.X 4 = !₂[-1, -OMA.t, 0] := rfl
theorem OMA.hX5 : OMA.X 5 = !₂[0, -1, OMA.t] := rfl
theorem OMA.hX6 : OMA.X 6 = !₂[OMA.t, 0, -1] := rfl
theorem OMA.hX7 : OMA.X 7 = !₂[1, OMA.t, 0] := rfl
theorem OMA.hX8 : OMA.X 8 = !₂[-OMA.t, 0, -1] := rfl
theorem OMA.hX9 : OMA.X 9 = !₂[-OMA.t, 0, 1] := rfl

theorem OMA.vel {k : ℕ} (Z : Fin k → EuclideanSpace ℝ (Fin 3)) (j : Fin k) (c : ℝ) (hc : 0 < c)
    (hn : ‖Z (OMA.S_mo_435493.next j) - Z j‖ ^ 2 * c ^ 2 = 1) :
    OMA.S_mo_435493.velocity Z j = c • (Z (OMA.S_mo_435493.next j) - Z j) := by
  unfold OMA.S_mo_435493.velocity
  congr 1
  have h0 : 0 ≤ ‖Z (OMA.S_mo_435493.next j) - Z j‖ * c := mul_nonneg (norm_nonneg _) hc.le
  have h1 : (‖Z (OMA.S_mo_435493.next j) - Z j‖ * c) ^ 2 = 1 := by rw [mul_pow]; exact hn
  have h2 : ‖Z (OMA.S_mo_435493.next j) - Z j‖ * c = 1 := by
    rwa [pow_eq_one_iff_of_nonneg h0 two_ne_zero] at h1
  exact inv_eq_of_mul_eq_one_right h2

theorem OMA.seg (Z : Fin 10 → EuclideanSpace ℝ (Fin 3)) (hZ : Function.Injective Z) (R : ℝ)
    (hR : ∀ m, ‖Z m‖ = R) :
    ∀ j m : Fin 10, Z m ∉ openSegment ℝ (Z j) (Z (OMA.S_mo_435493.next j)) := by
  have hj : ∀ j : Fin 10, j ≠ OMA.S_mo_435493.next j := by decide
  intro j m hm
  obtain ⟨a, b, ha, hb, hab, h⟩ := hm
  have hne : Z j ≠ Z (OMA.S_mo_435493.next j) := fun h' => hj j (hZ h')
  have := norm_combo_lt_of_ne (le_of_eq (hR j)) (le_of_eq (hR (OMA.S_mo_435493.next j))) hne ha hb hab
  rw [h, hR m] at this
  exact lt_irrefl _ this

theorem OMA.vX0 : OMA.S_mo_435493.velocity OMA.X 0 = !₂[(-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t, (1/2 : ℝ)] := by
  have hn : OMA.S_mo_435493.next (0 : Fin 10) = 1 := by decide
  rw [OMA.vel OMA.X 0 (1/2 : ℝ) (by norm_num) (by rw [hn, OMA.hX1, OMA.hX0, OMA.sub2, OMA.nsq]; linear_combination ((1/2 : ℝ)) * OMA.t_sq)]
  rw [hn, OMA.hX1, OMA.hX0, OMA.sub2, OMA.smul2]
  refine OMA.eq2 ?_ ?_ ?_
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq

theorem OMA.vX1 : OMA.S_mo_435493.velocity OMA.X 1 = !₂[(-1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (-1/2 : ℝ) * OMA.t] := by
  have hn : OMA.S_mo_435493.next (1 : Fin 10) = 2 := by decide
  rw [OMA.vel OMA.X 1 ((OMA.t - 1)/2) (by linarith [OMA.t_lo]) (by rw [hn, OMA.hX2, OMA.hX1, OMA.sub2, OMA.nsq]; linear_combination ((1/2 : ℝ) + (1/2 : ℝ) * OMA.t ^ 2) * OMA.t_sq)]
  rw [hn, OMA.hX2, OMA.hX1, OMA.sub2, OMA.smul2]
  refine OMA.eq2 ?_ ?_ ?_
  · linear_combination ((-1/2 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((-1/2 : ℝ)) * OMA.t_sq

theorem OMA.vX2 : OMA.S_mo_435493.velocity OMA.X 2 = !₂[(-1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t] := by
  have hn : OMA.S_mo_435493.next (2 : Fin 10) = 3 := by decide
  rw [OMA.vel OMA.X 2 (1/2 : ℝ) (by norm_num) (by rw [hn, OMA.hX3, OMA.hX2, OMA.sub2, OMA.nsq]; linear_combination ((1/2 : ℝ)) * OMA.t_sq)]
  rw [hn, OMA.hX3, OMA.hX2, OMA.sub2, OMA.smul2]
  refine OMA.eq2 ?_ ?_ ?_
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq

theorem OMA.vX3 : OMA.S_mo_435493.velocity OMA.X 3 = !₂[(0 : ℝ), (-1 : ℝ), (0 : ℝ)] := by
  have hn : OMA.S_mo_435493.next (3 : Fin 10) = 4 := by decide
  rw [OMA.vel OMA.X 3 ((OMA.t - 1)/2) (by linarith [OMA.t_lo]) (by rw [hn, OMA.hX4, OMA.hX3, OMA.sub2, OMA.nsq]; linear_combination ((1 : ℝ) + (-1 : ℝ) * OMA.t + (1 : ℝ) * OMA.t ^ 2) * OMA.t_sq)]
  rw [hn, OMA.hX4, OMA.hX3, OMA.sub2, OMA.smul2]
  refine OMA.eq2 ?_ ?_ ?_
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((-1 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq

theorem OMA.vX4 : OMA.S_mo_435493.velocity OMA.X 4 = !₂[(1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t] := by
  have hn : OMA.S_mo_435493.next (4 : Fin 10) = 5 := by decide
  rw [OMA.vel OMA.X 4 (1/2 : ℝ) (by norm_num) (by rw [hn, OMA.hX5, OMA.hX4, OMA.sub2, OMA.nsq]; linear_combination ((1/2 : ℝ)) * OMA.t_sq)]
  rw [hn, OMA.hX5, OMA.hX4, OMA.sub2, OMA.smul2]
  refine OMA.eq2 ?_ ?_ ?_
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq

theorem OMA.vX5 : OMA.S_mo_435493.velocity OMA.X 5 = !₂[(1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (-1/2 : ℝ) * OMA.t] := by
  have hn : OMA.S_mo_435493.next (5 : Fin 10) = 6 := by decide
  rw [OMA.vel OMA.X 5 ((OMA.t - 1)/2) (by linarith [OMA.t_lo]) (by rw [hn, OMA.hX6, OMA.hX5, OMA.sub2, OMA.nsq]; linear_combination ((1/2 : ℝ) + (1/2 : ℝ) * OMA.t ^ 2) * OMA.t_sq)]
  rw [hn, OMA.hX6, OMA.hX5, OMA.sub2, OMA.smul2]
  refine OMA.eq2 ?_ ?_ ?_
  · linear_combination ((1/2 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((-1/2 : ℝ)) * OMA.t_sq

theorem OMA.vX6 : OMA.S_mo_435493.velocity OMA.X 6 = !₂[(1/2 : ℝ) + (-1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t, (1/2 : ℝ)] := by
  have hn : OMA.S_mo_435493.next (6 : Fin 10) = 7 := by decide
  rw [OMA.vel OMA.X 6 (1/2 : ℝ) (by norm_num) (by rw [hn, OMA.hX7, OMA.hX6, OMA.sub2, OMA.nsq]; linear_combination ((1/2 : ℝ)) * OMA.t_sq)]
  rw [hn, OMA.hX7, OMA.hX6, OMA.sub2, OMA.smul2]
  refine OMA.eq2 ?_ ?_ ?_
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq

theorem OMA.vX7 : OMA.S_mo_435493.velocity OMA.X 7 = !₂[(-1/2 : ℝ) * OMA.t, (-1/2 : ℝ), (1/2 : ℝ) + (-1/2 : ℝ) * OMA.t] := by
  have hn : OMA.S_mo_435493.next (7 : Fin 10) = 8 := by decide
  rw [OMA.vel OMA.X 7 ((OMA.t - 1)/2) (by linarith [OMA.t_lo]) (by rw [hn, OMA.hX8, OMA.hX7, OMA.sub2, OMA.nsq]; linear_combination ((1/2 : ℝ) + (1/2 : ℝ) * OMA.t ^ 2) * OMA.t_sq)]
  rw [hn, OMA.hX8, OMA.hX7, OMA.sub2, OMA.smul2]
  refine OMA.eq2 ?_ ?_ ?_
  · linear_combination ((-1/2 : ℝ)) * OMA.t_sq
  · linear_combination ((-1/2 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq

theorem OMA.vX8 : OMA.S_mo_435493.velocity OMA.X 8 = !₂[(0 : ℝ), (0 : ℝ), (1 : ℝ)] := by
  have hn : OMA.S_mo_435493.next (8 : Fin 10) = 9 := by decide
  rw [OMA.vel OMA.X 8 (1/2 : ℝ) (by norm_num) (by rw [hn, OMA.hX9, OMA.hX8, OMA.sub2, OMA.nsq]; linear_combination ((0 : ℝ)) * OMA.t_sq)]
  rw [hn, OMA.hX9, OMA.hX8, OMA.sub2, OMA.smul2]
  refine OMA.eq2 ?_ ?_ ?_
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq

theorem OMA.vX9 : OMA.S_mo_435493.velocity OMA.X 9 = !₂[(1/2 : ℝ) * OMA.t, (-1/2 : ℝ), (1/2 : ℝ) + (-1/2 : ℝ) * OMA.t] := by
  have hn : OMA.S_mo_435493.next (9 : Fin 10) = 0 := by decide
  rw [OMA.vel OMA.X 9 ((OMA.t - 1)/2) (by linarith [OMA.t_lo]) (by rw [hn, OMA.hX0, OMA.hX9, OMA.sub2, OMA.nsq]; linear_combination ((1/2 : ℝ) + (1/2 : ℝ) * OMA.t ^ 2) * OMA.t_sq)]
  rw [hn, OMA.hX0, OMA.hX9, OMA.sub2, OMA.smul2]
  refine OMA.eq2 ?_ ?_ ?_
  · linear_combination ((1/2 : ℝ)) * OMA.t_sq
  · linear_combination ((-1/2 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq

theorem OMA.vY0 : OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) 0 = !₂[(-1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t] := by
  have hn : OMA.S_mo_435493.next (0 : Fin 10) = 1 := by decide
  have h1 : OMA.sg 1 = 5 := by decide
  have h2 : OMA.sg 0 = 0 := by decide
  rw [OMA.vel (OMA.X ∘ OMA.sg) 0 (1/2 : ℝ) (by norm_num) (by simp only [Function.comp_apply]; rw [hn, h1, h2, OMA.hX5, OMA.hX0, OMA.sub2, OMA.nsq]; linear_combination ((1/2 : ℝ)) * OMA.t_sq)]
  simp only [Function.comp_apply]; rw [hn, h1, h2, OMA.hX5, OMA.hX0, OMA.sub2, OMA.smul2]
  refine OMA.eq2 ?_ ?_ ?_
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq

theorem OMA.vY1 : OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) 1 = !₂[(-1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (-1/2 : ℝ) * OMA.t] := by
  have hn : OMA.S_mo_435493.next (1 : Fin 10) = 2 := by decide
  have h1 : OMA.sg 2 = 8 := by decide
  have h2 : OMA.sg 1 = 5 := by decide
  rw [OMA.vel (OMA.X ∘ OMA.sg) 1 ((OMA.t - 1)/2) (by linarith [OMA.t_lo]) (by simp only [Function.comp_apply]; rw [hn, h1, h2, OMA.hX8, OMA.hX5, OMA.sub2, OMA.nsq]; linear_combination ((1/2 : ℝ) + (1/2 : ℝ) * OMA.t ^ 2) * OMA.t_sq)]
  simp only [Function.comp_apply]; rw [hn, h1, h2, OMA.hX8, OMA.hX5, OMA.sub2, OMA.smul2]
  refine OMA.eq2 ?_ ?_ ?_
  · linear_combination ((-1/2 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((-1/2 : ℝ)) * OMA.t_sq

theorem OMA.vY2 : OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) 2 = !₂[(-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t, (1/2 : ℝ)] := by
  have hn : OMA.S_mo_435493.next (2 : Fin 10) = 3 := by decide
  have h1 : OMA.sg 3 = 3 := by decide
  have h2 : OMA.sg 2 = 8 := by decide
  rw [OMA.vel (OMA.X ∘ OMA.sg) 2 (1/2 : ℝ) (by norm_num) (by simp only [Function.comp_apply]; rw [hn, h1, h2, OMA.hX3, OMA.hX8, OMA.sub2, OMA.nsq]; linear_combination ((1/2 : ℝ)) * OMA.t_sq)]
  simp only [Function.comp_apply]; rw [hn, h1, h2, OMA.hX3, OMA.hX8, OMA.sub2, OMA.smul2]
  refine OMA.eq2 ?_ ?_ ?_
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq

theorem OMA.vY3 : OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) 3 = !₂[(1/2 : ℝ) * OMA.t, (-1/2 : ℝ), (1/2 : ℝ) + (-1/2 : ℝ) * OMA.t] := by
  have hn : OMA.S_mo_435493.next (3 : Fin 10) = 4 := by decide
  have h1 : OMA.sg 4 = 6 := by decide
  have h2 : OMA.sg 3 = 3 := by decide
  rw [OMA.vel (OMA.X ∘ OMA.sg) 3 ((OMA.t - 1)/2) (by linarith [OMA.t_lo]) (by simp only [Function.comp_apply]; rw [hn, h1, h2, OMA.hX6, OMA.hX3, OMA.sub2, OMA.nsq]; linear_combination ((1/2 : ℝ) + (1/2 : ℝ) * OMA.t ^ 2) * OMA.t_sq)]
  simp only [Function.comp_apply]; rw [hn, h1, h2, OMA.hX6, OMA.hX3, OMA.sub2, OMA.smul2]
  refine OMA.eq2 ?_ ?_ ?_
  · linear_combination ((1/2 : ℝ)) * OMA.t_sq
  · linear_combination ((-1/2 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq

theorem OMA.vY4 : OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) 4 = !₂[(0 : ℝ), (0 : ℝ), (1 : ℝ)] := by
  have hn : OMA.S_mo_435493.next (4 : Fin 10) = 5 := by decide
  have h1 : OMA.sg 5 = 1 := by decide
  have h2 : OMA.sg 4 = 6 := by decide
  rw [OMA.vel (OMA.X ∘ OMA.sg) 4 (1/2 : ℝ) (by norm_num) (by simp only [Function.comp_apply]; rw [hn, h1, h2, OMA.hX1, OMA.hX6, OMA.sub2, OMA.nsq]; linear_combination ((0 : ℝ)) * OMA.t_sq)]
  simp only [Function.comp_apply]; rw [hn, h1, h2, OMA.hX1, OMA.hX6, OMA.sub2, OMA.smul2]
  refine OMA.eq2 ?_ ?_ ?_
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq

theorem OMA.vY5 : OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) 5 = !₂[(-1/2 : ℝ) * OMA.t, (-1/2 : ℝ), (1/2 : ℝ) + (-1/2 : ℝ) * OMA.t] := by
  have hn : OMA.S_mo_435493.next (5 : Fin 10) = 6 := by decide
  have h1 : OMA.sg 6 = 4 := by decide
  have h2 : OMA.sg 5 = 1 := by decide
  rw [OMA.vel (OMA.X ∘ OMA.sg) 5 ((OMA.t - 1)/2) (by linarith [OMA.t_lo]) (by simp only [Function.comp_apply]; rw [hn, h1, h2, OMA.hX4, OMA.hX1, OMA.sub2, OMA.nsq]; linear_combination ((1/2 : ℝ) + (1/2 : ℝ) * OMA.t ^ 2) * OMA.t_sq)]
  simp only [Function.comp_apply]; rw [hn, h1, h2, OMA.hX4, OMA.hX1, OMA.sub2, OMA.smul2]
  refine OMA.eq2 ?_ ?_ ?_
  · linear_combination ((-1/2 : ℝ)) * OMA.t_sq
  · linear_combination ((-1/2 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq

theorem OMA.vY6 : OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) 6 = !₂[(1/2 : ℝ) + (-1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t, (1/2 : ℝ)] := by
  have hn : OMA.S_mo_435493.next (6 : Fin 10) = 7 := by decide
  have h1 : OMA.sg 7 = 9 := by decide
  have h2 : OMA.sg 6 = 4 := by decide
  rw [OMA.vel (OMA.X ∘ OMA.sg) 6 (1/2 : ℝ) (by norm_num) (by simp only [Function.comp_apply]; rw [hn, h1, h2, OMA.hX9, OMA.hX4, OMA.sub2, OMA.nsq]; linear_combination ((1/2 : ℝ)) * OMA.t_sq)]
  simp only [Function.comp_apply]; rw [hn, h1, h2, OMA.hX9, OMA.hX4, OMA.sub2, OMA.smul2]
  refine OMA.eq2 ?_ ?_ ?_
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq

theorem OMA.vY7 : OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) 7 = !₂[(1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (-1/2 : ℝ) * OMA.t] := by
  have hn : OMA.S_mo_435493.next (7 : Fin 10) = 8 := by decide
  have h1 : OMA.sg 8 = 2 := by decide
  have h2 : OMA.sg 7 = 9 := by decide
  rw [OMA.vel (OMA.X ∘ OMA.sg) 7 ((OMA.t - 1)/2) (by linarith [OMA.t_lo]) (by simp only [Function.comp_apply]; rw [hn, h1, h2, OMA.hX2, OMA.hX9, OMA.sub2, OMA.nsq]; linear_combination ((1/2 : ℝ) + (1/2 : ℝ) * OMA.t ^ 2) * OMA.t_sq)]
  simp only [Function.comp_apply]; rw [hn, h1, h2, OMA.hX2, OMA.hX9, OMA.sub2, OMA.smul2]
  refine OMA.eq2 ?_ ?_ ?_
  · linear_combination ((1/2 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((-1/2 : ℝ)) * OMA.t_sq

theorem OMA.vY8 : OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) 8 = !₂[(1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t] := by
  have hn : OMA.S_mo_435493.next (8 : Fin 10) = 9 := by decide
  have h1 : OMA.sg 9 = 7 := by decide
  have h2 : OMA.sg 8 = 2 := by decide
  rw [OMA.vel (OMA.X ∘ OMA.sg) 8 (1/2 : ℝ) (by norm_num) (by simp only [Function.comp_apply]; rw [hn, h1, h2, OMA.hX7, OMA.hX2, OMA.sub2, OMA.nsq]; linear_combination ((1/2 : ℝ)) * OMA.t_sq)]
  simp only [Function.comp_apply]; rw [hn, h1, h2, OMA.hX7, OMA.hX2, OMA.sub2, OMA.smul2]
  refine OMA.eq2 ?_ ?_ ?_
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq

theorem OMA.vY9 : OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) 9 = !₂[(0 : ℝ), (-1 : ℝ), (0 : ℝ)] := by
  have hn : OMA.S_mo_435493.next (9 : Fin 10) = 0 := by decide
  have h1 : OMA.sg 0 = 0 := by decide
  have h2 : OMA.sg 9 = 7 := by decide
  rw [OMA.vel (OMA.X ∘ OMA.sg) 9 ((OMA.t - 1)/2) (by linarith [OMA.t_lo]) (by simp only [Function.comp_apply]; rw [hn, h1, h2, OMA.hX0, OMA.hX7, OMA.sub2, OMA.nsq]; linear_combination ((1 : ℝ) + (-1 : ℝ) * OMA.t + (1 : ℝ) * OMA.t ^ 2) * OMA.t_sq)]
  simp only [Function.comp_apply]; rw [hn, h1, h2, OMA.hX0, OMA.hX7, OMA.sub2, OMA.smul2]
  refine OMA.eq2 ?_ ?_ ?_
  · linear_combination ((0 : ℝ)) * OMA.t_sq
  · linear_combination ((-1 : ℝ)) * OMA.t_sq
  · linear_combination ((0 : ℝ)) * OMA.t_sq

theorem OMA.tX0 : OMA.S_mo_435493.velocity OMA.X 0 ≠ OMA.S_mo_435493.velocity OMA.X (OMA.S_mo_435493.prev 0) := by
  rw [show OMA.S_mo_435493.prev (0 : Fin 10) = 9 by decide, OMA.vX0, OMA.vX9]
  intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.tX1 : OMA.S_mo_435493.velocity OMA.X 1 ≠ OMA.S_mo_435493.velocity OMA.X (OMA.S_mo_435493.prev 1) := by
  rw [show OMA.S_mo_435493.prev (1 : Fin 10) = 0 by decide, OMA.vX1, OMA.vX0]
  intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.tX2 : OMA.S_mo_435493.velocity OMA.X 2 ≠ OMA.S_mo_435493.velocity OMA.X (OMA.S_mo_435493.prev 2) := by
  rw [show OMA.S_mo_435493.prev (2 : Fin 10) = 1 by decide, OMA.vX2, OMA.vX1]
  intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.tX3 : OMA.S_mo_435493.velocity OMA.X 3 ≠ OMA.S_mo_435493.velocity OMA.X (OMA.S_mo_435493.prev 3) := by
  rw [show OMA.S_mo_435493.prev (3 : Fin 10) = 2 by decide, OMA.vX3, OMA.vX2]
  intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.tX4 : OMA.S_mo_435493.velocity OMA.X 4 ≠ OMA.S_mo_435493.velocity OMA.X (OMA.S_mo_435493.prev 4) := by
  rw [show OMA.S_mo_435493.prev (4 : Fin 10) = 3 by decide, OMA.vX4, OMA.vX3]
  intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.tX5 : OMA.S_mo_435493.velocity OMA.X 5 ≠ OMA.S_mo_435493.velocity OMA.X (OMA.S_mo_435493.prev 5) := by
  rw [show OMA.S_mo_435493.prev (5 : Fin 10) = 4 by decide, OMA.vX5, OMA.vX4]
  intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.tX6 : OMA.S_mo_435493.velocity OMA.X 6 ≠ OMA.S_mo_435493.velocity OMA.X (OMA.S_mo_435493.prev 6) := by
  rw [show OMA.S_mo_435493.prev (6 : Fin 10) = 5 by decide, OMA.vX6, OMA.vX5]
  intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.tX7 : OMA.S_mo_435493.velocity OMA.X 7 ≠ OMA.S_mo_435493.velocity OMA.X (OMA.S_mo_435493.prev 7) := by
  rw [show OMA.S_mo_435493.prev (7 : Fin 10) = 6 by decide, OMA.vX7, OMA.vX6]
  intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.tX8 : OMA.S_mo_435493.velocity OMA.X 8 ≠ OMA.S_mo_435493.velocity OMA.X (OMA.S_mo_435493.prev 8) := by
  rw [show OMA.S_mo_435493.prev (8 : Fin 10) = 7 by decide, OMA.vX8, OMA.vX7]
  intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.tX9 : OMA.S_mo_435493.velocity OMA.X 9 ≠ OMA.S_mo_435493.velocity OMA.X (OMA.S_mo_435493.prev 9) := by
  rw [show OMA.S_mo_435493.prev (9 : Fin 10) = 8 by decide, OMA.vX9, OMA.vX8]
  intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.tY0 : OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) 0 ≠ OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) (OMA.S_mo_435493.prev 0) := by
  rw [show OMA.S_mo_435493.prev (0 : Fin 10) = 9 by decide, OMA.vY0, OMA.vY9]
  intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.tY1 : OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) 1 ≠ OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) (OMA.S_mo_435493.prev 1) := by
  rw [show OMA.S_mo_435493.prev (1 : Fin 10) = 0 by decide, OMA.vY1, OMA.vY0]
  intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.tY2 : OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) 2 ≠ OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) (OMA.S_mo_435493.prev 2) := by
  rw [show OMA.S_mo_435493.prev (2 : Fin 10) = 1 by decide, OMA.vY2, OMA.vY1]
  intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.tY3 : OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) 3 ≠ OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) (OMA.S_mo_435493.prev 3) := by
  rw [show OMA.S_mo_435493.prev (3 : Fin 10) = 2 by decide, OMA.vY3, OMA.vY2]
  intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.tY4 : OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) 4 ≠ OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) (OMA.S_mo_435493.prev 4) := by
  rw [show OMA.S_mo_435493.prev (4 : Fin 10) = 3 by decide, OMA.vY4, OMA.vY3]
  intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.tY5 : OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) 5 ≠ OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) (OMA.S_mo_435493.prev 5) := by
  rw [show OMA.S_mo_435493.prev (5 : Fin 10) = 4 by decide, OMA.vY5, OMA.vY4]
  intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.tY6 : OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) 6 ≠ OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) (OMA.S_mo_435493.prev 6) := by
  rw [show OMA.S_mo_435493.prev (6 : Fin 10) = 5 by decide, OMA.vY6, OMA.vY5]
  intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.tY7 : OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) 7 ≠ OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) (OMA.S_mo_435493.prev 7) := by
  rw [show OMA.S_mo_435493.prev (7 : Fin 10) = 6 by decide, OMA.vY7, OMA.vY6]
  intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.tY8 : OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) 8 ≠ OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) (OMA.S_mo_435493.prev 8) := by
  rw [show OMA.S_mo_435493.prev (8 : Fin 10) = 7 by decide, OMA.vY8, OMA.vY7]
  intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.tY9 : OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) 9 ≠ OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) (OMA.S_mo_435493.prev 9) := by
  rw [show OMA.S_mo_435493.prev (9 : Fin 10) = 8 by decide, OMA.vY9, OMA.vY8]
  intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.nm0 : OMA.S_mo_435493.normal (OMA.X ∘ OMA.sg) 0 = OMA.S_mo_435493.normal OMA.X (OMA.sg 0) := by
  have hp : OMA.S_mo_435493.prev (0 : Fin 10) = 9 := by decide
  have hs : OMA.sg 0 = 0 := by decide
  have hps : OMA.S_mo_435493.prev (0 : Fin 10) = 9 := by decide
  unfold OMA.S_mo_435493.normal
  rw [hp, hs, hps, OMA.vY0, OMA.vY9, OMA.vX0, OMA.vX9]
  have key : (!₂[(-1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t] : EuclideanSpace ℝ (Fin 3)) - !₂[(0 : ℝ), (-1 : ℝ), (0 : ℝ)] = !₂[(-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t, (1/2 : ℝ)] - !₂[(1/2 : ℝ) * OMA.t, (-1/2 : ℝ), (1/2 : ℝ) + (-1/2 : ℝ) * OMA.t] := by
    rw [OMA.sub2, OMA.sub2]; refine OMA.eq2 ?_ ?_ ?_ <;> ring
  rw [key]

theorem OMA.an0 : OMA.S_mo_435493.reflectionAngle (OMA.X ∘ OMA.sg) 0 = OMA.S_mo_435493.reflectionAngle OMA.X (OMA.sg 0) := by
  have hp : OMA.S_mo_435493.prev (0 : Fin 10) = 9 := by decide
  have hs : OMA.sg 0 = 0 := by decide
  have hps : OMA.S_mo_435493.prev (0 : Fin 10) = 9 := by decide
  unfold OMA.S_mo_435493.reflectionAngle
  rw [hp, hs, hps, OMA.vY0, OMA.vY9, OMA.vX0, OMA.vX9, OMA.inn, OMA.inn]
  congr 1
  linear_combination ((1/4 : ℝ)) * OMA.t_sq

theorem OMA.nm1 : OMA.S_mo_435493.normal (OMA.X ∘ OMA.sg) 1 = OMA.S_mo_435493.normal OMA.X (OMA.sg 1) := by
  have hp : OMA.S_mo_435493.prev (1 : Fin 10) = 0 := by decide
  have hs : OMA.sg 1 = 5 := by decide
  have hps : OMA.S_mo_435493.prev (5 : Fin 10) = 4 := by decide
  unfold OMA.S_mo_435493.normal
  rw [hp, hs, hps, OMA.vY1, OMA.vY0, OMA.vX5, OMA.vX4]
  have key : (!₂[(-1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (-1/2 : ℝ) * OMA.t] : EuclideanSpace ℝ (Fin 3)) - !₂[(-1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t] = !₂[(1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (-1/2 : ℝ) * OMA.t] - !₂[(1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t] := by
    rw [OMA.sub2, OMA.sub2]; refine OMA.eq2 ?_ ?_ ?_ <;> ring
  rw [key]

theorem OMA.an1 : OMA.S_mo_435493.reflectionAngle (OMA.X ∘ OMA.sg) 1 = OMA.S_mo_435493.reflectionAngle OMA.X (OMA.sg 1) := by
  have hp : OMA.S_mo_435493.prev (1 : Fin 10) = 0 := by decide
  have hs : OMA.sg 1 = 5 := by decide
  have hps : OMA.S_mo_435493.prev (5 : Fin 10) = 4 := by decide
  unfold OMA.S_mo_435493.reflectionAngle
  rw [hp, hs, hps, OMA.vY1, OMA.vY0, OMA.vX5, OMA.vX4, OMA.inn, OMA.inn]
  congr 1
  linear_combination ((0 : ℝ)) * OMA.t_sq

theorem OMA.nm2 : OMA.S_mo_435493.normal (OMA.X ∘ OMA.sg) 2 = OMA.S_mo_435493.normal OMA.X (OMA.sg 2) := by
  have hp : OMA.S_mo_435493.prev (2 : Fin 10) = 1 := by decide
  have hs : OMA.sg 2 = 8 := by decide
  have hps : OMA.S_mo_435493.prev (8 : Fin 10) = 7 := by decide
  unfold OMA.S_mo_435493.normal
  rw [hp, hs, hps, OMA.vY2, OMA.vY1, OMA.vX8, OMA.vX7]
  have key : (!₂[(-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t, (1/2 : ℝ)] : EuclideanSpace ℝ (Fin 3)) - !₂[(-1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (-1/2 : ℝ) * OMA.t] = !₂[(0 : ℝ), (0 : ℝ), (1 : ℝ)] - !₂[(-1/2 : ℝ) * OMA.t, (-1/2 : ℝ), (1/2 : ℝ) + (-1/2 : ℝ) * OMA.t] := by
    rw [OMA.sub2, OMA.sub2]; refine OMA.eq2 ?_ ?_ ?_ <;> ring
  rw [key]

theorem OMA.an2 : OMA.S_mo_435493.reflectionAngle (OMA.X ∘ OMA.sg) 2 = OMA.S_mo_435493.reflectionAngle OMA.X (OMA.sg 2) := by
  have hp : OMA.S_mo_435493.prev (2 : Fin 10) = 1 := by decide
  have hs : OMA.sg 2 = 8 := by decide
  have hps : OMA.S_mo_435493.prev (8 : Fin 10) = 7 := by decide
  unfold OMA.S_mo_435493.reflectionAngle
  rw [hp, hs, hps, OMA.vY2, OMA.vY1, OMA.vX8, OMA.vX7, OMA.inn, OMA.inn]
  congr 1
  linear_combination ((-1/4 : ℝ)) * OMA.t_sq

theorem OMA.nm3 : OMA.S_mo_435493.normal (OMA.X ∘ OMA.sg) 3 = OMA.S_mo_435493.normal OMA.X (OMA.sg 3) := by
  have hp : OMA.S_mo_435493.prev (3 : Fin 10) = 2 := by decide
  have hs : OMA.sg 3 = 3 := by decide
  have hps : OMA.S_mo_435493.prev (3 : Fin 10) = 2 := by decide
  unfold OMA.S_mo_435493.normal
  rw [hp, hs, hps, OMA.vY3, OMA.vY2, OMA.vX3, OMA.vX2]
  have key : (!₂[(1/2 : ℝ) * OMA.t, (-1/2 : ℝ), (1/2 : ℝ) + (-1/2 : ℝ) * OMA.t] : EuclideanSpace ℝ (Fin 3)) - !₂[(-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t, (1/2 : ℝ)] = !₂[(0 : ℝ), (-1 : ℝ), (0 : ℝ)] - !₂[(-1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t] := by
    rw [OMA.sub2, OMA.sub2]; refine OMA.eq2 ?_ ?_ ?_ <;> ring
  rw [key]

theorem OMA.an3 : OMA.S_mo_435493.reflectionAngle (OMA.X ∘ OMA.sg) 3 = OMA.S_mo_435493.reflectionAngle OMA.X (OMA.sg 3) := by
  have hp : OMA.S_mo_435493.prev (3 : Fin 10) = 2 := by decide
  have hs : OMA.sg 3 = 3 := by decide
  have hps : OMA.S_mo_435493.prev (3 : Fin 10) = 2 := by decide
  unfold OMA.S_mo_435493.reflectionAngle
  rw [hp, hs, hps, OMA.vY3, OMA.vY2, OMA.vX3, OMA.vX2, OMA.inn, OMA.inn]
  congr 1
  linear_combination ((-1/4 : ℝ)) * OMA.t_sq

theorem OMA.nm4 : OMA.S_mo_435493.normal (OMA.X ∘ OMA.sg) 4 = OMA.S_mo_435493.normal OMA.X (OMA.sg 4) := by
  have hp : OMA.S_mo_435493.prev (4 : Fin 10) = 3 := by decide
  have hs : OMA.sg 4 = 6 := by decide
  have hps : OMA.S_mo_435493.prev (6 : Fin 10) = 5 := by decide
  unfold OMA.S_mo_435493.normal
  rw [hp, hs, hps, OMA.vY4, OMA.vY3, OMA.vX6, OMA.vX5]
  have key : (!₂[(0 : ℝ), (0 : ℝ), (1 : ℝ)] : EuclideanSpace ℝ (Fin 3)) - !₂[(1/2 : ℝ) * OMA.t, (-1/2 : ℝ), (1/2 : ℝ) + (-1/2 : ℝ) * OMA.t] = !₂[(1/2 : ℝ) + (-1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t, (1/2 : ℝ)] - !₂[(1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (-1/2 : ℝ) * OMA.t] := by
    rw [OMA.sub2, OMA.sub2]; refine OMA.eq2 ?_ ?_ ?_ <;> ring
  rw [key]

theorem OMA.an4 : OMA.S_mo_435493.reflectionAngle (OMA.X ∘ OMA.sg) 4 = OMA.S_mo_435493.reflectionAngle OMA.X (OMA.sg 4) := by
  have hp : OMA.S_mo_435493.prev (4 : Fin 10) = 3 := by decide
  have hs : OMA.sg 4 = 6 := by decide
  have hps : OMA.S_mo_435493.prev (6 : Fin 10) = 5 := by decide
  unfold OMA.S_mo_435493.reflectionAngle
  rw [hp, hs, hps, OMA.vY4, OMA.vY3, OMA.vX6, OMA.vX5, OMA.inn, OMA.inn]
  congr 1
  linear_combination ((1/4 : ℝ)) * OMA.t_sq

theorem OMA.nm5 : OMA.S_mo_435493.normal (OMA.X ∘ OMA.sg) 5 = OMA.S_mo_435493.normal OMA.X (OMA.sg 5) := by
  have hp : OMA.S_mo_435493.prev (5 : Fin 10) = 4 := by decide
  have hs : OMA.sg 5 = 1 := by decide
  have hps : OMA.S_mo_435493.prev (1 : Fin 10) = 0 := by decide
  unfold OMA.S_mo_435493.normal
  rw [hp, hs, hps, OMA.vY5, OMA.vY4, OMA.vX1, OMA.vX0]
  have key : (!₂[(-1/2 : ℝ) * OMA.t, (-1/2 : ℝ), (1/2 : ℝ) + (-1/2 : ℝ) * OMA.t] : EuclideanSpace ℝ (Fin 3)) - !₂[(0 : ℝ), (0 : ℝ), (1 : ℝ)] = !₂[(-1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (-1/2 : ℝ) * OMA.t] - !₂[(-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t, (1/2 : ℝ)] := by
    rw [OMA.sub2, OMA.sub2]; refine OMA.eq2 ?_ ?_ ?_ <;> ring
  rw [key]

theorem OMA.an5 : OMA.S_mo_435493.reflectionAngle (OMA.X ∘ OMA.sg) 5 = OMA.S_mo_435493.reflectionAngle OMA.X (OMA.sg 5) := by
  have hp : OMA.S_mo_435493.prev (5 : Fin 10) = 4 := by decide
  have hs : OMA.sg 5 = 1 := by decide
  have hps : OMA.S_mo_435493.prev (1 : Fin 10) = 0 := by decide
  unfold OMA.S_mo_435493.reflectionAngle
  rw [hp, hs, hps, OMA.vY5, OMA.vY4, OMA.vX1, OMA.vX0, OMA.inn, OMA.inn]
  congr 1
  linear_combination ((1/4 : ℝ)) * OMA.t_sq

theorem OMA.nm6 : OMA.S_mo_435493.normal (OMA.X ∘ OMA.sg) 6 = OMA.S_mo_435493.normal OMA.X (OMA.sg 6) := by
  have hp : OMA.S_mo_435493.prev (6 : Fin 10) = 5 := by decide
  have hs : OMA.sg 6 = 4 := by decide
  have hps : OMA.S_mo_435493.prev (4 : Fin 10) = 3 := by decide
  unfold OMA.S_mo_435493.normal
  rw [hp, hs, hps, OMA.vY6, OMA.vY5, OMA.vX4, OMA.vX3]
  have key : (!₂[(1/2 : ℝ) + (-1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t, (1/2 : ℝ)] : EuclideanSpace ℝ (Fin 3)) - !₂[(-1/2 : ℝ) * OMA.t, (-1/2 : ℝ), (1/2 : ℝ) + (-1/2 : ℝ) * OMA.t] = !₂[(1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t] - !₂[(0 : ℝ), (-1 : ℝ), (0 : ℝ)] := by
    rw [OMA.sub2, OMA.sub2]; refine OMA.eq2 ?_ ?_ ?_ <;> ring
  rw [key]

theorem OMA.an6 : OMA.S_mo_435493.reflectionAngle (OMA.X ∘ OMA.sg) 6 = OMA.S_mo_435493.reflectionAngle OMA.X (OMA.sg 6) := by
  have hp : OMA.S_mo_435493.prev (6 : Fin 10) = 5 := by decide
  have hs : OMA.sg 6 = 4 := by decide
  have hps : OMA.S_mo_435493.prev (4 : Fin 10) = 3 := by decide
  unfold OMA.S_mo_435493.reflectionAngle
  rw [hp, hs, hps, OMA.vY6, OMA.vY5, OMA.vX4, OMA.vX3, OMA.inn, OMA.inn]
  congr 1
  linear_combination ((-1/4 : ℝ)) * OMA.t_sq

theorem OMA.nm7 : OMA.S_mo_435493.normal (OMA.X ∘ OMA.sg) 7 = OMA.S_mo_435493.normal OMA.X (OMA.sg 7) := by
  have hp : OMA.S_mo_435493.prev (7 : Fin 10) = 6 := by decide
  have hs : OMA.sg 7 = 9 := by decide
  have hps : OMA.S_mo_435493.prev (9 : Fin 10) = 8 := by decide
  unfold OMA.S_mo_435493.normal
  rw [hp, hs, hps, OMA.vY7, OMA.vY6, OMA.vX9, OMA.vX8]
  have key : (!₂[(1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (-1/2 : ℝ) * OMA.t] : EuclideanSpace ℝ (Fin 3)) - !₂[(1/2 : ℝ) + (-1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t, (1/2 : ℝ)] = !₂[(1/2 : ℝ) * OMA.t, (-1/2 : ℝ), (1/2 : ℝ) + (-1/2 : ℝ) * OMA.t] - !₂[(0 : ℝ), (0 : ℝ), (1 : ℝ)] := by
    rw [OMA.sub2, OMA.sub2]; refine OMA.eq2 ?_ ?_ ?_ <;> ring
  rw [key]

theorem OMA.an7 : OMA.S_mo_435493.reflectionAngle (OMA.X ∘ OMA.sg) 7 = OMA.S_mo_435493.reflectionAngle OMA.X (OMA.sg 7) := by
  have hp : OMA.S_mo_435493.prev (7 : Fin 10) = 6 := by decide
  have hs : OMA.sg 7 = 9 := by decide
  have hps : OMA.S_mo_435493.prev (9 : Fin 10) = 8 := by decide
  unfold OMA.S_mo_435493.reflectionAngle
  rw [hp, hs, hps, OMA.vY7, OMA.vY6, OMA.vX9, OMA.vX8, OMA.inn, OMA.inn]
  congr 1
  linear_combination ((-1/4 : ℝ)) * OMA.t_sq

theorem OMA.nm8 : OMA.S_mo_435493.normal (OMA.X ∘ OMA.sg) 8 = OMA.S_mo_435493.normal OMA.X (OMA.sg 8) := by
  have hp : OMA.S_mo_435493.prev (8 : Fin 10) = 7 := by decide
  have hs : OMA.sg 8 = 2 := by decide
  have hps : OMA.S_mo_435493.prev (2 : Fin 10) = 1 := by decide
  unfold OMA.S_mo_435493.normal
  rw [hp, hs, hps, OMA.vY8, OMA.vY7, OMA.vX2, OMA.vX1]
  have key : (!₂[(1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t] : EuclideanSpace ℝ (Fin 3)) - !₂[(1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (-1/2 : ℝ) * OMA.t] = !₂[(-1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t] - !₂[(-1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (-1/2 : ℝ) * OMA.t] := by
    rw [OMA.sub2, OMA.sub2]; refine OMA.eq2 ?_ ?_ ?_ <;> ring
  rw [key]

theorem OMA.an8 : OMA.S_mo_435493.reflectionAngle (OMA.X ∘ OMA.sg) 8 = OMA.S_mo_435493.reflectionAngle OMA.X (OMA.sg 8) := by
  have hp : OMA.S_mo_435493.prev (8 : Fin 10) = 7 := by decide
  have hs : OMA.sg 8 = 2 := by decide
  have hps : OMA.S_mo_435493.prev (2 : Fin 10) = 1 := by decide
  unfold OMA.S_mo_435493.reflectionAngle
  rw [hp, hs, hps, OMA.vY8, OMA.vY7, OMA.vX2, OMA.vX1, OMA.inn, OMA.inn]
  congr 1
  linear_combination ((0 : ℝ)) * OMA.t_sq

theorem OMA.nm9 : OMA.S_mo_435493.normal (OMA.X ∘ OMA.sg) 9 = OMA.S_mo_435493.normal OMA.X (OMA.sg 9) := by
  have hp : OMA.S_mo_435493.prev (9 : Fin 10) = 8 := by decide
  have hs : OMA.sg 9 = 7 := by decide
  have hps : OMA.S_mo_435493.prev (7 : Fin 10) = 6 := by decide
  unfold OMA.S_mo_435493.normal
  rw [hp, hs, hps, OMA.vY9, OMA.vY8, OMA.vX7, OMA.vX6]
  have key : (!₂[(0 : ℝ), (-1 : ℝ), (0 : ℝ)] : EuclideanSpace ℝ (Fin 3)) - !₂[(1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t] = !₂[(-1/2 : ℝ) * OMA.t, (-1/2 : ℝ), (1/2 : ℝ) + (-1/2 : ℝ) * OMA.t] - !₂[(1/2 : ℝ) + (-1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t, (1/2 : ℝ)] := by
    rw [OMA.sub2, OMA.sub2]; refine OMA.eq2 ?_ ?_ ?_ <;> ring
  rw [key]

theorem OMA.an9 : OMA.S_mo_435493.reflectionAngle (OMA.X ∘ OMA.sg) 9 = OMA.S_mo_435493.reflectionAngle OMA.X (OMA.sg 9) := by
  have hp : OMA.S_mo_435493.prev (9 : Fin 10) = 8 := by decide
  have hs : OMA.sg 9 = 7 := by decide
  have hps : OMA.S_mo_435493.prev (7 : Fin 10) = 6 := by decide
  unfold OMA.S_mo_435493.reflectionAngle
  rw [hp, hs, hps, OMA.vY9, OMA.vY8, OMA.vX7, OMA.vX6, OMA.inn, OMA.inn]
  congr 1
  linear_combination ((1/4 : ℝ)) * OMA.t_sq

theorem OMA.d0_1 : OMA.X 0 ≠ OMA.X 1 := by
  rw [OMA.hX0, OMA.hX1]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d0_2 : OMA.X 0 ≠ OMA.X 2 := by
  rw [OMA.hX0, OMA.hX2]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d0_3 : OMA.X 0 ≠ OMA.X 3 := by
  rw [OMA.hX0, OMA.hX3]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d0_4 : OMA.X 0 ≠ OMA.X 4 := by
  rw [OMA.hX0, OMA.hX4]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d0_5 : OMA.X 0 ≠ OMA.X 5 := by
  rw [OMA.hX0, OMA.hX5]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d0_6 : OMA.X 0 ≠ OMA.X 6 := by
  rw [OMA.hX0, OMA.hX6]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d0_7 : OMA.X 0 ≠ OMA.X 7 := by
  rw [OMA.hX0, OMA.hX7]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d0_8 : OMA.X 0 ≠ OMA.X 8 := by
  rw [OMA.hX0, OMA.hX8]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d0_9 : OMA.X 0 ≠ OMA.X 9 := by
  rw [OMA.hX0, OMA.hX9]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d1_2 : OMA.X 1 ≠ OMA.X 2 := by
  rw [OMA.hX1, OMA.hX2]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d1_3 : OMA.X 1 ≠ OMA.X 3 := by
  rw [OMA.hX1, OMA.hX3]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d1_4 : OMA.X 1 ≠ OMA.X 4 := by
  rw [OMA.hX1, OMA.hX4]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d1_5 : OMA.X 1 ≠ OMA.X 5 := by
  rw [OMA.hX1, OMA.hX5]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d1_6 : OMA.X 1 ≠ OMA.X 6 := by
  rw [OMA.hX1, OMA.hX6]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d1_7 : OMA.X 1 ≠ OMA.X 7 := by
  rw [OMA.hX1, OMA.hX7]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d1_8 : OMA.X 1 ≠ OMA.X 8 := by
  rw [OMA.hX1, OMA.hX8]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d1_9 : OMA.X 1 ≠ OMA.X 9 := by
  rw [OMA.hX1, OMA.hX9]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d2_3 : OMA.X 2 ≠ OMA.X 3 := by
  rw [OMA.hX2, OMA.hX3]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d2_4 : OMA.X 2 ≠ OMA.X 4 := by
  rw [OMA.hX2, OMA.hX4]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d2_5 : OMA.X 2 ≠ OMA.X 5 := by
  rw [OMA.hX2, OMA.hX5]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d2_6 : OMA.X 2 ≠ OMA.X 6 := by
  rw [OMA.hX2, OMA.hX6]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d2_7 : OMA.X 2 ≠ OMA.X 7 := by
  rw [OMA.hX2, OMA.hX7]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d2_8 : OMA.X 2 ≠ OMA.X 8 := by
  rw [OMA.hX2, OMA.hX8]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d2_9 : OMA.X 2 ≠ OMA.X 9 := by
  rw [OMA.hX2, OMA.hX9]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d3_4 : OMA.X 3 ≠ OMA.X 4 := by
  rw [OMA.hX3, OMA.hX4]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d3_5 : OMA.X 3 ≠ OMA.X 5 := by
  rw [OMA.hX3, OMA.hX5]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d3_6 : OMA.X 3 ≠ OMA.X 6 := by
  rw [OMA.hX3, OMA.hX6]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d3_7 : OMA.X 3 ≠ OMA.X 7 := by
  rw [OMA.hX3, OMA.hX7]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d3_8 : OMA.X 3 ≠ OMA.X 8 := by
  rw [OMA.hX3, OMA.hX8]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d3_9 : OMA.X 3 ≠ OMA.X 9 := by
  rw [OMA.hX3, OMA.hX9]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d4_5 : OMA.X 4 ≠ OMA.X 5 := by
  rw [OMA.hX4, OMA.hX5]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d4_6 : OMA.X 4 ≠ OMA.X 6 := by
  rw [OMA.hX4, OMA.hX6]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d4_7 : OMA.X 4 ≠ OMA.X 7 := by
  rw [OMA.hX4, OMA.hX7]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d4_8 : OMA.X 4 ≠ OMA.X 8 := by
  rw [OMA.hX4, OMA.hX8]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d4_9 : OMA.X 4 ≠ OMA.X 9 := by
  rw [OMA.hX4, OMA.hX9]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d5_6 : OMA.X 5 ≠ OMA.X 6 := by
  rw [OMA.hX5, OMA.hX6]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d5_7 : OMA.X 5 ≠ OMA.X 7 := by
  rw [OMA.hX5, OMA.hX7]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d5_8 : OMA.X 5 ≠ OMA.X 8 := by
  rw [OMA.hX5, OMA.hX8]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d5_9 : OMA.X 5 ≠ OMA.X 9 := by
  rw [OMA.hX5, OMA.hX9]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d6_7 : OMA.X 6 ≠ OMA.X 7 := by
  rw [OMA.hX6, OMA.hX7]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d6_8 : OMA.X 6 ≠ OMA.X 8 := by
  rw [OMA.hX6, OMA.hX8]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d6_9 : OMA.X 6 ≠ OMA.X 9 := by
  rw [OMA.hX6, OMA.hX9]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d7_8 : OMA.X 7 ≠ OMA.X 8 := by
  rw [OMA.hX7, OMA.hX8]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d7_9 : OMA.X 7 ≠ OMA.X 9 := by
  rw [OMA.hX7, OMA.hX9]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.d8_9 : OMA.X 8 ≠ OMA.X 9 := by
  rw [OMA.hX8, OMA.hX9]; intro h; obtain ⟨h1, h2, h3⟩ := OMA.inj2 h; linarith [OMA.t_lo, OMA.t_hi]

theorem OMA.nX0 : ‖OMA.X 0‖ = Real.sqrt (1 + OMA.t ^ 2) := by
  rw [OMA.hX0, OMA.norm2]; congr 1; ring

theorem OMA.nX1 : ‖OMA.X 1‖ = Real.sqrt (1 + OMA.t ^ 2) := by
  rw [OMA.hX1, OMA.norm2]; congr 1; ring

theorem OMA.nX2 : ‖OMA.X 2‖ = Real.sqrt (1 + OMA.t ^ 2) := by
  rw [OMA.hX2, OMA.norm2]; congr 1; ring

theorem OMA.nX3 : ‖OMA.X 3‖ = Real.sqrt (1 + OMA.t ^ 2) := by
  rw [OMA.hX3, OMA.norm2]; congr 1; ring

theorem OMA.nX4 : ‖OMA.X 4‖ = Real.sqrt (1 + OMA.t ^ 2) := by
  rw [OMA.hX4, OMA.norm2]; congr 1; ring

theorem OMA.nX5 : ‖OMA.X 5‖ = Real.sqrt (1 + OMA.t ^ 2) := by
  rw [OMA.hX5, OMA.norm2]; congr 1; ring

theorem OMA.nX6 : ‖OMA.X 6‖ = Real.sqrt (1 + OMA.t ^ 2) := by
  rw [OMA.hX6, OMA.norm2]; congr 1; ring

theorem OMA.nX7 : ‖OMA.X 7‖ = Real.sqrt (1 + OMA.t ^ 2) := by
  rw [OMA.hX7, OMA.norm2]; congr 1; ring

theorem OMA.nX8 : ‖OMA.X 8‖ = Real.sqrt (1 + OMA.t ^ 2) := by
  rw [OMA.hX8, OMA.norm2]; congr 1; ring

theorem OMA.nX9 : ‖OMA.X 9‖ = Real.sqrt (1 + OMA.t ^ 2) := by
  rw [OMA.hX9, OMA.norm2]; congr 1; ring

theorem OMA.nXall : ∀ m : Fin 10, ‖OMA.X m‖ = Real.sqrt (1 + OMA.t ^ 2) := by
  intro m; fin_cases m
  exacts [OMA.nX0, OMA.nX1, OMA.nX2, OMA.nX3, OMA.nX4, OMA.nX5, OMA.nX6, OMA.nX7, OMA.nX8, OMA.nX9]

theorem OMA.injX : Function.Injective OMA.X := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h OMA.d0_1
  · exact absurd h OMA.d0_2
  · exact absurd h OMA.d0_3
  · exact absurd h OMA.d0_4
  · exact absurd h OMA.d0_5
  · exact absurd h OMA.d0_6
  · exact absurd h OMA.d0_7
  · exact absurd h OMA.d0_8
  · exact absurd h OMA.d0_9
  · exact absurd h (Ne.symm OMA.d0_1)
  · rfl
  · exact absurd h OMA.d1_2
  · exact absurd h OMA.d1_3
  · exact absurd h OMA.d1_4
  · exact absurd h OMA.d1_5
  · exact absurd h OMA.d1_6
  · exact absurd h OMA.d1_7
  · exact absurd h OMA.d1_8
  · exact absurd h OMA.d1_9
  · exact absurd h (Ne.symm OMA.d0_2)
  · exact absurd h (Ne.symm OMA.d1_2)
  · rfl
  · exact absurd h OMA.d2_3
  · exact absurd h OMA.d2_4
  · exact absurd h OMA.d2_5
  · exact absurd h OMA.d2_6
  · exact absurd h OMA.d2_7
  · exact absurd h OMA.d2_8
  · exact absurd h OMA.d2_9
  · exact absurd h (Ne.symm OMA.d0_3)
  · exact absurd h (Ne.symm OMA.d1_3)
  · exact absurd h (Ne.symm OMA.d2_3)
  · rfl
  · exact absurd h OMA.d3_4
  · exact absurd h OMA.d3_5
  · exact absurd h OMA.d3_6
  · exact absurd h OMA.d3_7
  · exact absurd h OMA.d3_8
  · exact absurd h OMA.d3_9
  · exact absurd h (Ne.symm OMA.d0_4)
  · exact absurd h (Ne.symm OMA.d1_4)
  · exact absurd h (Ne.symm OMA.d2_4)
  · exact absurd h (Ne.symm OMA.d3_4)
  · rfl
  · exact absurd h OMA.d4_5
  · exact absurd h OMA.d4_6
  · exact absurd h OMA.d4_7
  · exact absurd h OMA.d4_8
  · exact absurd h OMA.d4_9
  · exact absurd h (Ne.symm OMA.d0_5)
  · exact absurd h (Ne.symm OMA.d1_5)
  · exact absurd h (Ne.symm OMA.d2_5)
  · exact absurd h (Ne.symm OMA.d3_5)
  · exact absurd h (Ne.symm OMA.d4_5)
  · rfl
  · exact absurd h OMA.d5_6
  · exact absurd h OMA.d5_7
  · exact absurd h OMA.d5_8
  · exact absurd h OMA.d5_9
  · exact absurd h (Ne.symm OMA.d0_6)
  · exact absurd h (Ne.symm OMA.d1_6)
  · exact absurd h (Ne.symm OMA.d2_6)
  · exact absurd h (Ne.symm OMA.d3_6)
  · exact absurd h (Ne.symm OMA.d4_6)
  · exact absurd h (Ne.symm OMA.d5_6)
  · rfl
  · exact absurd h OMA.d6_7
  · exact absurd h OMA.d6_8
  · exact absurd h OMA.d6_9
  · exact absurd h (Ne.symm OMA.d0_7)
  · exact absurd h (Ne.symm OMA.d1_7)
  · exact absurd h (Ne.symm OMA.d2_7)
  · exact absurd h (Ne.symm OMA.d3_7)
  · exact absurd h (Ne.symm OMA.d4_7)
  · exact absurd h (Ne.symm OMA.d5_7)
  · exact absurd h (Ne.symm OMA.d6_7)
  · rfl
  · exact absurd h OMA.d7_8
  · exact absurd h OMA.d7_9
  · exact absurd h (Ne.symm OMA.d0_8)
  · exact absurd h (Ne.symm OMA.d1_8)
  · exact absurd h (Ne.symm OMA.d2_8)
  · exact absurd h (Ne.symm OMA.d3_8)
  · exact absurd h (Ne.symm OMA.d4_8)
  · exact absurd h (Ne.symm OMA.d5_8)
  · exact absurd h (Ne.symm OMA.d6_8)
  · exact absurd h (Ne.symm OMA.d7_8)
  · rfl
  · exact absurd h OMA.d8_9
  · exact absurd h (Ne.symm OMA.d0_9)
  · exact absurd h (Ne.symm OMA.d1_9)
  · exact absurd h (Ne.symm OMA.d2_9)
  · exact absurd h (Ne.symm OMA.d3_9)
  · exact absurd h (Ne.symm OMA.d4_9)
  · exact absurd h (Ne.symm OMA.d5_9)
  · exact absurd h (Ne.symm OMA.d6_9)
  · exact absurd h (Ne.symm OMA.d7_9)
  · exact absurd h (Ne.symm OMA.d8_9)
  · rfl

theorem OMA.turnX : ∀ j : Fin 10, OMA.S_mo_435493.velocity OMA.X j ≠ OMA.S_mo_435493.velocity OMA.X (OMA.S_mo_435493.prev j) := by
  intro j; fin_cases j
  exacts [OMA.tX0, OMA.tX1, OMA.tX2, OMA.tX3, OMA.tX4, OMA.tX5, OMA.tX6, OMA.tX7, OMA.tX8, OMA.tX9]

theorem OMA.turnY : ∀ j : Fin 10, OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) j ≠ OMA.S_mo_435493.velocity (OMA.X ∘ OMA.sg) (OMA.S_mo_435493.prev j) := by
  intro j; fin_cases j
  exacts [OMA.tY0, OMA.tY1, OMA.tY2, OMA.tY3, OMA.tY4, OMA.tY5, OMA.tY6, OMA.tY7, OMA.tY8, OMA.tY9]

theorem OMA.allN : ∀ i : Fin 10, OMA.S_mo_435493.normal (OMA.X ∘ OMA.sg) i = OMA.S_mo_435493.normal OMA.X (OMA.sg i) := by
  intro i; fin_cases i
  exacts [OMA.nm0, OMA.nm1, OMA.nm2, OMA.nm3, OMA.nm4, OMA.nm5, OMA.nm6, OMA.nm7, OMA.nm8, OMA.nm9]

theorem OMA.allA : ∀ i : Fin 10, OMA.S_mo_435493.reflectionAngle (OMA.X ∘ OMA.sg) i = OMA.S_mo_435493.reflectionAngle OMA.X (OMA.sg i) := by
  intro i; fin_cases i
  exacts [OMA.an0, OMA.an1, OMA.an2, OMA.an3, OMA.an4, OMA.an5, OMA.an6, OMA.an7, OMA.an8, OMA.an9]

theorem OMA.ntriv : ¬ OMA.S_mo_435493.IsTrivialPerm OMA.sg := by
  unfold OMA.S_mo_435493.IsTrivialPerm; decide

theorem OMA.solution : type_of% @OMA.S_mo_435493.main := by
  refine ⟨10, OMA.X, OMA.sg, ⟨OMA.injX, OMA.turnX, OMA.seg OMA.X OMA.injX _ OMA.nXall⟩,
    ⟨OMA.injX.comp OMA.sg.injective, OMA.turnY,
      OMA.seg (OMA.X ∘ OMA.sg) (OMA.injX.comp OMA.sg.injective) _ (fun m => OMA.nXall (OMA.sg m))⟩,
    OMA.ntriv, OMA.allN, OMA.allA⟩
