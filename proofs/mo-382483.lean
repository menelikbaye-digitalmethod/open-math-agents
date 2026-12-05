import OMAStatements.S_mo_382483
import Mathlib

/-!
Disproof of the claim of MathOverflow 382483 by a 3-state chain (port of our own disproof).

States 0, 1, 2; rates R(0,1) = R(2,1) = 1, R(1,0) = R(1,2) = 200, no jumps between 0 and 2;
pi = (200, 1, 200)/401 (detailed balance: pi(x) R(x,y) = 200/401 on both edges);
mu = (200, 16, 9809)/10025, all entries positive, so f_0 = mu/pi = (1/25, 16/25, 9809/5000).

The statement describes the distribution through the Kolmogorov forward equation, so we give
the solution in closed form: with x = e^{-t}, y = e^{-401 t},
  p_t = pi * (1 - 9609 x/10000 + 9 y/10000, 1 - 9 y/25, 1 + 9609 x/10000 + 9 y/10000),
and check the forward equation by differentiation. Then D(g) = (400/401) ((g1 - g0)^2 +
(g1 - g2)^2), and D at t = log(100/99) exceeds D at t = 0, as in our original proof.
-/

namespace OMA.P382483b

open Finset Matrix

/-- The jump rates. -/
noncomputable def R : Fin 3 → Fin 3 → ℝ :=
  fun i j => (!![0, 1, 0; 200, 0, 200; 0, 1, 0] : Matrix _ _ ℝ) i j

/-- The reversible probability vector. -/
noncomputable def pi : Fin 3 → ℝ := ![200 / 401, 1 / 401, 200 / 401]

/-- The three density components f_t. -/
noncomputable def f0 (t : ℝ) : ℝ := 1 - 9609 / 10000 * Real.exp (-t) + 9 / 10000 * Real.exp (-(401 * t))
noncomputable def f1 (t : ℝ) : ℝ := 1 - 9 / 25 * Real.exp (-(401 * t))
noncomputable def f2 (t : ℝ) : ℝ := 1 + 9609 / 10000 * Real.exp (-t) + 9 / 10000 * Real.exp (-(401 * t))

/-- The distribution at time t. -/
noncomputable def p (t : ℝ) : Fin 3 → ℝ := ![200 / 401 * f0 t, 1 / 401 * f1 t, 200 / 401 * f2 t]

theorem hE1 (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
  have := (hasDerivAt_neg t).exp
  simpa using this

theorem hE2 (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-(401 * s))) (-(401 * Real.exp (-(401 * t)))) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(401 * s)) (-401) t := by
    have h2 := (hasDerivAt_id t).const_mul (-401 : ℝ)
    simp only [id, mul_one] at h2
    rw [show (fun s : ℝ => -(401 * s)) = fun y => -401 * y by funext s; ring]
    exact h2
  convert h1.exp using 1
  ring

theorem d0 (t : ℝ) : HasDerivAt (fun s => 200 / 401 * f0 s)
    (200 / 401 * (-(9609 / 10000) * -Real.exp (-t) + 9 / 10000 * -(401 * Real.exp (-(401 * t))))) t := by
  unfold f0
  exact (((hasDerivAt_const t (1 : ℝ)).sub ((hE1 t).const_mul (9609 / 10000))).add
    ((hE2 t).const_mul (9 / 10000))).const_mul (200 / 401) |>.congr_deriv (by ring)

theorem d1 (t : ℝ) : HasDerivAt (fun s => 1 / 401 * f1 s)
    (1 / 401 * (-(9 / 25) * -(401 * Real.exp (-(401 * t))))) t := by
  unfold f1
  exact ((hasDerivAt_const t (1 : ℝ)).sub ((hE2 t).const_mul (9 / 25))).const_mul (1 / 401)
    |>.congr_deriv (by ring)

theorem d2 (t : ℝ) : HasDerivAt (fun s => 200 / 401 * f2 s)
    (200 / 401 * (9609 / 10000 * -Real.exp (-t) + 9 / 10000 * -(401 * Real.exp (-(401 * t))))) t := by
  unfold f2
  exact (((hasDerivAt_const t (1 : ℝ)).add ((hE1 t).const_mul (9609 / 10000))).add
    ((hE2 t).const_mul (9 / 10000))).const_mul (200 / 401) |>.congr_deriv (by ring)

theorem ode (t : ℝ) (x : Fin 3) :
    HasDerivWithinAt (fun s => p s x) (∑ y, (p t y * R y x - p t x * R x y)) (Set.Ici 0) t := by
  apply HasDerivAt.hasDerivWithinAt
  fin_cases x
  · refine (d0 t).congr_deriv ?_
    simp [p, R, Fin.sum_univ_three, f0, f1, f2]
    ring
  · refine (d1 t).congr_deriv ?_
    simp [p, R, Fin.sum_univ_three, f0, f1, f2]
    ring
  · refine (d2 t).congr_deriv ?_
    simp [p, R, Fin.sum_univ_three, f0, f1, f2]
    ring

theorem dirf (t : ℝ) :
    (∑ x, ∑ y, R x y * (√(p t y / pi y) - √(p t x / pi x)) ^ 2 * pi x) =
      400 / 401 * ((√(f1 t) - √(f0 t)) ^ 2 + (√(f1 t) - √(f2 t)) ^ 2) := by
  have e0 : p t 0 / pi 0 = f0 t := by simp [p, pi]; try field_simp
  have e1 : p t 1 / pi 1 = f1 t := by simp [p, pi]; try field_simp
  have e2 : p t 2 / pi 2 = f2 t := by simp [p, pi]; try field_simp
  simp only [Fin.sum_univ_three, e0, e1, e2]
  simp [R, pi]
  ring

theorem irred : ∀ x y : Fin 3, Relation.ReflTransGen (fun a b => 0 < R a b) x y := by
  have h01 : Relation.ReflTransGen (fun a b => 0 < R a b) 0 1 :=
    Relation.ReflTransGen.single (by simp [R])
  have h10 : Relation.ReflTransGen (fun a b => 0 < R a b) 1 0 :=
    Relation.ReflTransGen.single (by simp [R])
  have h12 : Relation.ReflTransGen (fun a b => 0 < R a b) 1 2 :=
    Relation.ReflTransGen.single (by simp [R])
  have h21 : Relation.ReflTransGen (fun a b => 0 < R a b) 2 1 :=
    Relation.ReflTransGen.single (by simp [R])
  have to1 : ∀ x : Fin 3, Relation.ReflTransGen (fun a b => 0 < R a b) x 1 := by
    intro x
    fin_cases x
    · exact h01
    · exact Relation.ReflTransGen.refl
    · exact h21
  have from1 : ∀ y : Fin 3, Relation.ReflTransGen (fun a b => 0 < R a b) 1 y := by
    intro y
    fin_cases y
    · exact h10
    · exact Relation.ReflTransGen.refl
    · exact h12
  intro x y
  exact (to1 x).trans (from1 y)

end OMA.P382483b

open OMA.P382483b in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382483.main) := by
  intro h
  have hlog : (0 : ℝ) ≤ Real.log (100 / 99) := Real.log_nonneg (by norm_num)
  have anti := h (Fin 3) R pi p
    (by intro x y; fin_cases x <;> fin_cases y <;> simp [R])
    irred
    (by intro x; fin_cases x <;> simp [pi])
    (by simp [pi, Fin.sum_univ_three]; norm_num)
    (by intro x y; fin_cases x <;> fin_cases y <;> norm_num [R, pi])
    (by intro x; fin_cases x <;> norm_num [p, f0, f1, f2])
    (by simp [p, f0, f1, f2, Fin.sum_univ_three]; norm_num)
    (fun t _ x => ode t x)
  have key := anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hlog) hlog
  simp only [dirf] at key
  simp only [f0, f1, f2] at key
  have hx : Real.exp (-Real.log (100 / 99)) = 99 / 100 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hy : Real.exp (-(401 * Real.log (100 / 99))) = (99 / 100) ^ 401 := by
    rw [show -(401 * Real.log (100 / 99)) = ((401 : ℕ) : ℝ) * (-Real.log (100 / 99)) by
      push_cast; ring, Real.exp_nat_mul, hx]
  have hy0 : (0 : ℝ) ≤ (99 / 100) ^ 401 := by positivity
  have hy1 : ((99 : ℝ) / 100) ^ 401 ≤ 18 / 1000 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide +kernel : (99 : ℕ) ^ 401 * 1000 ≤ 18 * 100 ^ 401)
  simp only [hx, hy, neg_zero, mul_zero, Real.exp_zero] at key
  generalize ((99 : ℝ) / 100) ^ 401 = y at key hy0 hy1
  -- time 0
  have a0 : Real.sqrt (1 - 9609 / 10000 * 1 + 9 / 10000 * 1) = 1 / 5 := by
    rw [show (1 - 9609 / 10000 * 1 + 9 / 10000 * 1 : ℝ) = (1 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have b0 : Real.sqrt (1 - 9 / 25 * 1) = 4 / 5 := by
    rw [show (1 - 9 / 25 * 1 : ℝ) = (4 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have c0u : Real.sqrt (1 + 9609 / 10000 * 1 + 9 / 10000 * 1) ≤ 14007 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have c0l : 1 ≤ Real.sqrt (1 + 9609 / 10000 * 1 + 9 / 10000 * 1) := by
    rw [Real.le_sqrt' (by norm_num)]
    norm_num
  -- time log (100/99)
  have a1 : Real.sqrt (1 - 9609 / 10000 * (99 / 100) + 9 / 10000 * y) ≤ 221 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have a1n : 0 ≤ Real.sqrt (1 - 9609 / 10000 * (99 / 100) + 9 / 10000 * y) := Real.sqrt_nonneg _
  have b1l : 9967 / 10000 ≤ Real.sqrt (1 - 9 / 25 * y) := by
    rw [Real.le_sqrt' (by norm_num)]
    linarith
  have b1u : Real.sqrt (1 - 9 / 25 * y) ≤ 1 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have c1 : 13968 / 10000 ≤ Real.sqrt (1 + 9609 / 10000 * (99 / 100) + 9 / 10000 * y) := by
    rw [Real.le_sqrt' (by norm_num)]
    linarith
  rw [a0, b0] at key
  generalize Real.sqrt (1 + 9609 / 10000 * 1 + 9 / 10000 * 1) = c at key c0u c0l
  generalize Real.sqrt (1 - 9609 / 10000 * (99 / 100) + 9 / 10000 * y) = a' at key a1 a1n
  generalize Real.sqrt (1 - 9 / 25 * y) = b' at key b1l b1u
  generalize Real.sqrt (1 + 9609 / 10000 * (99 / 100) + 9 / 10000 * y) = c' at key c1
  have e1 : (9967 / 10000 - 221 / 1000 : ℝ) ^ 2 ≤ (b' - a') ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have e2 : (13968 / 10000 - 1 : ℝ) ^ 2 ≤ (c' - b') ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have e3 : (c - 4 / 5) ^ 2 ≤ (14007 / 10000 - 4 / 5 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith [e1, e2, e3]
