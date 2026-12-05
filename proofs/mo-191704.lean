import OMAStatements.S_mo_191704
import Mathlib

/-!
# A zero of the Wronskian need not be a zero of its derivative

Counterexample on `(0, 2)` with `q = 0`: `y₁(x) = x` solves `-y'' = 0 * y` and `y₂(x) = e^x`
solves `-y'' = (-1) y`. Their Wronskian is `W(x) = x e^x - e^x`, which vanishes at `x₀ = 1`,
while `W'(1) = e ≠ 0`. (In general `W' = (l₁ - l₂) y₁ y₂`.)
-/

open Set OMA.S_mo_191704 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_191704.main) := by
  intro h
  have e1 : deriv (fun x : ℝ => x) = fun _ => (1 : ℝ) := by
    funext x
    simp
  have s1 : IsSolution 0 2 (fun _ => 0) 0 (fun x : ℝ => x) := by
    intro x _
    rw [e1]
    refine ⟨hasDerivAt_id' x, ?_⟩
    simpa using hasDerivAt_const x (1 : ℝ)
  have s2 : IsSolution 0 2 (fun _ => 0) (-1) Real.exp := by
    intro x _
    rw [Real.deriv_exp]
    refine ⟨Real.hasDerivAt_exp x, ?_⟩
    simpa using Real.hasDerivAt_exp x
  have hW : wronskian (fun x : ℝ => x) Real.exp = fun x => x * Real.exp x - Real.exp x := by
    funext x
    simp [wronskian, Real.deriv_exp]
  have h0 : wronskian (fun x : ℝ => x) Real.exp 1 = 0 := by
    rw [hW]
    simp
  have h1 := h 0 2 (fun _ => 0) 0 (-1) (fun x : ℝ => x) Real.exp 1 continuousOn_const
    (by norm_num) s1 s2 ⟨by norm_num, by norm_num⟩ h0
  rw [hW] at h1
  have hd : HasDerivAt (fun x : ℝ => x * Real.exp x - Real.exp x)
      (1 * Real.exp 1 + 1 * Real.exp 1 - Real.exp 1) 1 :=
    ((hasDerivAt_id' (1 : ℝ)).mul (Real.hasDerivAt_exp 1)).sub (Real.hasDerivAt_exp 1)
  rw [hd.deriv] at h1
  have hpos := Real.exp_pos 1
  linarith
