import OMAReductions.R_oeis_a263979_R2_H3_R1_H2_R1
import Mathlib

/-!
Each of the three Gaussian Hecke harmonics has its own Mellin integral and
its own ten isolating intervals. This separates the degree 4, 8 and 12
certificates while retaining the exact square-lattice theta normalization.
-/

namespace OMA.R_oeis_a263979_R2_H3_R1_H2_R1_H1_R1

open scoped BigOperators Classical

/-- Ten sign changes for the harmonic theta series of degree 4. -/
def H1 : Prop :=
  let j : ℕ := 1
  let B : Fin 10 → ℕ := ![7536,9949,12103,15195,16763,18555,19806,21524,23796,25106]
  let T := (Set.Ioi (1:ℝ)).indicator fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  ∀ i : Fin 10, V (((B i:ℝ)-1)/1000) * V ((B i:ℝ)/1000) < 0

/-- Ten sign changes for the harmonic theta series of degree 8. -/
def H2 : Prop :=
  let j : ℕ := 2
  let B : Fin 10 → ℕ := ![4118,7400,11249,12785,15075,16129,19092,20439,22219,23550]
  let T := (Set.Ioi (1:ℝ)).indicator fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  ∀ i : Fin 10, V (((B i:ℝ)-1)/1000) * V ((B i:ℝ)/1000) < 0

/-- Ten sign changes for the harmonic theta series of degree 12. -/
def H3 : Prop :=
  let j : ℕ := 3
  let B : Fin 10 → ℕ := ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]
  let T := (Set.Ioi (1:ℝ)).indicator fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  ∀ i : Fin 10, V (((B i:ℝ)-1)/1000) * V ((B i:ℝ)/1000) < 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a263979_R2_H3_R1_H2_R1.H1 := by
  intro hfour height htwelve m
  fin_cases m
  · exact hfour
  · exact height
  · exact htwelve

end OMA.R_oeis_a263979_R2_H3_R1_H2_R1_H1_R1
