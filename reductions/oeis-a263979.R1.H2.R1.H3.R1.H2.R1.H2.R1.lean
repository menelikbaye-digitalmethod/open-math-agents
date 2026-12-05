import OMAReductions.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! Separate the quarter-grid bound and the three origin bounds. Statements and proof ingredients come from the verified R2 angular-moment argument. -/

namespace OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators Classical

/-- Quarter-grid upper bound in the three harmonics. -/
def H1 : Prop :=
  ∀ m : Fin 3,
  let j := m.val+1
  let B : Fin 3 → Fin 10 → ℕ := ![
    ![7536,9949,12103,15195,16763,18555,19806,21524,23796,25106],
    ![4118,7400,11249,12785,15075,16129,19092,20439,22219,23550],
    ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]]
  let F (x : ℝ) := ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let L (s : ℂ) := (Real.pi:ℂ)^(2*j)/4 * mellin F (s+(2*j:ℕ))
  let A (u : ℚ) : ℚ := ∑ x : Bool × Fin 10,
    let g : ℚ := B m x.2
    let d := if x.1 then max |u-g/1000| |u-(g-1)/1000| else u+g/1000
    (3/2) / (9/4 + d^2)
  let N := if j=1 then 101 else if j=2 then 95 else 87
  (∀ k : ℕ, k ≤ N → (logDeriv L ⟨2,(k:ℝ)/4⟩).re - (A ((k:ℚ)/4):ℝ) ≤ 13/10)

/-- Degree 4 origin bound. -/
def H2 : Prop :=
  let m : Fin 3 := 0
  let j := m.val+1
  let F (x : ℝ) := ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let L (s : ℂ) := (Real.pi:ℂ)^(2*j)/4 * mellin F (s+(2*j:ℕ))
  (logDeriv L 2).re ≤ (![273061437/1000000000,422400946/1000000000,889031909/1000000000] : Fin 3 → ℝ) m

/-- Degree 8 origin bound. -/
def H3 : Prop :=
  let m : Fin 3 := 1
  let j := m.val+1
  let F (x : ℝ) := ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let L (s : ℂ) := (Real.pi:ℂ)^(2*j)/4 * mellin F (s+(2*j:ℕ))
  (logDeriv L 2).re ≤ (![273061437/1000000000,422400946/1000000000,889031909/1000000000] : Fin 3 → ℝ) m

/-- Degree 12 origin bound. -/
def H4 : Prop :=
  let m : Fin 3 := 2
  let j := m.val+1
  let F (x : ℝ) := ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let L (s : ℂ) := (Real.pi:ℂ)^(2*j)/4 * mellin F (s+(2*j:ℕ))
  (logDeriv L 2).re ≤ (![273061437/1000000000,422400946/1000000000,889031909/1000000000] : Fin 3 → ℝ) m

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro grid a b c m
  refine ⟨grid m, ?_⟩
  fin_cases m
  · exact a
  · exact b
  · exact c

end OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H2_R1
