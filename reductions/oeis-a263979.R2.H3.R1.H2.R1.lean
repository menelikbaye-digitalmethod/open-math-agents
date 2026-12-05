import OMAReductions.R_oeis_a263979_R2_H3_R1
import Mathlib

/-!
A finite group of sign changes locates ten critical-line zeros for each of
three Gaussian Hecke functions. Each interval has width 1/1000. The left
and right values are real parts of the upper Mellin integral of the
harmonic theta function on the square lattice. The second hypothesis
propagates these observations to the annular Euler sum, mode by mode.
-/

namespace OMA.R_oeis_a263979_R2_H3_R1_H2_R1

open Finset
open scoped BigOperators Classical

/-- The thirty critical-line sign changes, grouped by harmonic degree. -/
def H1 : Prop :=
  ∀ m : Fin 3,
  let j := m.val+1
  let B : Fin 3 → Fin 10 → ℕ := ![
    ![7536,9949,12103,15195,16763,18555,19806,21524,23796,25106],
    ![4118,7400,11249,12785,15075,16129,19092,20439,22219,23550],
    ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]]
  let T := (Set.Ioi (1:ℝ)).indicator fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  ∀ i : Fin 10, V (((B m i:ℝ)-1)/1000) * V ((B m i:ℝ)/1000) < 0

/-- For each individual harmonic, the ten observed sign changes suffice
for its annular rational-prime-power estimate at every large scale. -/
def H2 : Prop :=
  ∀ m : Fin 3,
  let j := m.val+1
  let B : Fin 3 → Fin 10 → ℕ := ![
    ![7536,9949,12103,15195,16763,18555,19806,21524,23796,25106],
    ![4118,7400,11249,12785,15075,16129,19092,20439,22219,23550],
    ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]]
  let T := (Set.Ioi (1:ℝ)).indicator fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  (∀ i : Fin 10, V (((B m i:ℝ)-1)/1000) * V ((B m i:ℝ)/1000) < 0) →
  ∀ Y : ℝ, 8000000000 ≤ Y →
  let h := Real.log 2 / 2
  let b : ℝ := 13/2
  let D := (b*Real.cosh b-Real.sinh b)/b^3
  let ρ (p : ℝ) := 1-(Real.log (p/(Real.sqrt 2*Y))/h)^2
  let disk (r : ℝ) := r * ∑' k : ℕ,
    ((b^2/4)*r)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))
  let N (v : ℕ×ℕ) := v.1^2+v.2^2
  let θ (p : ℕ) :=
    let v := if hv : ∃ v : ℕ×ℕ, 0<v.1 ∧ 0<v.2 ∧ N v=p then Classical.choose hv else (0,0)
    (⟨v.1,v.2⟩ : ℂ).arg
  let A := ((Icc 2 ⌊2*Y⌋₊) ×ˢ (Icc 1 ⌊2*Y⌋₊)).filter fun e : ℕ×ℕ =>
    e.1.Prime ∧ Y<(e.1:ℝ)^e.2 ∧ (e.1:ℝ)^e.2<2*Y
  let E (j : ℕ) := ∑ e ∈ A,
    let p := e.1
    let k := e.2
    let u := (p^k:ℕ)
    (disk (ρ u)/(4*h*D)/(p:ℝ)^k)*Real.log p *
      (if p=2 then (-1:ℝ)^(j*k) else if p%4=1 then 2*Real.cos ((4:ℝ)*j*k*θ p)
       else if Even k then 2 else 0)
  |E j| ≤ (![1107/10000,1157/10000,1327/10000] : Fin 3 → ℝ) m

theorem main : H1 → H2 → OMA.R_oeis_a263979_R2_H3_R1.H2 := by
  intro hsign hmoment Y hY
  exact ⟨hmoment 0 (hsign 0) Y hY, hmoment 1 (hsign 1) Y hY,
    hmoment 2 (hsign 2) Y hY⟩

end OMA.R_oeis_a263979_R2_H3_R1_H2_R1
