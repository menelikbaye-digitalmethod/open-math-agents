import OMAReductions.R_oeis_a263979_R2_H3_R1_H2_R1
import Mathlib

/-! The three Hecke functions have finitely many acknowledged zeros at low height.
The first step derives low-zero localization and a bound on the remaining logarithmic
derivative from the ten sign changes for each harmonic. The second uses these
spectral data to bound the weighted prime-power sum. -/

namespace OMA.R_oeis_a263979_R2_H3_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators Classical

/-- Locate the low zeros and bound the residual mass at 2. -/
def H1 : Prop :=
  ∀ m : Fin 3,
  let j := m.val+1
  let B : Fin 3 → Fin 10 → ℕ := ![
    ![7536,9949,12103,15195,16763,18555,19806,21524,23796,25106],
    ![4118,7400,11249,12785,15075,16129,19092,20439,22219,23550],
    ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]]
  let F (x : ℝ) := ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let T := (Set.Ioi (1:ℝ)).indicator F
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  (∀ i : Fin 10, V (((B m i:ℝ)-1)/1000) * V ((B m i:ℝ)/1000) < 0) →
  let L (s : ℂ) := (Real.pi:ℂ)^(2*j)/4 * mellin F (s+(2*j:ℕ))
  let T : ℝ := (![251056/10000,235498/10000,217417/10000] : Fin 3 → ℝ) m
  let R : ℝ := (![117/1000,122/1000,126/1000] : Fin 3 → ℝ) m
  ((∀ z : ℂ, L z=0 → |z.im|<T → z.re=1/2) ∧
    ∃ K : Finset ℝ, K.card≤20 ∧ (∀ t∈K, |t|≤26 ∧ L ⟨1/2,t⟩=0) ∧
      (logDeriv L 2).re - ∑ t ∈ K, (3/2)/((3/2)^2+t^2) ≤ R)

/-- The low-zero and mass estimates control the Euler sum uniformly in the annulus. -/
def H2 : Prop :=
  ∀ m : Fin 3,
  let j := m.val+1
  let F (x : ℝ) := ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let L (s : ℂ) := (Real.pi:ℂ)^(2*j)/4 * mellin F (s+(2*j:ℕ))
  let T : ℝ := (![251056/10000,235498/10000,217417/10000] : Fin 3 → ℝ) m
  let R : ℝ := (![117/1000,122/1000,126/1000] : Fin 3 → ℝ) m
  ((∀ z : ℂ, L z=0 → |z.im|<T → z.re=1/2) ∧
    ∃ K : Finset ℝ, K.card≤20 ∧ (∀ t∈K, |t|≤26 ∧ L ⟨1/2,t⟩=0) ∧
      (logDeriv L 2).re - ∑ t ∈ K, (3/2)/((3/2)^2+t^2) ≤ R) →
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

theorem main : H1 → H2 → OMA.R_oeis_a263979_R2_H3_R1_H2_R1.H2 := by
  intro h₁ h₂ m
  dsimp only
  intro h Y hY
  exact h₂ m (h₁ m h) Y hY

end OMA.R_oeis_a263979_R2_H3_R1_H2_R1_H2_R1
