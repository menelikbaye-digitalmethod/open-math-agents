import OMAReductions.R_oeis_a263979_R1_H2_R1

/-!
At angular mode zero the ramified local factor contributes once, each split
prime contributes twice, and an inert prime contributes twice at even
exponents. The finite comparison and analytic Euler bound are independent.
-/

namespace OMA.R_oeis_a263979_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators Classical

/-- The prime-power moment exceeds the lattice moment by less than the
allowance for higher prime powers. -/
def H1 : Prop :=
  ∀ Y : ℝ, 10^35 ≤ Y →
    let h := Real.log 2/2
    let b : ℝ := 13/2
    let D := (b*Real.cosh b-Real.sinh b)/b^3
    let ρ (n : ℝ) := 1-(Real.log (n/(Real.sqrt 2*Y))/h)^2
    let disk (r : ℝ) := r * ∑' k : ℕ,
      ((b^2/4)*r)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))
    let A := ((Icc 2 ⌊2*Y⌋₊) ×ˢ (Icc 1 ⌊2*Y⌋₊)).filter fun e : ℕ×ℕ =>
      e.1.Prime ∧ Y<(e.1:ℝ)^e.2 ∧ (e.1:ℝ)^e.2<2*Y
    let E := ∑ e ∈ A,
      let p := e.1
      let k := e.2
      (disk (ρ (p^k:ℕ))/(4*h*D)/(p:ℝ)^k)*Real.log p *
        (if p=2 then 1 else if p%4=1 then 2 else if Even k then 2 else 0)
    let N (v : ℕ×ℕ) := v.1^2+v.2^2
    let cap := ⌊Real.sqrt (2*Y)⌋₊
    let S := ((Icc 1 cap) ×ˢ (Icc 1 cap)).filter fun v : ℕ×ℕ =>
      (N v).Prime ∧ Y<(N v:ℝ) ∧ (N v:ℝ)<2*Y
    let w (v : ℕ×ℕ) :=
      let p : ℝ := N v
      max 0 ((Real.log p/p)*disk (max 0 (ρ p))/(4*h*D))
    E - (∑ v ∈ S, w v) < 13/10000

/-- The principal residue supplies a lower bound for the weighted sum over
Gaussian prime-power norms. -/
def H2 : Prop :=
  (∀ z : ℂ, 17/20 < z.re → z.re < 1 → 0 ≤ z.im → z.im ≤ 35 →
    riemannZeta z * DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) z ≠ 0) →
  ∀ Y : ℝ, 10^35 ≤ Y →
    let h := Real.log 2/2
    let b : ℝ := 13/2
    let D := (b*Real.cosh b-Real.sinh b)/b^3
    let ρ (n : ℝ) := 1-(Real.log (n/(Real.sqrt 2*Y))/h)^2
    let disk (r : ℝ) := r * ∑' k : ℕ,
      ((b^2/4)*r)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))
    let A := ((Icc 2 ⌊2*Y⌋₊) ×ˢ (Icc 1 ⌊2*Y⌋₊)).filter fun e : ℕ×ℕ =>
      e.1.Prime ∧ Y<(e.1:ℝ)^e.2 ∧ (e.1:ℝ)^e.2<2*Y
    747/1000 ≤ ∑ e ∈ A,
      let p := e.1
      let k := e.2
      (disk (ρ (p^k:ℕ))/(4*h*D)/(p:ℝ)^k)*Real.log p *
        (if p=2 then 1 else if p%4=1 then 2 else if Even k then 2 else 0)

theorem main : H1 → H2 → OMA.R_oeis_a263979_R1_H2_R1.H2 := by
  intro hcomp hbound rect Y hY
  have hc := hcomp Y hY
  have hb := hbound rect Y hY
  dsimp only at hc hb ⊢
  linarith only [hc,hb]

end OMA.R_oeis_a263979_R1_H2_R1_H2_R1
