import OMAReductions.R_oeis_a263979_R2_H2_R1

namespace OMA.R_oeis_a263979_R2_H2_R1_H2_R2

open Finset ZMod
open scoped BigOperators Classical

/-- A finite family of verified critical-line zeros provides a lower mass at 8. -/
def H1 : Prop :=
  ∃ S : Finset ℝ,
    (∀ t ∈ S, (0:ℝ) < t ∧ t ≤ 1536 ∧
      riemannZeta ⟨1/2,t⟩ * DirichletCharacter.LFunction
        (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) ⟨1/2,t⟩ = 0) ∧
    (S.filter (· < 22)).card ≤ 8 ∧
    (11112158070/10000000000:ℝ) ≤ ∑ t ∈ S, 15/(225/4+t^2)

/-- Transfer the mass lower bound to the zero-mode Euler moment. -/
def H2 : Prop :=
  (∃ S : Finset ℝ,
    (∀ t ∈ S, (0:ℝ) < t ∧ t ≤ 1536 ∧
      riemannZeta ⟨1/2,t⟩ * DirichletCharacter.LFunction
        (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) ⟨1/2,t⟩ = 0) ∧
    (S.filter (· < 22)).card ≤ 8 ∧
    (11112158070/10000000000:ℝ) ≤ ∑ t ∈ S, 15/(225/4+t^2)) →
  ∀ Y : ℝ, 8000000000 ≤ Y →
    let h := Real.log 2/2
    let b : ℝ := 13/2
    let D := (b*Real.cosh b-Real.sinh b)/b^3
    let ρ (n : ℝ) := 1-(Real.log (n/(Real.sqrt 2*Y))/h)^2
    let disk (r : ℝ) := r * ∑' k : ℕ,
      ((b^2/4)*r)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))
    let A := ((Icc 2 ⌊2*Y⌋₊) ×ˢ (Icc 1 ⌊2*Y⌋₊)).filter fun e : ℕ×ℕ =>
      e.1.Prime ∧ Y<(e.1:ℝ)^e.2 ∧ (e.1:ℝ)^e.2<2*Y
    9963/10000 ≤ ∑ e ∈ A,
      let p := e.1
      let k := e.2
      (disk (ρ (p^k:ℕ))/(4*h*D)/(p:ℝ)^k)*Real.log p *
        (if p=2 then 1 else if p%4=1 then 2 else if Even k then 2 else 0)

theorem main : H1 → H2 → OMA.R_oeis_a263979_R2_H2_R1.H2 := by
  intro hmass htransfer
  exact htransfer hmass

end OMA.R_oeis_a263979_R2_H2_R1_H2_R2
