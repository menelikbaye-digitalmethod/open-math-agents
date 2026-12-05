import OMAReductions.R_oeis_a263979_R1_H2_R1

/-!
For the three angular modes in Sondow's Gaussian-prime annulus, the
logarithmic derivative supplies a finite sum over rational prime powers.
The ramified, split and inert local factors give the three branches of
the summand. The two inputs are the existing Gaussian angular comparison and Euler estimates
from the original angular reduction, reused for the signed polynomial. Either positive Gaussian representative gives the same
cosine at a split prime. Removing higher powers leaves the positive
lattice sum, with a uniform error budget of 13/10000.
-/

namespace OMA.R_oeis_a263979_R1_H2_R1_H3_R1

open Finset
open scoped BigOperators Classical

/-- Uniform comparison of the prime-power moment with each of the three
positive-lattice moments. -/
def H1 : Prop :=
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
  let cap := ⌊Real.sqrt (2*Y)⌋₊
  let S := ((Icc 1 cap) ×ˢ (Icc 1 cap)).filter fun v : ℕ×ℕ =>
    (N v).Prime ∧ Y<(N v:ℝ) ∧ (N v:ℝ)<2*Y
  let w (v : ℕ×ℕ) :=
    let p : ℝ := N v
    max 0 ((Real.log p/p)*disk (max 0 (ρ p))/(4*h*D))
  let t (v : ℕ×ℕ) := ((v.1:ℝ)^4-6*(v.1:ℝ)^2*(v.2:ℝ)^2+(v.2:ℝ)^4) /
    ((v.1:ℝ)^2+(v.2:ℝ)^2)^2
  let L (j : ℕ) := ∑ v ∈ S, w v *
    (if j=1 then t v else if j=2 then 2*(t v)^2-1 else 4*(t v)^3-3*t v)
  ∀ j : ℕ, j=1 ∨ j=2 ∨ j=3 → |E j-L j| < 13/10000

/-- Uniform prime-power bounds for the three nonconstant Hecke modes. -/
def H2 : Prop :=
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
  |E 1| ≤ 1107/10000 ∧ |E 2| ≤ 1157/10000 ∧ |E 3| ≤ 1327/10000

private theorem transfer {E L a b : ℝ} (hE : |E| ≤ a)
    (hL : |E-L| < 13/10000) (hab : a + 13/10000 ≤ b) : |L| ≤ b := by
  have h := abs_add_le E (-(E-L))
  rw [show E + -(E-L) = L by ring,abs_neg] at h
  linarith

private theorem signed_bound {a b c : ℝ} (ha : |a|≤112/1000) (hb : |b|≤117/1000)
    (hc : |c|≤134/1000) : (9/16)*a-(1/2)*b+(1/4)*c ≤ 31/200 := by
  linarith only [(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hc).2]

theorem main : H1 → H2 → OMA.R_oeis_a263979_R1_H2_R1.H3 := by
  intro hcomp hbound n hn
  let Y : ℝ := 4*(n:ℝ)^2
  have hN : (1000000000000000000:ℝ)^2 ≤ (n:ℝ)^2 := by
    exact_mod_cast (Nat.pow_le_pow_left (show 1000000000000000000≤n by omega) 2)
  have hY : (8000000000:ℝ) ≤ Y := by dsimp [Y]; nlinarith only [hN]
  obtain ⟨h1,h2,h3⟩ := hbound Y hY
  have hL1 := transfer h1 (hcomp Y hY 1 (Or.inl rfl)) (b:=112/1000) (by norm_num)
  have hL2 := transfer h2 (hcomp Y hY 2 (Or.inr (Or.inl rfl))) (b:=117/1000) (by norm_num)
  have hL3 := transfer h3 (hcomp Y hY 3 (Or.inr (Or.inr rfl))) (b:=134/1000) (by norm_num)
  exact signed_bound hL1 hL2 hL3

end OMA.R_oeis_a263979_R1_H2_R1_H3_R1
