import OMAStatements.S_oeis_a003273
import Mathlib

/-! Tunnell's signed eta-theta coefficient, the central L-value, and a rational
triangle. The formal series are the two parity normalizations in J. B. Tunnell,
Inventiones Mathematicae 72 (1983), 323–334. The half-integral-weight
coefficient uses the unary theta series of index two in the odd case and of
index four at half the index in the even case. -/
namespace OMA.R_oeis_a003273_R1

open OMA.S_oeis_a003273 PowerSeries
open scoped PowerSeries.WithPiTopology

theorem triangle_of_point {k : ℕ} (hk : 0 < k) (x y : ℚ)
    (hy : y≠0) (he : y^2=x^3-(k:ℚ)^2*x) : IsCongruent k := by
  let a := (x^2-(k:ℚ)^2)/y
  let b := 2*(k:ℚ)*x/y
  let c := (x^2+(k:ℚ)^2)/y
  have hyp : x*(x^2-(k:ℚ)^2)=y^2 := by rw [he]; ring
  have hab : a*b/2=k := calc
    _ = k*(x*(x^2-(k:ℚ)^2))/y^2 := by dsimp [a,b]; ring
    _ = k := by rw [hyp]; field_simp
  have hkq : (0:ℚ)<k := by exact_mod_cast hk
  have hpos : 0<a*b := by linarith only [hab,hkq]
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hpos.ne'
  refine ⟨|a|,|b|,c,abs_pos.mpr ha,abs_pos.mpr hb,?_,?_⟩
  · rw [sq_abs,sq_abs]
    dsimp [a,b,c]
    ring
  · rw [← abs_mul,abs_of_pos hpos,hab]

/-- The finite boxes give exactly twice the signed Fourier coefficient. -/
def H1 : Prop := ∀ k : ℕ, Squarefree k →
  let X : PowerSeries ℤ := PowerSeries.X
  let eta := X * ((∏' j : ℕ, (1-X^(8*(j+1)))) * (∏' j : ℕ, (1-X^(16*(j+1)))))
  let theta : PowerSeries ℤ := ∑' x : ℤ,
    PowerSeries.monomial ((if Odd k then 2 else 4)*x.natAbs^2) (1:ℤ)
  let b := PowerSeries.coeff (if Odd k then k else k/2) (eta*theta)
  let difference : ℤ := if Odd k then
    2 * (reps k 2 1 32 : ℤ) - reps k 2 1 8
    else 2 * (reps k 8 2 64 : ℤ) - reps k 8 2 16
  difference = 2 * b

/-- The vanishing implication of Tunnell's central-value formula. -/
def H2 : Prop := ∀ k : ℕ, Squarefree k →
  let X : PowerSeries ℤ := PowerSeries.X
  let eta := X * ((∏' j : ℕ, (1-X^(8*(j+1)))) * (∏' j : ℕ, (1-X^(16*(j+1)))))
  let theta : PowerSeries ℤ := ∑' x : ℤ,
    PowerSeries.monomial ((if Odd k then 2 else 4)*x.natAbs^2) (1:ℤ)
  let b := PowerSeries.coeff (if Odd k then k else k/2) (eta*theta)
  let X₂ : Polynomial ℤ := Polynomial.X
  let a : ℕ → ℤ := fun m ↦ jacobiSym k m *
    (X₂ * ∏ j ∈ Finset.Icc 1 m, ((1-X₂^(4*j))^2 * (1-X₂^(8*j))^2)).coeff m
  let cont : (ℂ → ℂ) → Prop := fun L ↦ Differentiable ℂ L ∧
    ∀ s : ℂ, 2 < s.re → L s = LSeries (fun m ↦ (a m : ℂ)) s
  b = 0 → ∃ L : ℂ → ℂ, cont L ∧ L 1 = 0

/-- The converse rank-zero input for the congruent-number twists. -/
def H3 : Prop := ∀ k : ℕ, Squarefree k →
  let X₂ : Polynomial ℤ := Polynomial.X
  let a : ℕ → ℤ := fun m ↦ jacobiSym k m *
    (X₂ * ∏ j ∈ Finset.Icc 1 m, ((1-X₂^(4*j))^2 * (1-X₂^(8*j))^2)).coeff m
  let cont : (ℂ → ℂ) → Prop := fun L ↦ Differentiable ℂ L ∧
    ∀ s : ℂ, 2 < s.re → L s = LSeries (fun m ↦ (a m : ℂ)) s
  ∀ L : ℂ → ℂ, cont L → L 1 = 0 →
    ∃ x y : ℚ, y ≠ 0 ∧ y^2 = x^3 - (k:ℚ)^2*x

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a003273.main := by
  intro h₁ h₂ h₃ k hk hs hbox
  have hc := h₁ k hs
  have hdiff : (if Odd k then 2*(reps k 2 1 32 : ℤ)-reps k 2 1 8
      else 2*(reps k 8 2 64 : ℤ)-reps k 8 2 16) = 0 := by
    by_cases h : Odd k <;> simp only [TunnellCondition,h,if_true,if_false] at hbox ⊢ <;> omega
  dsimp only at hc
  rw [hdiff] at hc
  obtain ⟨L,hL,hzero⟩ := h₂ k hs ((mul_eq_zero.mp hc.symm).resolve_left (by decide))
  obtain ⟨x,y,hy,he⟩ := h₃ k hs L hL hzero
  exact triangle_of_point hk x y hy he

end OMA.R_oeis_a003273_R1
