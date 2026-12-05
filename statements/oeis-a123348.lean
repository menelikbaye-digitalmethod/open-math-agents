import Mathlib

namespace OMA.S_oeis_a123348
open PowerSeries

abbrev Series := PowerSeries ℚ

/-- The order-two recurrence equivalent to Cyvin and Gutman's Binet formula. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | n+2 => 4*a (n+1)+2*a n

noncomputable def series : Series := PowerSeries.mk fun n => (a n:ℚ)

noncomputable def binet (n : ℕ) : ℝ :=
  3*((2+Real.sqrt 6)^n-(2-Real.sqrt 6)^n)/(2*Real.sqrt 6)

/-- One level of Gladkovskii's nested expression, from the innermost denominator out. -/
noncomputable def level (k : ℕ) (y : Series) : Series :=
  let t : Series := C ((4:ℚ)^k)
  let s : Series := C ((16:ℚ)^k)
  let b := 4*X*t+y⁻¹
  let c := 2*t-8*X*s*b⁻¹
  let d := 1+c⁻¹
  let e := 2*X*t-d⁻¹
  let f := t-2*X*s*e⁻¹
  1-f⁻¹

noncomputable def tail (y : Series) : ℕ → ℕ → Series
  | 0,_ => y
  | n+1,k => level k (tail y n (k+1))

noncomputable def headGF (y : Series) := (1-y)⁻¹-1

noncomputable def exactTail (k : ℕ) : Series :=
  (1+2*X)*(1-4*X^2)⁻¹+(X-1)*C (((4:ℚ)^k)⁻¹)*(1-X^2)⁻¹

/-- The nested generating function, including stabilization for every terminal
series of nonzero constant coefficient and the Binet formula identifying the sequence. -/
def Statement : Prop :=
  (∀ n, (a n:ℝ)=binet n) ∧
  (∀ k, exactTail k=level k (exactTail (k+1))) ∧
  headGF (exactTail 0)=series ∧
  series=3*X*(1-4*X-2*X^2)⁻¹ ∧
  (∀ (y : Series), constantCoeff y≠0 → ∀ k n depth, n<2*depth →
    coeff n (tail y depth k)=coeff n (exactTail k)) ∧
  (∀ (Q : ℕ → Series), (∀ k, constantCoeff (Q (k+1))≠0) →
    (∀ k, Q k=level k (Q (k+1))) → Q=exactTail) ∧
  ∀ (y : Series), constantCoeff y≠0 → ∀ n depth, n<2*depth →
    coeff n (headGF (tail y depth 0))=(a n:ℚ)

theorem main : Statement := by sorry

end OMA.S_oeis_a123348
