import Mathlib

/-! Positive decimal prefixes are exactly the intervals [p·10^d,(p+1)·10^d).
The written zero has prefix zero. A052210 acquired its leading zero the day
after Lahoti's proposal, whose first term at the time was 1. -/
namespace OMA.S_oeis_a052210

def atScale (value pre t : ℤ) : Prop := pre*t ≤ value ∧ value < (pre+1)*t

def starts (value pre : ℕ) : Prop :=
  (0 < pre ∨ value=0) ∧ ∃ d : ℕ, atScale value pre ((10:ℤ)^d)

noncomputable def oddRoot (r : ℕ) : ℝ := Real.sqrt 10*(10^r:ℕ)
noncomputable def firstDecimal (x : ℝ) : ℤ := ⌊10*Int.fract x⌋

/-- The integer division is floor division, including for the negative numerator. -/
def bound (k c : ℤ) := k^2-c*k+c^2+(-c^3)/(k+c)

/-- For base s+m and leading block s+3m, this range is uniform once each
polynomial-division remainder is no larger than its divisor. -/
def Statement : Prop :=
  (∀ k : ℕ, starts (k^3) (k+2) ↔ k=4 ∨
    ∃ s : ℕ, 1 < s ∧ k=s+1 ∧ starts (s^3) s) ∧
  (∀ j : ℕ, starts ((10^j)^3) (10^j)) ∧
  (∀ r : ℕ, let x := oddRoot r; let m := ⌈x⌉₊
    (starts (m^3) m ↔ 5 ≤ firstDecimal x) ∧
    (starts (m^3) m ↔ (m:ℝ)-1/2 < x)) ∧
  (∀ s m d : ℕ, 0 < m → 8*m^3 ≤ s+3*m → (2*m+1)^3 ≤ s+3*m+1 →
    (atScale (((s:ℤ)+m)^3) (s+3*(m:ℤ)) (10^d) ↔
     (s:ℤ)^2-s+3*(m:ℤ)^2+3*m+1 ≤ 10^d ∧ (10:ℤ)^d < s^2+3*(m:ℤ)^2)) ∧
  (∀ k m d : ℕ, 0 < k →
    (atScale ((k:ℤ)^3) (k+2*(m:ℤ)) (10^d) ↔
      bound k (2*m+1) < 10^d ∧ (10:ℤ)^d ≤ bound k (2*m)))

theorem main : Statement := by sorry
end OMA.S_oeis_a052210
