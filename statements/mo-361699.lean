import Mathlib

/-!
# When do signed square roots satisfy a second-order recurrence?

Source: https://mathoverflow.net/questions/361699. Indices start at zero.
For characteristic roots α,β of the prospective second-order recurrence
put r = α+β and s = −αβ. The three coefficients in the question then
become r²+s, s(r²+s), −s³. No distinct-root hypothesis is imposed.
-/
namespace OMA.S_mo_361699

def third {K : Type*} [CommRing K] (r s : K) (x : ℕ → K) := ∀ n,
  x (n+3) = (r^2+s)*x (n+2) + s*(r^2+s)*x (n+1) - s^3*x n

def second {K : Type*} [CommRing K] (r s : K) (y : ℕ → K) := ∀ n,
  y (n+2) = r*y (n+1)+s*y n

def defect {K : Type*} [CommRing K] (r s : K) (x : ℕ → K) (n : ℕ) :=
  (x (n+2)-r^2*x (n+1)-s^2*x n)^2 - 4*r^2*s^2*x n*x (n+1)

/-- Integral square roots of a period-three integer sequence. -/
def periodicRoot (n : ℕ) := if n%3=0 then 1 else if n%3=1 then 2 else 4

theorem main :
    (∀ (r s : ℂ) (x : ℕ → ℂ), third r s x → ∀ n,
      x (n+2) = (r^2+2*s)*x (n+1)-s^2*x n +
        (-s)^n*(x 2-(r^2+2*s)*x 1+s^2*x 0) ∧
      defect r s x n = (s^2)^n*defect r s x 0) ∧
    (∀ (r s : ℝ) (x : ℕ → ℝ), third r s x → 0≤x 0 → 0≤x 1 →
      ((∃ y : ℕ → ℝ, second r s y ∧ ∀ n, (y n)^2=x n) ↔ defect r s x 0=0)) ∧
    ((∀ n, periodicRoot (n+3)=periodicRoot n) ∧
      ¬∃ (r s : ℂ) (y : ℕ → ℂ), second r s y ∧ ∀ n, (y n)^2=(periodicRoot n:ℂ)^2) := by
  sorry

end OMA.S_mo_361699
