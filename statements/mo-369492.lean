import Mathlib

/-! Eigenvalues of spherical function on SL(2,R)
https://mathoverflow.net/questions/369492 -/

namespace OMA.S_mo_369492

open Matrix
noncomputable section

def slBasis : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![1,0;0,-1], !![0,1;0,0], !![0,0;1,0]]

def adMatrix (X : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => let C := X * slBasis j - slBasis j * X
             ![C 0 0, C 0 1, C 1 0] i

def killing (X Y : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (adMatrix X * adMatrix Y).trace

def orbitTangent (X : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  (X 0 1 + X 1 0 : ℝ) + (X 0 0 - X 1 1 : ℝ) * Complex.I

def hyperbolicAtI (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

def H := slBasis 0

def hypRadial (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv (deriv f) r + ((Real.cosh r / Real.sinh r : ℝ) : ℂ) * deriv f r

def killRadial (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  (1 / (killing H H : ℂ)) *
    (deriv (deriv F) t + 2 * ((Real.cosh (2*t) / Real.sinh (2*t) : ℝ) : ℂ) * deriv F t)

def killEigen (l : ℝ) : ℝ := -(1^2 + l^2) / killing H H

theorem main :
    (∀ a b c d : ℝ,
      killing !![a,b;b,-a] !![c,d;d,-c] =
        2 * hyperbolicAtI (orbitTangent !![a,b;b,-a]) (orbitTangent !![c,d;d,-c])) ∧
    killing H H = 8 ∧
    (∀ f : ℝ → ℂ, ∀ t : ℝ,
      killRadial (fun x => f (2*x)) t = (1/2 : ℂ) * hypRadial f (2*t)) ∧
    (∀ l : ℝ, killEigen l = -(1+l^2)/8 ∧
      2 * killEigen l = -(1/4 + (l/2)^2)) ∧
    (∀ t : ℝ, (Complex.I * ((t/2 : ℝ) : ℂ) + 1/2) *
      (Complex.I * ((t/2 : ℝ) : ℂ) - 1/2) = (2 * killEigen t : ℝ)) := by sorry

end
end OMA.S_mo_369492
