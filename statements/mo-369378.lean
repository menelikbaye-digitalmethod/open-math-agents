import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-!
MathOverflow 369378 asks for an integral analogue of a Ramanujan-type
regularization formula. This statement treats finite exponential polynomials
with real frequencies. The two imaginary-axis kernels combine to one for
positive arguments. See https://mathoverflow.net/questions/369378/.
-/

namespace OMA.S_mo_369378

/-- One basis term of a finite exponential polynomial. -/
noncomputable def term (n : ℕ) (a z : ℂ) : ℂ := z^n * Complex.exp (a*z)

/-- For nonzero `a` this antiderivative is an exponential times a polynomial. -/
noncomputable def primitive (a : ℂ) : ℕ → ℂ → ℂ
  | 0 => fun z => Complex.exp (a*z)/a
  | n+1 => fun z => (term (n+1) a z - ((n+1:ℕ):ℂ)*primitive a n z)/a

noncomputable def regularValue (n : ℕ) (a : ℝ) : ℂ :=
  if a = 0 then 0 else (-1:ℂ)^(n+1) * (n.factorial:ℂ) / (a:ℂ)^(n+1)

/-- The terms of the primitive that are removed at the positive real endpoint. -/
noncomputable def cutoffPart (n : ℕ) (a R : ℝ) : ℂ :=
  if 0 < a then primitive (a:ℂ) n (R:ℂ) else
    if a = 0 then (R:ℂ)^(n+1)/((n+1:ℕ):ℂ) else 0

/-- The combined imaginary-axis kernel with Abel damping. -/
noncomputable def axisKernel (f : ℂ → ℂ) (ε t : ℝ) : ℂ :=
  (Real.exp (-ε*t):ℂ) * (f (Complex.I*(t:ℂ)) - f (-Complex.I*(t:ℂ)))

noncomputable def axisAbel (f : ℂ → ℂ) (ε : ℝ) : ℂ :=
  (Complex.I/2) * ∫ t in Ioi (0:ℝ), axisKernel f ε t

noncomputable def expPolynomial {m : ℕ} (b : Fin m → ℂ) (d : Fin m → ℕ) (a : Fin m → ℝ) (z : ℂ) : ℂ :=
  ∑ j : Fin m, b j * term (d j) (a j:ℂ) z

/-- The pure negative power of the damping parameter at zero frequency. -/
noncomputable def abelPart (n : ℕ) (a ε : ℝ) : ℂ :=
  if a = 0 then (Complex.I/2) * (Complex.I^n - (-Complex.I)^n) * (n.factorial:ℂ) /
    (ε:ℂ)^(n+1) else 0

/-- Real-cutoff and imaginary-Abel finite parts agree for every finite exponential polynomial. -/
theorem main :
    (∀ u : ℝ, 0 < u → 1/(1-Real.exp (-u)) - 1/(Real.exp u-1) = 1) ∧
    (∀ (m : ℕ) (b : Fin m → ℂ) (d : Fin m → ℕ) (a : Fin m → ℝ),
      (∀ ε > 0, IntegrableOn (axisKernel (expPolynomial b d a) ε) (Ioi (0:ℝ))) ∧
      Tendsto (fun R => (∫ t in (0:ℝ)..R, expPolynomial b d a (t:ℂ)) -
        ∑ j, b j * cutoffPart (d j) (a j) R) atTop (𝓝 (∑ j, b j * regularValue (d j) (a j))) ∧
      Tendsto (fun ε => axisAbel (expPolynomial b d a) ε -
        ∑ j, b j * abelPart (d j) (a j) ε) (𝓝[>] 0) (𝓝 (∑ j, b j * regularValue (d j) (a j))) ∧
      ((∀ j, a j < 0) → IntegrableOn (fun t : ℝ => expPolynomial b d a (t:ℂ)) (Ioi (0:ℝ)) ∧
        (∫ t in Ioi (0:ℝ), expPolynomial b d a (t:ℂ)) = ∑ j, b j * regularValue (d j) (a j))) ∧
    Tendsto (axisAbel (term 0 1)) (𝓝[>] 0) (𝓝 (-1)) ∧
    (∀ ε > 0, axisAbel (term 1 0) ε = -((ε:ℂ)^2)⁻¹) := by
  sorry

end OMA.S_mo_369378
