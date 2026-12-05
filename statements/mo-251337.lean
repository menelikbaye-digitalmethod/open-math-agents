import Mathlib

/-! # Paneitz-Branson operator and Q-curvature
https://mathoverflow.net/questions/251337

Pointwise formulation in conformal jet data. The Laplacian convention is
`Δ = div grad`, and the Schouten convention is `tr A = J`.
The fields are contractions in the original metric at any point.
-/
namespace OMA.S_mo_251337
noncomputable section
structure Jet where
  w : ℝ
  J : ℝ
  lapJ : ℝ
  normA : ℝ
  s : ℝ -- |dw|²
  t : ℝ -- Δw
  lapT : ℝ -- Δ²w
  normH : ℝ -- |Hess w|²
  AH : ℝ -- <A,Hess w>
  Avv : ℝ -- A(grad w,grad w)
  Hvv : ℝ -- Hess w(grad w,grad w)
  dJv : ℝ -- <dJ,dw>
  dTv : ℝ -- <d(Δw),dw>

/-- Bochner's identity with `Ric = (n-2)A + Jg`. -/
def lapS (n : ℝ) (x : Jet) : ℝ := 2 * (x.normH + x.dTv + (n-2)*x.Avv + x.J*x.s)
def qOriginal (n : ℝ) (x : Jet) : ℝ := -x.lapJ - 2*x.normA + n/2*x.J^2

/-- Expand `Δ²u + div((4A-(n-2)Jg)grad u) + (n-4)/2*Q*u` by the
product rule and contracted Bianchi identity, for `u = exp ((n-4)/2*w)`. -/
def paneitz (n : ℝ) (x : Jet) : ℝ :=
  let c := (n-4)/2
  let L := c*x.t+c^2*x.s
  Real.exp (c*x.w) * (c*x.lapT + c^2*lapS n x + 2*c^2*x.dTv + 4*c^3*x.Hvv + L^2 +
    4*(c*x.AH+c^2*x.Avv) - (n-2)*x.J*L + (6-n)*c*x.dJv + c*qOriginal n x)

def traceNew (n : ℝ) (x : Jet) : ℝ := x.J-x.t-(n-2)/2*x.s

def lapTraceNewScaled (n : ℝ) (x : Jet) : ℝ :=
  x.lapJ-x.lapT-(n-2)/2*lapS n x + (n-6)*(x.dJv-x.dTv-(n-2)*x.Hvv) -
    2*x.t*traceNew n x + (8-2*n)*x.s*traceNew n x

def normNewScaled (n : ℝ) (x : Jet) : ℝ :=
  x.normA+x.normH+n/4*x.s^2-2*x.AH+2*x.Avv-x.s*x.J-2*x.Hvv+x.s*x.t

/-- Expand `-Δ_h J_h - 2|A_h|²_h + n J_h²/2` using the second-order
conformal change laws for the Schouten tensor and the scalar Laplacian. -/
def qNew (n : ℝ) (x : Jet) : ℝ :=
  Real.exp (-4*x.w) * (-lapTraceNewScaled n x - 2*normNewScaled n x + n/2*(traceNew n x)^2)

theorem main : ∀ (n : ℕ), 3 ≤ n → n ≠ 4 → ∀ x : Jet,
  qNew (n : ℝ) x = 2/((n : ℝ)-4) *
    (Real.exp (((n : ℝ)-4)/2*x.w)) ^ (-((n : ℝ)+4)/((n : ℝ)-4)) * paneitz (n : ℝ) x := by sorry
end
end OMA.S_mo_251337
