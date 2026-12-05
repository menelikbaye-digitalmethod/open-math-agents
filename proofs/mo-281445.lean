import OMAStatements.S_mo_281445

namespace OMA.D_mo_281445
open OMA.S_mo_281445

/-- Entry (1,1) of the integer intertwiner N(X) = ab X + b A X A1 + a B X B1 - A B X A1 B1. -/
def N11 (f g u v : BQF) (x11 x12 x21 x22 : ℤ) : ℤ :=
  16*f.c₀*f.c₂*g.c₀*g.c₂*x11 - 8*f.c₀*f.c₂*g.c₀*v.c₁*x21 + 16*f.c₀*f.c₂*g.c₀*v.c₂*x22 - 4*f.c₀*f.c₂*g.c₁^2*x11 - 4*f.c₀*f.c₂*g.c₁*v.c₁*x11 + 8*f.c₀*f.c₂*g.c₁*v.c₂*x12 - 8*f.c₀*g.c₀*g.c₂*u.c₁*x21 + 16*f.c₀*g.c₀*g.c₂*u.c₂*x22 + 2*f.c₀*g.c₁^2*u.c₁*x21 - 4*f.c₀*g.c₁^2*u.c₂*x22 - 8*f.c₀*g.c₁*u.c₀*v.c₂*x21 + 2*f.c₀*g.c₁*u.c₁*v.c₁*x21 + 4*f.c₀*g.c₁*u.c₁*v.c₂*x22 - 4*f.c₀*g.c₁*u.c₂*v.c₁*x22 - 16*f.c₀*g.c₂*u.c₀*v.c₂*x11 + 4*f.c₀*g.c₂*u.c₁*v.c₁*x11 + 8*f.c₀*g.c₂*u.c₁*v.c₂*x12 - 8*f.c₀*g.c₂*u.c₂*v.c₁*x12 - 4*f.c₁^2*g.c₀*g.c₂*x11 + 2*f.c₁^2*g.c₀*v.c₁*x21 - 4*f.c₁^2*g.c₀*v.c₂*x22 + f.c₁^2*g.c₁^2*x11 + f.c₁^2*g.c₁*v.c₁*x11 - 2*f.c₁^2*g.c₁*v.c₂*x12 - 4*f.c₁*g.c₀*g.c₂*u.c₁*x11 + 8*f.c₁*g.c₀*g.c₂*u.c₂*x12 + 8*f.c₁*g.c₀*u.c₀*v.c₂*x21 - 2*f.c₁*g.c₀*u.c₁*v.c₁*x21 - 4*f.c₁*g.c₀*u.c₁*v.c₂*x22 + 4*f.c₁*g.c₀*u.c₂*v.c₁*x22 + f.c₁*g.c₁^2*u.c₁*x11 - 2*f.c₁*g.c₁^2*u.c₂*x12 + 4*f.c₁*g.c₁*u.c₀*v.c₂*x11 - f.c₁*g.c₁*u.c₁*v.c₁*x11 - 2*f.c₁*g.c₁*u.c₁*v.c₂*x12 + 2*f.c₁*g.c₁*u.c₂*v.c₁*x12

/-- Entry (1,2) of the integer intertwiner N(X) = ab X + b A X A1 + a B X B1 - A B X A1 B1. -/
def N12 (f g u v : BQF) (x11 x12 x21 x22 : ℤ) : ℤ :=
  16*f.c₀*f.c₂*g.c₀*g.c₂*x12 - 16*f.c₀*f.c₂*g.c₀*v.c₀*x21 + 8*f.c₀*f.c₂*g.c₀*v.c₁*x22 - 4*f.c₀*f.c₂*g.c₁^2*x12 - 8*f.c₀*f.c₂*g.c₁*v.c₀*x11 + 4*f.c₀*f.c₂*g.c₁*v.c₁*x12 - 16*f.c₀*g.c₀*g.c₂*u.c₀*x21 + 8*f.c₀*g.c₀*g.c₂*u.c₁*x22 + 4*f.c₀*g.c₁^2*u.c₀*x21 - 2*f.c₀*g.c₁^2*u.c₁*x22 - 4*f.c₀*g.c₁*u.c₀*v.c₁*x21 + 4*f.c₀*g.c₁*u.c₁*v.c₀*x21 + 2*f.c₀*g.c₁*u.c₁*v.c₁*x22 - 8*f.c₀*g.c₁*u.c₂*v.c₀*x22 - 8*f.c₀*g.c₂*u.c₀*v.c₁*x11 + 8*f.c₀*g.c₂*u.c₁*v.c₀*x11 + 4*f.c₀*g.c₂*u.c₁*v.c₁*x12 - 16*f.c₀*g.c₂*u.c₂*v.c₀*x12 - 4*f.c₁^2*g.c₀*g.c₂*x12 + 4*f.c₁^2*g.c₀*v.c₀*x21 - 2*f.c₁^2*g.c₀*v.c₁*x22 + f.c₁^2*g.c₁^2*x12 + 2*f.c₁^2*g.c₁*v.c₀*x11 - f.c₁^2*g.c₁*v.c₁*x12 - 8*f.c₁*g.c₀*g.c₂*u.c₀*x11 + 4*f.c₁*g.c₀*g.c₂*u.c₁*x12 + 4*f.c₁*g.c₀*u.c₀*v.c₁*x21 - 4*f.c₁*g.c₀*u.c₁*v.c₀*x21 - 2*f.c₁*g.c₀*u.c₁*v.c₁*x22 + 8*f.c₁*g.c₀*u.c₂*v.c₀*x22 + 2*f.c₁*g.c₁^2*u.c₀*x11 - f.c₁*g.c₁^2*u.c₁*x12 + 2*f.c₁*g.c₁*u.c₀*v.c₁*x11 - 2*f.c₁*g.c₁*u.c₁*v.c₀*x11 - f.c₁*g.c₁*u.c₁*v.c₁*x12 + 4*f.c₁*g.c₁*u.c₂*v.c₀*x12

/-- Entry (2,1) of the integer intertwiner N(X) = ab X + b A X A1 + a B X B1 - A B X A1 B1. -/
def N21 (f g u v : BQF) (x11 x12 x21 x22 : ℤ) : ℤ :=
  16*f.c₀*f.c₂*g.c₀*g.c₂*x21 - 4*f.c₀*f.c₂*g.c₁^2*x21 + 4*f.c₀*f.c₂*g.c₁*v.c₁*x21 - 8*f.c₀*f.c₂*g.c₁*v.c₂*x22 + 8*f.c₀*f.c₂*g.c₂*v.c₁*x11 - 16*f.c₀*f.c₂*g.c₂*v.c₂*x12 - 4*f.c₁^2*g.c₀*g.c₂*x21 + f.c₁^2*g.c₁^2*x21 - f.c₁^2*g.c₁*v.c₁*x21 + 2*f.c₁^2*g.c₁*v.c₂*x22 - 2*f.c₁^2*g.c₂*v.c₁*x11 + 4*f.c₁^2*g.c₂*v.c₂*x12 + 4*f.c₁*g.c₀*g.c₂*u.c₁*x21 - 8*f.c₁*g.c₀*g.c₂*u.c₂*x22 - f.c₁*g.c₁^2*u.c₁*x21 + 2*f.c₁*g.c₁^2*u.c₂*x22 + 4*f.c₁*g.c₁*u.c₀*v.c₂*x21 - f.c₁*g.c₁*u.c₁*v.c₁*x21 - 2*f.c₁*g.c₁*u.c₁*v.c₂*x22 + 2*f.c₁*g.c₁*u.c₂*v.c₁*x22 + 8*f.c₁*g.c₂*u.c₀*v.c₂*x11 - 2*f.c₁*g.c₂*u.c₁*v.c₁*x11 - 4*f.c₁*g.c₂*u.c₁*v.c₂*x12 + 4*f.c₁*g.c₂*u.c₂*v.c₁*x12 + 8*f.c₂*g.c₀*g.c₂*u.c₁*x11 - 16*f.c₂*g.c₀*g.c₂*u.c₂*x12 - 16*f.c₂*g.c₀*u.c₀*v.c₂*x21 + 4*f.c₂*g.c₀*u.c₁*v.c₁*x21 + 8*f.c₂*g.c₀*u.c₁*v.c₂*x22 - 8*f.c₂*g.c₀*u.c₂*v.c₁*x22 - 2*f.c₂*g.c₁^2*u.c₁*x11 + 4*f.c₂*g.c₁^2*u.c₂*x12 - 8*f.c₂*g.c₁*u.c₀*v.c₂*x11 + 2*f.c₂*g.c₁*u.c₁*v.c₁*x11 + 4*f.c₂*g.c₁*u.c₁*v.c₂*x12 - 4*f.c₂*g.c₁*u.c₂*v.c₁*x12

/-- Entry (2,2) of the integer intertwiner N(X) = ab X + b A X A1 + a B X B1 - A B X A1 B1. -/
def N22 (f g u v : BQF) (x11 x12 x21 x22 : ℤ) : ℤ :=
  16*f.c₀*f.c₂*g.c₀*g.c₂*x22 - 4*f.c₀*f.c₂*g.c₁^2*x22 + 8*f.c₀*f.c₂*g.c₁*v.c₀*x21 - 4*f.c₀*f.c₂*g.c₁*v.c₁*x22 + 16*f.c₀*f.c₂*g.c₂*v.c₀*x11 - 8*f.c₀*f.c₂*g.c₂*v.c₁*x12 - 4*f.c₁^2*g.c₀*g.c₂*x22 + f.c₁^2*g.c₁^2*x22 - 2*f.c₁^2*g.c₁*v.c₀*x21 + f.c₁^2*g.c₁*v.c₁*x22 - 4*f.c₁^2*g.c₂*v.c₀*x11 + 2*f.c₁^2*g.c₂*v.c₁*x12 + 8*f.c₁*g.c₀*g.c₂*u.c₀*x21 - 4*f.c₁*g.c₀*g.c₂*u.c₁*x22 - 2*f.c₁*g.c₁^2*u.c₀*x21 + f.c₁*g.c₁^2*u.c₁*x22 + 2*f.c₁*g.c₁*u.c₀*v.c₁*x21 - 2*f.c₁*g.c₁*u.c₁*v.c₀*x21 - f.c₁*g.c₁*u.c₁*v.c₁*x22 + 4*f.c₁*g.c₁*u.c₂*v.c₀*x22 + 4*f.c₁*g.c₂*u.c₀*v.c₁*x11 - 4*f.c₁*g.c₂*u.c₁*v.c₀*x11 - 2*f.c₁*g.c₂*u.c₁*v.c₁*x12 + 8*f.c₁*g.c₂*u.c₂*v.c₀*x12 + 16*f.c₂*g.c₀*g.c₂*u.c₀*x11 - 8*f.c₂*g.c₀*g.c₂*u.c₁*x12 - 8*f.c₂*g.c₀*u.c₀*v.c₁*x21 + 8*f.c₂*g.c₀*u.c₁*v.c₀*x21 + 4*f.c₂*g.c₀*u.c₁*v.c₁*x22 - 16*f.c₂*g.c₀*u.c₂*v.c₀*x22 - 4*f.c₂*g.c₁^2*u.c₀*x11 + 2*f.c₂*g.c₁^2*u.c₁*x12 - 4*f.c₂*g.c₁*u.c₀*v.c₁*x11 + 4*f.c₂*g.c₁*u.c₁*v.c₀*x11 + 2*f.c₂*g.c₁*u.c₁*v.c₁*x12 - 8*f.c₂*g.c₁*u.c₂*v.c₀*x12

/-- `M = (t1 t2; t3 t4)` intertwines `M_q` and `M_r`: `M_q * M = M * M_r`, entrywise. -/
def Inter (q r : BQF) (t1 t2 t3 t4 : ℤ) : Prop :=
  2*q.c₀*t3 + q.c₁*t1 = r.c₁*t1 - 2*r.c₂*t2 ∧
  2*q.c₀*t4 + q.c₁*t2 = 2*r.c₀*t1 - r.c₁*t2 ∧
  -q.c₁*t3 - 2*q.c₂*t1 = r.c₁*t3 - 2*r.c₂*t4 ∧
  -q.c₁*t4 - 2*q.c₂*t2 = 2*r.c₀*t3 - r.c₁*t4

theorem inter_A (f g u v : BQF) (x11 x12 x21 x22 : ℤ)
    (hdu : u.c₁ ^ 2 - 4 * u.c₂ * u.c₀ = f.c₁ ^ 2 - 4 * f.c₂ * f.c₀)
    (huv : 2 * u.c₂ * v.c₀ - u.c₁ * v.c₁ + 2 * u.c₀ * v.c₂ = 0) :
    Inter f u (N11 f g u v x11 x12 x21 x22) (N12 f g u v x11 x12 x21 x22) (N21 f g u v x11 x12 x21 x22) (N22 f g u v x11 x12 x21 x22) := by
  unfold Inter N11 N12 N21 N22
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-(-8*f.c₀*g.c₀*g.c₂*x21 + 2*f.c₀*g.c₁^2*x21 - 2*f.c₀*g.c₁*v.c₁*x21 + 4*f.c₀*g.c₁*v.c₂*x22 - 4*f.c₀*g.c₂*v.c₁*x11 + 8*f.c₀*g.c₂*v.c₂*x12 - 4*f.c₁*g.c₀*g.c₂*x11 + 2*f.c₁*g.c₀*v.c₁*x21 - 4*f.c₁*g.c₀*v.c₂*x22 + f.c₁*g.c₁^2*x11 + f.c₁*g.c₁*v.c₁*x11 - 2*f.c₁*g.c₁*v.c₂*x12)) * hdu + (-2 * (8*f.c₀*f.c₂*g.c₀*x21 + 4*f.c₀*f.c₂*g.c₁*x11 - 2*f.c₀*g.c₁*u.c₁*x21 + 4*f.c₀*g.c₁*u.c₂*x22 - 4*f.c₀*g.c₂*u.c₁*x11 + 8*f.c₀*g.c₂*u.c₂*x12 - 2*f.c₁^2*g.c₀*x21 - f.c₁^2*g.c₁*x11 + 2*f.c₁*g.c₀*u.c₁*x21 - 4*f.c₁*g.c₀*u.c₂*x22 + f.c₁*g.c₁*u.c₁*x11 - 2*f.c₁*g.c₁*u.c₂*x12)) * huv
  · linear_combination (-(-8*f.c₀*g.c₀*g.c₂*x22 + 2*f.c₀*g.c₁^2*x22 - 4*f.c₀*g.c₁*v.c₀*x21 + 2*f.c₀*g.c₁*v.c₁*x22 - 8*f.c₀*g.c₂*v.c₀*x11 + 4*f.c₀*g.c₂*v.c₁*x12 - 4*f.c₁*g.c₀*g.c₂*x12 + 4*f.c₁*g.c₀*v.c₀*x21 - 2*f.c₁*g.c₀*v.c₁*x22 + f.c₁*g.c₁^2*x12 + 2*f.c₁*g.c₁*v.c₀*x11 - f.c₁*g.c₁*v.c₁*x12)) * hdu + (-2 * (8*f.c₀*f.c₂*g.c₀*x22 + 4*f.c₀*f.c₂*g.c₁*x12 - 4*f.c₀*g.c₁*u.c₀*x21 + 2*f.c₀*g.c₁*u.c₁*x22 - 8*f.c₀*g.c₂*u.c₀*x11 + 4*f.c₀*g.c₂*u.c₁*x12 - 2*f.c₁^2*g.c₀*x22 - f.c₁^2*g.c₁*x12 + 4*f.c₁*g.c₀*u.c₀*x21 - 2*f.c₁*g.c₀*u.c₁*x22 + 2*f.c₁*g.c₁*u.c₀*x11 - f.c₁*g.c₁*u.c₁*x12)) * huv
  · linear_combination (-(4*f.c₁*g.c₀*g.c₂*x21 - f.c₁*g.c₁^2*x21 + f.c₁*g.c₁*v.c₁*x21 - 2*f.c₁*g.c₁*v.c₂*x22 + 2*f.c₁*g.c₂*v.c₁*x11 - 4*f.c₁*g.c₂*v.c₂*x12 + 8*f.c₂*g.c₀*g.c₂*x11 - 4*f.c₂*g.c₀*v.c₁*x21 + 8*f.c₂*g.c₀*v.c₂*x22 - 2*f.c₂*g.c₁^2*x11 - 2*f.c₂*g.c₁*v.c₁*x11 + 4*f.c₂*g.c₁*v.c₂*x12)) * hdu + (-2 * (-4*f.c₀*f.c₂*g.c₁*x21 - 8*f.c₀*f.c₂*g.c₂*x11 + f.c₁^2*g.c₁*x21 + 2*f.c₁^2*g.c₂*x11 + f.c₁*g.c₁*u.c₁*x21 - 2*f.c₁*g.c₁*u.c₂*x22 + 2*f.c₁*g.c₂*u.c₁*x11 - 4*f.c₁*g.c₂*u.c₂*x12 - 4*f.c₂*g.c₀*u.c₁*x21 + 8*f.c₂*g.c₀*u.c₂*x22 - 2*f.c₂*g.c₁*u.c₁*x11 + 4*f.c₂*g.c₁*u.c₂*x12)) * huv
  · linear_combination (-(4*f.c₁*g.c₀*g.c₂*x22 - f.c₁*g.c₁^2*x22 + 2*f.c₁*g.c₁*v.c₀*x21 - f.c₁*g.c₁*v.c₁*x22 + 4*f.c₁*g.c₂*v.c₀*x11 - 2*f.c₁*g.c₂*v.c₁*x12 + 8*f.c₂*g.c₀*g.c₂*x12 - 8*f.c₂*g.c₀*v.c₀*x21 + 4*f.c₂*g.c₀*v.c₁*x22 - 2*f.c₂*g.c₁^2*x12 - 4*f.c₂*g.c₁*v.c₀*x11 + 2*f.c₂*g.c₁*v.c₁*x12)) * hdu + (-2 * (-4*f.c₀*f.c₂*g.c₁*x22 - 8*f.c₀*f.c₂*g.c₂*x12 + f.c₁^2*g.c₁*x22 + 2*f.c₁^2*g.c₂*x12 + 2*f.c₁*g.c₁*u.c₀*x21 - f.c₁*g.c₁*u.c₁*x22 + 4*f.c₁*g.c₂*u.c₀*x11 - 2*f.c₁*g.c₂*u.c₁*x12 - 8*f.c₂*g.c₀*u.c₀*x21 + 4*f.c₂*g.c₀*u.c₁*x22 - 4*f.c₂*g.c₁*u.c₀*x11 + 2*f.c₂*g.c₁*u.c₁*x12)) * huv

theorem inter_B (f g u v : BQF) (x11 x12 x21 x22 : ℤ)
    (hdv : v.c₁ ^ 2 - 4 * v.c₂ * v.c₀ = g.c₁ ^ 2 - 4 * g.c₂ * g.c₀)
    (hfg : 2 * f.c₂ * g.c₀ - f.c₁ * g.c₁ + 2 * f.c₀ * g.c₂ = 0) :
    Inter g v (N11 f g u v x11 x12 x21 x22) (N12 f g u v x11 x12 x21 x22) (N21 f g u v x11 x12 x21 x22) (N22 f g u v x11 x12 x21 x22) := by
  unfold Inter N11 N12 N21 N22
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-(-8*f.c₀*f.c₂*g.c₀*x21 - 4*f.c₀*f.c₂*g.c₁*x11 + 2*f.c₀*g.c₁*u.c₁*x21 - 4*f.c₀*g.c₁*u.c₂*x22 + 4*f.c₀*g.c₂*u.c₁*x11 - 8*f.c₀*g.c₂*u.c₂*x12 + 2*f.c₁^2*g.c₀*x21 + f.c₁^2*g.c₁*x11 - 2*f.c₁*g.c₀*u.c₁*x21 + 4*f.c₁*g.c₀*u.c₂*x22 - f.c₁*g.c₁*u.c₁*x11 + 2*f.c₁*g.c₁*u.c₂*x12)) * hdv + (-2 * (-4*g.c₀*g.c₂*u.c₁*x11 + 8*g.c₀*g.c₂*u.c₂*x12 + 8*g.c₀*u.c₀*v.c₂*x21 - 2*g.c₀*u.c₁*v.c₁*x21 - 4*g.c₀*u.c₁*v.c₂*x22 + 4*g.c₀*u.c₂*v.c₁*x22 + g.c₁^2*u.c₁*x11 - 2*g.c₁^2*u.c₂*x12 + 4*g.c₁*u.c₀*v.c₂*x11 - g.c₁*u.c₁*v.c₁*x11 - 2*g.c₁*u.c₁*v.c₂*x12 + 2*g.c₁*u.c₂*v.c₁*x12)) * hfg
  · linear_combination (-(-8*f.c₀*f.c₂*g.c₀*x22 - 4*f.c₀*f.c₂*g.c₁*x12 + 4*f.c₀*g.c₁*u.c₀*x21 - 2*f.c₀*g.c₁*u.c₁*x22 + 8*f.c₀*g.c₂*u.c₀*x11 - 4*f.c₀*g.c₂*u.c₁*x12 + 2*f.c₁^2*g.c₀*x22 + f.c₁^2*g.c₁*x12 - 4*f.c₁*g.c₀*u.c₀*x21 + 2*f.c₁*g.c₀*u.c₁*x22 - 2*f.c₁*g.c₁*u.c₀*x11 + f.c₁*g.c₁*u.c₁*x12)) * hdv + (-2 * (-8*g.c₀*g.c₂*u.c₀*x11 + 4*g.c₀*g.c₂*u.c₁*x12 + 4*g.c₀*u.c₀*v.c₁*x21 - 4*g.c₀*u.c₁*v.c₀*x21 - 2*g.c₀*u.c₁*v.c₁*x22 + 8*g.c₀*u.c₂*v.c₀*x22 + 2*g.c₁^2*u.c₀*x11 - g.c₁^2*u.c₁*x12 + 2*g.c₁*u.c₀*v.c₁*x11 - 2*g.c₁*u.c₁*v.c₀*x11 - g.c₁*u.c₁*v.c₁*x12 + 4*g.c₁*u.c₂*v.c₀*x12)) * hfg
  · linear_combination (-(4*f.c₀*f.c₂*g.c₁*x21 + 8*f.c₀*f.c₂*g.c₂*x11 - f.c₁^2*g.c₁*x21 - 2*f.c₁^2*g.c₂*x11 - f.c₁*g.c₁*u.c₁*x21 + 2*f.c₁*g.c₁*u.c₂*x22 - 2*f.c₁*g.c₂*u.c₁*x11 + 4*f.c₁*g.c₂*u.c₂*x12 + 4*f.c₂*g.c₀*u.c₁*x21 - 8*f.c₂*g.c₀*u.c₂*x22 + 2*f.c₂*g.c₁*u.c₁*x11 - 4*f.c₂*g.c₁*u.c₂*x12)) * hdv + (-2 * (-4*g.c₀*g.c₂*u.c₁*x21 + 8*g.c₀*g.c₂*u.c₂*x22 + g.c₁^2*u.c₁*x21 - 2*g.c₁^2*u.c₂*x22 - 4*g.c₁*u.c₀*v.c₂*x21 + g.c₁*u.c₁*v.c₁*x21 + 2*g.c₁*u.c₁*v.c₂*x22 - 2*g.c₁*u.c₂*v.c₁*x22 - 8*g.c₂*u.c₀*v.c₂*x11 + 2*g.c₂*u.c₁*v.c₁*x11 + 4*g.c₂*u.c₁*v.c₂*x12 - 4*g.c₂*u.c₂*v.c₁*x12)) * hfg
  · linear_combination (-(4*f.c₀*f.c₂*g.c₁*x22 + 8*f.c₀*f.c₂*g.c₂*x12 - f.c₁^2*g.c₁*x22 - 2*f.c₁^2*g.c₂*x12 - 2*f.c₁*g.c₁*u.c₀*x21 + f.c₁*g.c₁*u.c₁*x22 - 4*f.c₁*g.c₂*u.c₀*x11 + 2*f.c₁*g.c₂*u.c₁*x12 + 8*f.c₂*g.c₀*u.c₀*x21 - 4*f.c₂*g.c₀*u.c₁*x22 + 4*f.c₂*g.c₁*u.c₀*x11 - 2*f.c₂*g.c₁*u.c₁*x12)) * hdv + (-2 * (-8*g.c₀*g.c₂*u.c₀*x21 + 4*g.c₀*g.c₂*u.c₁*x22 + 2*g.c₁^2*u.c₀*x21 - g.c₁^2*u.c₁*x22 - 2*g.c₁*u.c₀*v.c₁*x21 + 2*g.c₁*u.c₁*v.c₀*x21 + g.c₁*u.c₁*v.c₁*x22 - 4*g.c₁*u.c₂*v.c₀*x22 - 4*g.c₂*u.c₀*v.c₁*x11 + 4*g.c₂*u.c₁*v.c₀*x11 + 2*g.c₂*u.c₁*v.c₁*x12 - 8*g.c₂*u.c₂*v.c₀*x12)) * hfg

theorem trace_id (f g u v : BQF) :
    N11 f g u v 1 0 0 0 + N12 f g u v 0 1 0 0 + N21 f g u v 0 0 1 0 + N22 f g u v 0 0 0 1 =
      4 * ((f.c₁ ^ 2 - 4 * f.c₂ * f.c₀) * (g.c₁ ^ 2 - 4 * g.c₂ * g.c₀)) -
      4 * (2 * f.c₂ * g.c₀ - f.c₁ * g.c₁ + 2 * f.c₀ * g.c₂) * (2 * u.c₂ * v.c₀ - u.c₁ * v.c₁ + 2 * u.c₀ * v.c₂) := by
  unfold N11 N12 N21 N22
  ring

theorem sq_zero (f g u v : BQF) (t1 t2 t3 t4 : ℤ) (h1 : Inter f u t1 t2 t3 t4) (h2 : Inter g v t1 t2 t3 t4)
    (hfg : 2 * f.c₂ * g.c₀ - f.c₁ * g.c₁ + 2 * f.c₀ * g.c₂ = 0) (hD : t1 * t4 - t2 * t3 = 0) :
    2 * (f.c₁ ^ 2 - 4 * f.c₂ * f.c₀) * (g.c₁ ^ 2 - 4 * g.c₂ * g.c₀) * t1 ^ 2 = 0 ∧ 2 * (f.c₁ ^ 2 - 4 * f.c₂ * f.c₀) * (g.c₁ ^ 2 - 4 * g.c₂ * g.c₀) * t2 ^ 2 = 0 ∧
    2 * (f.c₁ ^ 2 - 4 * f.c₂ * f.c₀) * (g.c₁ ^ 2 - 4 * g.c₂ * g.c₀) * t3 ^ 2 = 0 ∧ 2 * (f.c₁ ^ 2 - 4 * f.c₂ * f.c₀) * (g.c₁ ^ 2 - 4 * g.c₂ * g.c₀) * t4 ^ 2 = 0 := by
  obtain ⟨h11, h12, h21, h22⟩ := h1
  obtain ⟨k11, k12, k21, k22⟩ := h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (8*f.c₀*g.c₀*g.c₂*t3 - 2*f.c₀*g.c₁^2*t3 - 2*f.c₀*g.c₁*t3*v.c₁ + 2*f.c₁*g.c₀*t3*v.c₁) * h11 + (4*f.c₀*g.c₁*t3*v.c₂ - 4*f.c₁*g.c₀*t3*v.c₂) * h12 + (-8*f.c₀*g.c₀*g.c₂*t1 + 2*f.c₀*g.c₁^2*t1 + 2*f.c₀*g.c₁*t1*v.c₁ - 2*f.c₁*g.c₀*t1*v.c₁) * h21 + (-4*f.c₀*g.c₁*t1*v.c₂ + 4*f.c₁*g.c₀*t1*v.c₂) * h22 + (-2*f.c₀*f.c₁*g.c₁*t3 + 8*f.c₀*f.c₂*g.c₀*t3 - 4*f.c₀*f.c₂*g.c₁*t1 + 4*f.c₁*f.c₂*g.c₀*t1) * k11 + (-4*f.c₀^2*g.c₁*t3 + 4*f.c₀*f.c₁*g.c₀*t3 - 2*f.c₀*f.c₁*g.c₁*t1 - 8*f.c₀*f.c₂*g.c₀*t1 + 4*f.c₁^2*g.c₀*t1) * k21 + (16*f.c₀*f.c₂*g.c₀*v.c₂ + 16*f.c₀*g.c₀*g.c₂*u.c₂ - 4*f.c₀*g.c₁^2*u.c₂ + 4*f.c₀*g.c₁*u.c₁*v.c₂ - 4*f.c₀*g.c₁*u.c₂*v.c₁ - 4*f.c₁^2*g.c₀*v.c₂ - 4*f.c₁*g.c₀*u.c₁*v.c₂ + 4*f.c₁*g.c₀*u.c₂*v.c₁) * hD + (-8*f.c₀*g.c₀*t3^2 - 4*f.c₀*g.c₁*t1*t3 - 4*f.c₁*g.c₀*t1*t3 - 2*f.c₁*g.c₁*t1^2) * hfg
  · linear_combination -((4*f.c₀*g.c₁*t4*v.c₀ - 4*f.c₁*g.c₀*t4*v.c₀) * h11 + (-8*f.c₀*g.c₀*g.c₂*t4 + 2*f.c₀*g.c₁^2*t4 - 2*f.c₀*g.c₁*t4*v.c₁ + 2*f.c₁*g.c₀*t4*v.c₁) * h12 + (-4*f.c₀*g.c₁*t2*v.c₀ + 4*f.c₁*g.c₀*t2*v.c₀) * h21 + (8*f.c₀*g.c₀*g.c₂*t2 - 2*f.c₀*g.c₁^2*t2 + 2*f.c₀*g.c₁*t2*v.c₁ - 2*f.c₁*g.c₀*t2*v.c₁) * h22 + (2*f.c₀*f.c₁*g.c₁*t4 - 8*f.c₀*f.c₂*g.c₀*t4 + 4*f.c₀*f.c₂*g.c₁*t2 - 4*f.c₁*f.c₂*g.c₀*t2) * k12 + (4*f.c₀^2*g.c₁*t4 - 4*f.c₀*f.c₁*g.c₀*t4 + 2*f.c₀*f.c₁*g.c₁*t2 + 8*f.c₀*f.c₂*g.c₀*t2 - 4*f.c₁^2*g.c₀*t2) * k22 + (-16*f.c₀*f.c₂*g.c₀*v.c₀ - 16*f.c₀*g.c₀*g.c₂*u.c₀ + 4*f.c₀*g.c₁^2*u.c₀ - 4*f.c₀*g.c₁*u.c₀*v.c₁ + 4*f.c₀*g.c₁*u.c₁*v.c₀ + 4*f.c₁^2*g.c₀*v.c₀ + 4*f.c₁*g.c₀*u.c₀*v.c₁ - 4*f.c₁*g.c₀*u.c₁*v.c₀) * hD + (8*f.c₀*g.c₀*t4^2 + 4*f.c₀*g.c₁*t2*t4 + 4*f.c₁*g.c₀*t2*t4 + 2*f.c₁*g.c₁*t2^2) * hfg)
  · linear_combination -((2*f.c₁*g.c₂*t3*v.c₁ - 8*f.c₂*g.c₀*g.c₂*t3 + 2*f.c₂*g.c₁^2*t3 - 2*f.c₂*g.c₁*t3*v.c₁) * h11 + (-4*f.c₁*g.c₂*t3*v.c₂ + 4*f.c₂*g.c₁*t3*v.c₂) * h12 + (-2*f.c₁*g.c₂*t1*v.c₁ + 8*f.c₂*g.c₀*g.c₂*t1 - 2*f.c₂*g.c₁^2*t1 + 2*f.c₂*g.c₁*t1*v.c₁) * h21 + (4*f.c₁*g.c₂*t1*v.c₂ - 4*f.c₂*g.c₁*t1*v.c₂) * h22 + (-8*f.c₀*f.c₂*g.c₂*t3 + 4*f.c₁^2*g.c₂*t3 - 2*f.c₁*f.c₂*g.c₁*t3 + 4*f.c₁*f.c₂*g.c₂*t1 - 4*f.c₂^2*g.c₁*t1) * k11 + (4*f.c₀*f.c₁*g.c₂*t3 - 4*f.c₀*f.c₂*g.c₁*t3 + 8*f.c₀*f.c₂*g.c₂*t1 - 2*f.c₁*f.c₂*g.c₁*t1) * k21 + (-16*f.c₀*f.c₂*g.c₂*v.c₂ + 4*f.c₁^2*g.c₂*v.c₂ - 4*f.c₁*g.c₂*u.c₁*v.c₂ + 4*f.c₁*g.c₂*u.c₂*v.c₁ - 16*f.c₂*g.c₀*g.c₂*u.c₂ + 4*f.c₂*g.c₁^2*u.c₂ + 4*f.c₂*g.c₁*u.c₁*v.c₂ - 4*f.c₂*g.c₁*u.c₂*v.c₁) * hD + (2*f.c₁*g.c₁*t3^2 + 4*f.c₁*g.c₂*t1*t3 + 4*f.c₂*g.c₁*t1*t3 + 8*f.c₂*g.c₂*t1^2) * hfg)
  · linear_combination (-4*f.c₁*g.c₂*t4*v.c₀ + 4*f.c₂*g.c₁*t4*v.c₀) * h11 + (2*f.c₁*g.c₂*t4*v.c₁ + 8*f.c₂*g.c₀*g.c₂*t4 - 2*f.c₂*g.c₁^2*t4 - 2*f.c₂*g.c₁*t4*v.c₁) * h12 + (4*f.c₁*g.c₂*t2*v.c₀ - 4*f.c₂*g.c₁*t2*v.c₀) * h21 + (-2*f.c₁*g.c₂*t2*v.c₁ - 8*f.c₂*g.c₀*g.c₂*t2 + 2*f.c₂*g.c₁^2*t2 + 2*f.c₂*g.c₁*t2*v.c₁) * h22 + (8*f.c₀*f.c₂*g.c₂*t4 - 4*f.c₁^2*g.c₂*t4 + 2*f.c₁*f.c₂*g.c₁*t4 - 4*f.c₁*f.c₂*g.c₂*t2 + 4*f.c₂^2*g.c₁*t2) * k12 + (-4*f.c₀*f.c₁*g.c₂*t4 + 4*f.c₀*f.c₂*g.c₁*t4 - 8*f.c₀*f.c₂*g.c₂*t2 + 2*f.c₁*f.c₂*g.c₁*t2) * k22 + (16*f.c₀*f.c₂*g.c₂*v.c₀ - 4*f.c₁^2*g.c₂*v.c₀ + 4*f.c₁*g.c₂*u.c₀*v.c₁ - 4*f.c₁*g.c₂*u.c₁*v.c₀ + 16*f.c₂*g.c₀*g.c₂*u.c₀ - 4*f.c₂*g.c₁^2*u.c₀ - 4*f.c₂*g.c₁*u.c₀*v.c₁ + 4*f.c₂*g.c₁*u.c₁*v.c₀) * hD + (-2*f.c₁*g.c₁*t4^2 - 4*f.c₁*g.c₂*t2*t4 - 4*f.c₂*g.c₁*t2*t4 - 8*f.c₂*g.c₂*t2^2) * hfg

theorem det_ne (f g u v : BQF) (t1 t2 t3 t4 : ℤ) (h1 : Inter f u t1 t2 t3 t4)
    (h2 : Inter g v t1 t2 t3 t4)
    (hfg : 2 * f.c₂ * g.c₀ - f.c₁ * g.c₁ + 2 * f.c₀ * g.c₂ = 0)
    (ha : f.c₁ ^ 2 - 4 * f.c₂ * f.c₀ ≠ 0) (hb : g.c₁ ^ 2 - 4 * g.c₂ * g.c₀ ≠ 0)
    (hne : ¬ (t1 = 0 ∧ t2 = 0 ∧ t3 = 0 ∧ t4 = 0)) : t1 * t4 - t2 * t3 ≠ 0 := by
  intro hD
  obtain ⟨s1, s2, s3, s4⟩ := sq_zero f g u v t1 t2 t3 t4 h1 h2 hfg hD
  have hab : 2 * (f.c₁ ^ 2 - 4 * f.c₂ * f.c₀) * (g.c₁ ^ 2 - 4 * g.c₂ * g.c₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero ha) hb
  exact hne ⟨pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp s1).resolve_left hab),
    pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp s2).resolve_left hab),
    pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp s3).resolve_left hab),
    pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp s4).resolve_left hab)⟩

theorem form_eq (q r : BQF) (t1 t2 t3 t4 : ℤ) (h : Inter q r t1 t2 t3 t4) :
    q.c₂ * t1 ^ 2 + q.c₁ * t1 * t3 + q.c₀ * t3 ^ 2 = (t1 * t4 - t2 * t3) * r.c₂ ∧
    2 * q.c₂ * t1 * t2 + q.c₁ * (t1 * t4 + t2 * t3) + 2 * q.c₀ * t3 * t4 =
      (t1 * t4 - t2 * t3) * r.c₁ ∧
    q.c₂ * t2 ^ 2 + q.c₁ * t2 * t4 + q.c₀ * t4 ^ 2 = (t1 * t4 - t2 * t3) * r.c₀ := by
  obtain ⟨h11, h12, h21, h22⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have e : 2 * (q.c₂ * t1 ^ 2 + q.c₁ * t1 * t3 + q.c₀ * t3 ^ 2) =
        2 * ((t1 * t4 - t2 * t3) * r.c₂) := by
      linear_combination t3 * h11 - t1 * h21
    exact mul_left_cancel₀ two_ne_zero e
  · linear_combination t4 * h11 - t2 * h21
  · have e : 2 * (q.c₂ * t2 ^ 2 + q.c₁ * t2 * t4 + q.c₀ * t4 ^ 2) =
        2 * ((t1 * t4 - t2 * t3) * r.c₀) := by
      linear_combination t4 * h12 - t2 * h22
    exact mul_left_cancel₀ two_ne_zero e

theorem real_part (q r : BQF) (t1 t2 t3 t4 : ℤ) (hD : t1 * t4 - t2 * t3 ≠ 0)
    (e2 : q.c₂ * t1 ^ 2 + q.c₁ * t1 * t3 + q.c₀ * t3 ^ 2 = (t1 * t4 - t2 * t3) * r.c₂)
    (e1 : 2 * q.c₂ * t1 * t2 + q.c₁ * (t1 * t4 + t2 * t3) + 2 * q.c₀ * t3 * t4 =
      (t1 * t4 - t2 * t3) * r.c₁)
    (e0 : q.c₂ * t2 ^ 2 + q.c₁ * t2 * t4 + q.c₀ * t4 ^ 2 = (t1 * t4 - t2 * t3) * r.c₀)
    (x y : ℝ) :
    q.subst t1 t2 t3 t4 x y * |((t1 : ℝ) * t4 - t2 * t3)| =
      ((t1 : ℝ) * t4 - t2 * t3) * r.eval x y := by
  have hD' : ((t1 : ℝ) * t4 - t2 * t3) ≠ 0 := by exact_mod_cast hD
  have hpos : 0 < |((t1 : ℝ) * t4 - t2 * t3)| := abs_pos.mpr hD'
  have hs2 : Real.sqrt |((t1 : ℝ) * t4 - t2 * t3)| ^ 2 = |((t1 : ℝ) * t4 - t2 * t3)| :=
    Real.sq_sqrt hpos.le
  have e2' : (q.c₂ : ℝ) * t1 ^ 2 + q.c₁ * t1 * t3 + q.c₀ * t3 ^ 2 =
      ((t1 : ℝ) * t4 - t2 * t3) * r.c₂ := by exact_mod_cast e2
  have e1' : 2 * (q.c₂ : ℝ) * t1 * t2 + q.c₁ * (t1 * t4 + t2 * t3) + 2 * q.c₀ * t3 * t4 =
      ((t1 : ℝ) * t4 - t2 * t3) * r.c₁ := by exact_mod_cast e1
  have e0' : (q.c₂ : ℝ) * t2 ^ 2 + q.c₁ * t2 * t4 + q.c₀ * t4 ^ 2 =
      ((t1 : ℝ) * t4 - t2 * t3) * r.c₀ := by exact_mod_cast e0
  have hev : q.subst t1 t2 t3 t4 x y =
      ((q.c₂ : ℝ) * (t1 * x + t2 * y) ^ 2 + q.c₁ * (t1 * x + t2 * y) * (t3 * x + t4 * y) +
        q.c₀ * (t3 * x + t4 * y) ^ 2) / Real.sqrt |((t1 : ℝ) * t4 - t2 * t3)| ^ 2 := by
    unfold OMA.S_mo_281445.BQF.subst OMA.S_mo_281445.BQF.eval
    ring
  rw [hev, hs2, div_mul_cancel₀ _ hpos.ne']
  unfold OMA.S_mo_281445.BQF.eval
  linear_combination x ^ 2 * e2' + x * y * e1' + y ^ 2 * e0'

theorem exists_inter (f g u v : BQF)
    (ha : f.c₁ ^ 2 - 4 * f.c₂ * f.c₀ ≠ 0) (hb : g.c₁ ^ 2 - 4 * g.c₂ * g.c₀ ≠ 0)
    (hdu : u.c₁ ^ 2 - 4 * u.c₂ * u.c₀ = f.c₁ ^ 2 - 4 * f.c₂ * f.c₀)
    (hdv : v.c₁ ^ 2 - 4 * v.c₂ * v.c₀ = g.c₁ ^ 2 - 4 * g.c₂ * g.c₀)
    (hfg : 2 * f.c₂ * g.c₀ - f.c₁ * g.c₁ + 2 * f.c₀ * g.c₂ = 0)
    (huv : 2 * u.c₂ * v.c₀ - u.c₁ * v.c₁ + 2 * u.c₀ * v.c₂ = 0) :
    ∃ t1 t2 t3 t4 : ℤ, ¬ (t1 = 0 ∧ t2 = 0 ∧ t3 = 0 ∧ t4 = 0) ∧
      Inter f u t1 t2 t3 t4 ∧ Inter g v t1 t2 t3 t4 := by
  have key : ∀ x11 x12 x21 x22 : ℤ,
      ¬ (N11 f g u v x11 x12 x21 x22 = 0 ∧ N12 f g u v x11 x12 x21 x22 = 0 ∧
        N21 f g u v x11 x12 x21 x22 = 0 ∧ N22 f g u v x11 x12 x21 x22 = 0) →
      ∃ t1 t2 t3 t4 : ℤ, ¬ (t1 = 0 ∧ t2 = 0 ∧ t3 = 0 ∧ t4 = 0) ∧
        Inter f u t1 t2 t3 t4 ∧ Inter g v t1 t2 t3 t4 :=
    fun x11 x12 x21 x22 h => ⟨_, _, _, _, h, inter_A f g u v x11 x12 x21 x22 hdu huv,
      inter_B f g u v x11 x12 x21 x22 hdv hfg⟩
  by_contra hcon
  have c1 : N11 f g u v 1 0 0 0 = 0 := by
    by_contra h
    exact hcon (key 1 0 0 0 (fun hh => h hh.1))
  have c2 : N12 f g u v 0 1 0 0 = 0 := by
    by_contra h
    exact hcon (key 0 1 0 0 (fun hh => h hh.2.1))
  have c3 : N21 f g u v 0 0 1 0 = 0 := by
    by_contra h
    exact hcon (key 0 0 1 0 (fun hh => h hh.2.2.1))
  have c4 : N22 f g u v 0 0 0 1 = 0 := by
    by_contra h
    exact hcon (key 0 0 0 1 (fun hh => h hh.2.2.2))
  have ht := trace_id f g u v
  have h4 : 4 * ((f.c₁ ^ 2 - 4 * f.c₂ * f.c₀) * (g.c₁ ^ 2 - 4 * g.c₂ * g.c₀)) = 0 := by
    linear_combination -ht + c1 + c2 + c3 + c4 +
      4 * (2 * u.c₂ * v.c₀ - u.c₁ * v.c₁ + 2 * u.c₀ * v.c₂) * hfg
  exact mul_ne_zero (by norm_num) (mul_ne_zero ha hb) h4

end OMA.D_mo_281445

theorem OMA.solution : type_of% @OMA.S_mo_281445.main := by
  intro f g u v _ _ _ _ hdf hdg hfg hdu hdv huv
  unfold OMA.S_mo_281445.BQF.disc at hdf hdg hdu hdv
  unfold OMA.S_mo_281445.jointDisc at hfg huv
  obtain ⟨t1, t2, t3, t4, hne, h1, h2⟩ :=
    OMA.D_mo_281445.exists_inter f g u v hdf hdg hdu.symm hdv.symm hfg huv
  have hD := OMA.D_mo_281445.det_ne f g u v t1 t2 t3 t4 h1 h2 hfg hdf hdg hne
  obtain ⟨ef2, ef1, ef0⟩ := OMA.D_mo_281445.form_eq f u t1 t2 t3 t4 h1
  obtain ⟨eg2, eg1, eg0⟩ := OMA.D_mo_281445.form_eq g v t1 t2 t3 t4 h2
  have kf := OMA.D_mo_281445.real_part f u t1 t2 t3 t4 hD ef2 ef1 ef0
  have kg := OMA.D_mo_281445.real_part g v t1 t2 t3 t4 hD eg2 eg1 eg0
  have hD' : ((t1 : ℝ) * t4 - t2 * t3) ≠ 0 := by exact_mod_cast hD
  refine ⟨t1, t2, t3, t4, hD, ?_⟩
  rcases lt_or_gt_of_ne hD' with hneg | hpos
  · refine ⟨-1, -1, Or.inr rfl, Or.inr rfl, fun x y => ⟨?_, ?_⟩⟩
    · have hx := kf x y
      rw [abs_of_neg hneg] at hx
      apply mul_left_cancel₀ hD'
      linear_combination -hx
    · have hx := kg x y
      rw [abs_of_neg hneg] at hx
      apply mul_left_cancel₀ hD'
      linear_combination -hx
  · refine ⟨1, 1, Or.inl rfl, Or.inl rfl, fun x y => ⟨?_, ?_⟩⟩
    · have hx := kf x y
      rw [abs_of_pos hpos] at hx
      apply mul_left_cancel₀ hD'
      linear_combination hx
    · have hx := kg x y
      rw [abs_of_pos hpos] at hx
      apply mul_left_cancel₀ hD'
      linear_combination hx
