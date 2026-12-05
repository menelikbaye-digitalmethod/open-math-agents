import Mathlib

/-!
# The staircase perturbation of the Airy kernel

Source: https://mathoverflow.net/questions/443818
Credit: @strickvl
-/
noncomputable section
open Set Filter
open scoped Topology
namespace OMA.S_mo_443818
structure Mode (lam : ℝ) (u du : ℝ → ℝ) : Prop where
  first : ∀ x ∈ Ici 0, HasDerivAt u (du x) x
  second : ∀ x ∈ Ici 0, HasDerivAt du ((x-lam)*u x) x
  decay : Tendsto u atTop (𝓝 0)
  derivDecay : Tendsto du atTop (𝓝 0)
  linearDecay : Tendsto (fun x => x*u x) atTop (𝓝 0)
  linearDerivDecay : Tendsto (fun x => x*du x) atTop (𝓝 0)
end OMA.S_mo_443818
open MeasureTheory Set Filter
open scoped Topology
namespace OMA.S_mo_443818

/-- Weight after summing the unit shifts starting at two in the contour
prescription compatible with K(x,y)=∫₀∞ Ai(x+t)Ai(y+t)dt. -/
def stair (x : ℝ) : ℝ := 2 * max 0 ((⌊x⌋ : ℝ)-1)

def entry (u v : ℝ → ℝ) : ℝ := |∫ x in Ioi (0:ℝ), stair x*u x*v x|

/-- Uniform estimates on the normalized matrix entry, valid at every pair
of distinct mixed Dirichlet and Neumann levels. The formulation uses
decaying Airy ODE solutions and unit L² norms to avoid an arbitrary choice
of signs or of Airy normalization. -/
def positiveTail (y : ℝ) : ℝ :=
  Real.exp (-(2/3)*y*Real.sqrt y) / (2*Real.sqrt Real.pi*Real.sqrt (Real.sqrt y))

def literalNumerator (A : ℝ → ℝ) (lam μ : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), stair x * A (x+lam) * A (x+μ)

def mixedEstimate (lam μ : ℝ) (u v : ℝ → ℝ) : Prop :=
  abs (entry u v - 4 / (Real.sqrt μ * (abs (lam - μ))^3)) ≤ 4 ∧
  abs (entry u v - abs (4 / (lam - μ)^2 - 2) / (Real.sqrt μ * abs (lam - μ))) ≤ 2

open scoped Asymptotics in
set_option maxHeartbeats 1400000 in
theorem main :
  (∀ A : ℝ → ℝ, Measurable A → Asymptotics.IsEquivalent atTop A positiveTail →
    ∃ C > (0 : ℝ), ∃ L : ℝ, ∀ lam ≥ L, ∀ μ ≥ L,
      |literalNumerator A lam μ| ≤ C * Real.exp (-lam-μ)) ∧
  ∀ (lam μ : ℝ) (u du v dv : ℝ → ℝ)
    (hu : Mode lam u du) (hv : Mode μ v dv) (hμ : 0 < μ) (hne : lam ≠ μ)
    (hz : u 0 = 0) (hd : dv 0 = 0)
    (hi : IntegrableOn (fun x => u x*v x) (Ioi 0))
    (hj : IntegrableOn (fun x => x*u x*v x) (Ioi 0))
    (hU : IntegrableOn (fun x => u x^2) (Ioi 0))
    (hV : IntegrableOn (fun x => v x^2) (Ioi 0))
    (nU : (∫ x in Ioi (0:ℝ), u x^2) = 1)
    (nV : (∫ x in Ioi (0:ℝ), v x^2) = 1),
    mixedEstimate lam μ u v := by
  sorry
end OMA.S_mo_443818
