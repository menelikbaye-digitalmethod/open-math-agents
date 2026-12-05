import Mathlib
/-! # A cylinder leaking Brownian particles, cut in half by a mirror
https://mathoverflow.net/questions/155566

Coordinates put the normal mirror at z=0 and the observation point at (d,0,z).
The Neumann heat kernel is the sum of the free kernel and its image. The
axial factor is left unnormalized; all three normalization factors are in `density`.
-/
namespace OMA.S_mo_155566
open MeasureTheory Set
noncomputable def axial (b z : ℝ) (mirror : Bool) : ℝ :=
  if mirror then ∫ s in Ioi (0:ℝ), Real.exp (-b*(s-z)^2) + Real.exp (-b*(-s-z)^2)
  else ∫ s : ℝ, Real.exp (-b*(s-z)^2)
noncomputable def density (J L D R d : ℝ) (A : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), J * Real.exp (-L*t) / (Real.sqrt (4*Real.pi*D*t))^3 *
    (∫ p in {p : ℝ × ℝ | p.1^2+p.2^2 ≤ R^2}, Real.exp (-((p.1-d)^2+p.2^2)/(4*D*t))) * A t
 theorem main : ∀ J L D R d z : ℝ, 0 < J → 0 < L → 0 < D → 0 < R → 0 ≤ d → 0 ≤ z →
   ∀ m : Bool, density J L D R d (fun t => axial (1/(4*D*t)) z m) =
   density J L D R d (fun t => Real.sqrt (Real.pi / (1/(4*D*t)))) := by sorry
end OMA.S_mo_155566
