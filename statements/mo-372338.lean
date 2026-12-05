import Mathlib

/-! # Can we recover π₂(S²) from this simplicial set?
https://mathoverflow.net/questions/372338 -/

namespace OMA.S_mo_372338

/-- The unit sphere in ℂ², in complex coordinates. -/
def S3 := {z : ℂ × ℂ // Complex.normSq z.1 + Complex.normSq z.2 = 1}
instance : TopologicalSpace S3 := inferInstanceAs (TopologicalSpace {z : ℂ × ℂ // Complex.normSq z.1 + Complex.normSq z.2 = 1})

/-- The Hopf projection in real and complex coordinates on the unit two-sphere. -/
def hopf (z : S3) : ℝ × ℂ :=
  (Complex.normSq z.val.1 - Complex.normSq z.val.2,
    2 * z.val.1 * star z.val.2)

/-- Degree n of the Čech nerve, with the subspace topology. -/
def Cech (n : ℕ) := {z : Fin (n+1) → S3 // ∀ i, hopf (z i) = hopf (z 0)}
instance (n : ℕ) : TopologicalSpace (Cech n) := inferInstanceAs (TopologicalSpace {z : Fin (n+1) → S3 // ∀ i, hopf (z i) = hopf (z 0)})

/-- The Čech π₀ simplicial set is terminal: in every degree there is exactly one component,
so all simplicial operators are forced. In particular it is indistinguishable from the
Čech π₀ simplicial set of the identity cover of a point. -/
theorem main : ∀ n : ℕ, Nonempty (ZerothHomotopy (Cech n)) ∧ Subsingleton (ZerothHomotopy (Cech n)) := by sorry
end OMA.S_mo_372338
