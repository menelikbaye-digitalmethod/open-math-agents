import Mathlib
/-! # Geodesics on Sp(2,R)
Source: https://mathoverflow.net/questions/270518

We use right-trivialized coordinates on SL₂(R) = Sp(2,R). The connection
coefficient below is the Levi-Civita coefficient for right-invariant fields.
Its Koszul identity is included in the conclusion, fixing both the metric and
the sign convention. `Geodesic` is the geodesic differential equation in these
coordinates: g' = Ug, U' + C(U,U) = 0. No minimizing assertion is made.
The last identity expresses the right translations as isometries, the source
of the Killing fields mentioned in the question.
-/
namespace OMA.S_mo_270518
abbrev M := Matrix (Fin 2) (Fin 2) ℝ
def K : M := Matrix.diagonal ![1,-1]
def basis (i : Fin 3) : M := ![K, !![0,1;-1,0], !![0,1;1,0]] i
noncomputable def path (w t : ℝ) : M := Matrix.diagonal ![Real.exp (t * Real.log w), Real.exp (-(t * Real.log w))]
noncomputable def metric (A B : M) : ℝ := (A.transpose * B).trace / 2
def bracket (A B : M) : M := A * B - B * A
noncomputable def connection (A B : M) : M := (1/2 : ℝ) • (-bracket A B + bracket A.transpose B + bracket B.transpose A)
noncomputable def rightMetric (g V W : M) : ℝ := metric (V * g⁻¹) (W * g⁻¹)
def Geodesic (g : ℝ → M) : Prop :=
 (∀ t, (g t).det = 1) ∧ ∃ U : ℝ → M, (∀ t, (U t).trace = 0) ∧
 (∀ t i j, HasDerivAt (fun s => g s i j) ((U t * g t) i j) t) ∧
 (∀ t i j, HasDerivAt (fun s => U s i j) (-(connection (U t) (U t)) i j) t)
theorem main :
 (∀ i j : Fin 3, metric (basis i) (basis j) = if i = j then 1 else 0) ∧
 (∀ A B C : M, 2 * metric (connection A B) C =
   -metric (bracket A B) C + metric (bracket B C) A - metric (bracket C A) B) ∧
 (∀ w : ℝ, 0 < w → path w 0 = 1 ∧ path w 1 = Matrix.diagonal ![w,w⁻¹] ∧
   (∀ t, path w t = NormedSpace.exp ((t * Real.log w) • K)) ∧ Geodesic (path w)) ∧
 (∀ g h V W : M, g.det = 1 → h.det = 1 → rightMetric (g * h) (V * h) (W * h) = rightMetric g V W) := by sorry
end OMA.S_mo_270518
