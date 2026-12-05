import Mathlib

/-!
# Comparing rank-one Killing and Cartan volumes

Source: https://mathoverflow.net/questions/89013

Use the restricted-root basis of ad H, the normal-coordinate volume density
(normalized to one at the origin), and the KAK radial integration formula
with probability angular measure and da=dt. These coordinate
characterizations determine the ratio of the two invariant measures.
The unit ball is in Killing-orthonormal tangent coordinates.
-/

namespace OMA.S_mo_89013
open MeasureTheory Metric Filter Topology
abbrev Roots (m p q:ℕ) := Fin m ⊕ Fin p ⊕ Fin p ⊕ Fin q ⊕ Fin q
def weight {m p q:ℕ} : Roots m p q→ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => -1) (Sum.elim (fun _ => 2) (fun _ => -2))))
abbrev Tangent (p q:ℕ) := EuclideanSpace ℝ (Fin (p+q+1))
noncomputable def unitVol (p q:ℕ) := volume.real (closedBall (0:Tangent p q) 1)
noncomputable def gamma (p q:ℕ) (t:ℝ) :=
  (Real.exp t-Real.exp (-t))^p*(Real.exp (2*t)-Real.exp (-(2*t)))^q

theorem main : ∀ (m p q:ℕ) (hr:0<p+q) {L:Type} [LieRing L] [LieAlgebra ℝ L]
    (H:L) (e:Module.Basis (Roots m p q) ℝ L)
    (roots:∀ i, LieAlgebra.ad ℝ L H (e i)=weight i • e i)
    {X:Type} [MetricSpace X] [MeasurableSpace X] (o:X) (dx dg:Measure X)
    (c:ℝ) (hc:0≤c) (inv:dx=ENNReal.ofReal c • dg)
    (J:Tangent p q→ℝ) (hJ:Continuous J) (origin:J 0=1)
    (normal:∀ᶠ r:ℝ in 𝓝[>] 0, dx.real (closedBall o r)=∫ v in closedBall 0 r,J v)
    (cartan:∀ t:ℝ,0<t → dg.real (closedBall o (Real.sqrt (killingForm ℝ L H H)*t))=
      ∫ x in (0:ℝ)..t,gamma p q x),
    killingForm ℝ L H H=2*(p:ℝ)+8*(q:ℝ) ∧
    c=(p+q+1:ℝ)*unitVol p q*(Real.sqrt (2*(p:ℝ)+8*(q:ℝ)))^(p+q+1)/2^(p+2*q) := by
  sorry

end OMA.S_mo_89013
