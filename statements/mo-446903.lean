import Mathlib

/-!
# Failure of the Gaussian (2,1) Poincaré inequality on smooth periodic functions

Source: https://mathoverflow.net/questions/446903

We represent a smooth real function on the unit circle by all its derivatives.
The product of the uniform topologies on these derivatives gives the usual
Fréchet topology. The Gaussian is a random constant function. Smooth cylinder
functions of the spatial mean have finite moments of all the required orders,
yet violate every proposed (2,1) constant for this one fixed Gaussian measure.
-/

namespace OMA.S_mo_446903

open MeasureTheory ProbabilityTheory Set

abbrev T := AddCircle (1:ℝ)
abbrev Jets := ℕ → C(T,ℝ)

def smoothJets : Submodule ℝ Jets where
  carrier := {u | ∀ k (x:ℝ), HasDerivAt (fun s:ℝ => u k (s:T)) (u (k+1) (x:T)) x}
  zero_mem' := fun _ _ => hasDerivAt_const _ _
  add_mem' := fun hu hv k x => (hu k x).add (hv k x)
  smul_mem' := fun c _ hu k x => (hu k x).const_mul c

abbrev V := ↥smoothJets
noncomputable instance jetMeasurable : MeasurableSpace V := borel V
instance jetBorel : BorelSpace V := ⟨rfl⟩

def oneJet : V := ⟨fun k => if k=0 then ContinuousMap.const T 1 else 0,by
  intro k x
  cases k with
  | zero => simpa using (hasDerivAt_const x (1:ℝ))
  | succ k => simpa using (hasDerivAt_const x (0:ℝ))⟩

noncomputable def gauss : Measure V := (gaussianReal 0 1).map (fun z:ℝ => z • oneJet)
noncomputable def mean (v:V) : ℝ := ∫ x:T,v.val 0 x ∂AddCircle.haarAddCircle
noncomputable def sizeSq (v:V) : ℝ := ∫ x:T,(v.val 0 x)^2 ∂AddCircle.haarAddCircle

noncomputable def dualSize (L:V → ℝ) : ℝ := sSup (Set.range fun w : {w:V // sizeSq w ≤ 1} => |L w.val|)

theorem main : IsGaussian gauss ∧ (∀ L:V →L[ℝ] ℝ, ∫ v,L v ∂gauss=0) ∧
    ∃ ℓ : V →L[ℝ] ℝ, (∀ v,ℓ v=mean v) ∧ ∀ K:ℝ, 0 ≤ K →
      ∃ (g:ℝ→ℝ) (D:V → V →L[ℝ] ℝ), ContDiff ℝ ⊤ g ∧
        (∀ v w, HasDerivAt (fun s:ℝ => g (ℓ (v+s • w))) (D v w) 0) ∧
        Integrable (fun v => g (ℓ v)) gauss ∧ (∫ v,g (ℓ v) ∂gauss)=0 ∧
        Integrable (fun v => (g (ℓ v))^2) gauss ∧ Integrable (fun v => dualSize (D v)) gauss ∧
        K*(∫ v,dualSize (D v) ∂gauss) < Real.sqrt (∫ v,(g (ℓ v))^2 ∂gauss) := by
  sorry

end OMA.S_mo_446903
