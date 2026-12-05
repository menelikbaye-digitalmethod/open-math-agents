import Mathlib

namespace OMA.S_mo_34801

/-- The exponential quotient of the weight-one integral Deligne complex at a point. -/
def integralPeriod : Setoid ℂ where
  r a b := Complex.exp a = Complex.exp b
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- The real Deligne complex has all imaginary numbers as periods. -/
def realPeriod : Setoid ℂ where
  r a b := a.re = b.re
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

noncomputable def firstChern (z : ℂˣ) : Quotient integralPeriod :=
  Quotient.mk _ (Complex.log (z : ℂ))

noncomputable def realify : Quotient integralPeriod → Quotient realPeriod :=
  Quotient.map id (by
    intro a b h
    change Complex.exp a = Complex.exp b at h
    change a.re = b.re
    apply Real.exp_injective
    simpa only [Complex.norm_exp] using congrArg (fun z : ℂ => ‖z‖) h)

theorem main : ∀ (F : Type) [Field F] [NumberField F]
    (u : (NumberField.RingOfIntegers F)ˣ) (σ : F →+* ℂ),
    realify (firstChern (Units.map (σ.comp (algebraMap (NumberField.RingOfIntegers F) F)).toMonoidHom u)) =
      Quotient.mk realPeriod ((Real.log ‖σ ((u : NumberField.RingOfIntegers F) : F)‖ : ℝ) : ℂ) := by
  sorry

end OMA.S_mo_34801
