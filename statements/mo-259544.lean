import Mathlib

namespace OMA.S_mo_259544

noncomputable section

open Set
open scoped Classical

/-- A real-valued function on a subset of the line has value `none` off its domain. -/
abbrev RealMap := ℝ → Option ℝ

def onDomain (U : Set ℝ) (f : ℝ → ℝ) : RealMap :=
  fun x => if x ∈ U then some (f x) else none

/-- These are precisely the functions whose domain is their open set of differentiability. -/
def IsInput (F : RealMap) : Prop :=
  ∃ (U : Set ℝ) (f : ℝ → ℝ), IsOpen U ∧ DifferentiableOn ℝ f U ∧ F = onDomain U f

abbrev B := {F : RealMap // IsInput F}

def input (U : Set ℝ) (hU : IsOpen U) (f : ℝ → ℝ) (hf : DifferentiableOn ℝ f U) : B :=
  ⟨onDomain U f, U, f, hU, hf, rfl⟩

def combine (op : ℝ → ℝ → ℝ) (F G : RealMap) : RealMap :=
  fun x => (F x).bind fun a => (G x).map (op a)

def scale (c : ℝ) (F : RealMap) : RealMap :=
  fun x => (F x).map (c * ·)

def compose (F G : RealMap) : RealMap :=
  fun x => (G x).bind F

/-- MathOverflow 259544 asks whether a nonzero real-linear operator obeying both
calculus rules equals differentiation. Sums and products use the intersection of
the domains. Equality of output maps includes equality of their domains. -/
theorem main :
    ∀ T : B → RealMap,
    (∃ F x a, T F x = some a ∧ a ≠ 0) →
    (∀ (U : Set ℝ) (hU : IsOpen U) (f : ℝ → ℝ) (hf : DifferentiableOn ℝ f U) (c : ℝ), T (input U hU (fun x => c * f x) (DifferentiableOn.const_mul hf c)) =
      scale c (T (input U hU f hf))) →
    (∀ (U V : Set ℝ) (hU : IsOpen U) (hV : IsOpen V) (f g : ℝ → ℝ)
      (hf : DifferentiableOn ℝ f U) (hg : DifferentiableOn ℝ g V),
      T (input (U ∩ V) (hU.inter hV) (fun x => f x + g x)
        ((hf.mono inter_subset_left).add (hg.mono inter_subset_right))) =
      combine (· + ·) (T (input U hU f hf)) (T (input V hV g hg))) →
    (∀ (U V : Set ℝ) (hU : IsOpen U) (hV : IsOpen V) (f g : ℝ → ℝ)
      (hf : DifferentiableOn ℝ f U) (hg : DifferentiableOn ℝ g V),
      T (input (U ∩ V) (hU.inter hV) (fun x => f x * g x)
        ((hf.mono inter_subset_left).mul (hg.mono inter_subset_right))) =
      combine (· + ·) (combine (· * ·) (T (input U hU f hf)) (onDomain V g))
        (combine (· * ·) (onDomain U f) (T (input V hV g hg)))) →
    (∀ (U V : Set ℝ) (hU : IsOpen U) (hV : IsOpen V) (f g : ℝ → ℝ)
      (hf : DifferentiableOn ℝ f U) (hg : DifferentiableOn ℝ g V) (h : MapsTo g V U),
      T (input V hV (f ∘ g) (hf.comp hg h)) =
      combine (· * ·) (compose (T (input U hU f hf)) (onDomain V g)) (T (input V hV g hg))) →
    ∀ U hU f hf, T (input U hU f hf) = onDomain U (deriv f) := by
  sorry

end

end OMA.S_mo_259544
