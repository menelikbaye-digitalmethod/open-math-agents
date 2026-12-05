import Mathlib

/-!
# Clipping the integrand in a Brownian time change

Source: https://mathoverflow.net/questions/444560
Credit: @laurilehtinen

The counterexample must represent the full unclipped path law and use the
same Brownian driver and clock speed when comparing the clipped law. All times
are nonnegative. Itô integration is defined by approximation by bounded
predictable step processes on each compact interval.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace OMA.S_mo_444560

structure Term {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration ℝ≥0 m) where
  start : ℝ≥0
  value : Ω → ℝ
  known : Measurable[F start] value
  bounded : ∃ K : ℝ, ∀ w, |value w| ≤ K

/-- A deterministic initial coefficient with finitely many predictable changes. -/
structure Simple {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration ℝ≥0 m) where
  initial : ℝ
  changes : List (Term F)

noncomputable def Simple.velocity {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    (a : Simple F) (t : ℝ≥0) (w : Ω) : ℝ :=
  a.initial + (a.changes.map fun j => if j.start < t then j.value w else 0).sum

noncomputable def Simple.integral {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    (a : Simple F) (U : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (w : Ω) : ℝ :=
  a.initial * (U t w - U 0 w) + (a.changes.map fun j => j.value w * (U t w - U (min t j.start) w)).sum

def Ito {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (U : ℝ≥0 → Ω → ℝ) (v : ℝ≥0 → Ω → ℝ≥0) (J : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ T : ℝ≥0, ∃ S : ℕ → Simple F,
    TendstoInMeasure P (fun n w => ∫ u in (0:ℝ)..(T:ℝ), ((S n).velocity u.toNNReal w - v u.toNNReal w)^2)
      Filter.atTop (fun _ => 0) ∧
    ∀ t ≤ T, TendstoInMeasure P (fun n => (S n).integral U t) Filter.atTop (J t)

noncomputable def clock {Ω : Type*} (h : ℝ≥0 → Ω → ℝ≥0) (t : ℝ≥0) (w : Ω) : ℝ≥0 :=
  (∫ u in (0:ℝ)..(t:ℝ), (h u.toNNReal w : ℝ)^2).toNNReal

def clip {Ω : Type*} (v : ℝ≥0 → Ω → ℝ≥0) (t : ℝ≥0) (w : Ω) : ℝ≥0 := max (v t w) 1

noncomputable def processLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℝ≥0 → Ω → ℝ) := P.map (fun w t => U t w)

/-- The Brownian motion in a representation of X cannot in general be reused
for the law of the integral with the clipped speed. -/
theorem main : ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → (∀ t, Measurable (B t)) →
    ∃ (W : ℝ≥0 → Ω → ℝ) (mw : ∀ t, StronglyMeasurable (W t))
      (α h : ℝ≥0 → Ω → ℝ≥0) (X Y : ℝ≥0 → Ω → ℝ),
      IsBrownianReal W P ∧ IsProgressive (Filtration.natural W mw) α ∧
      (∀ w t, 0 < α t w ∧ 0 < h t w) ∧
      (∀ w (T : ℝ≥0), MemLp (fun u : ℝ => (α u.toNNReal w : ℝ)) 2 (volume.restrict (Icc 0 T)) ∧
        MemLp (fun u : ℝ => (h u.toNNReal w : ℝ)) 2 (volume.restrict (Icc 0 T))) ∧
      Ito P (Filtration.natural W mw) W α X ∧ Ito P (Filtration.natural W mw) W (clip α) Y ∧
      processLaw P X = processLaw P (fun t w => B (clock h t w) w) ∧
      processLaw P Y ≠ processLaw P (fun t w => B (clock (clip h) t w) w) := by
  sorry

end OMA.S_mo_444560
