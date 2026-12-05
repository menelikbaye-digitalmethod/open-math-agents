import Mathlib

/-!
# Strong L2 convergence of time difference quotients in a Gelfand triple

Source: https://mathoverflow.net/questions/261794 (malwin).
Credit: @matteson

We use the usual real reflexive Gelfand triple: a Banach space V embeds
continuously, injectively and densely into a Hilbert space H. The pivot
embedding H -> V* is h |-> (z |-> inner h (i z)). Reflexivity is stated
explicitly through surjectivity of evaluation onto the continuous bidual.
The weak time derivative is specified by integration against smooth compactly
supported scalar test functions, after pairing with every z in V.

The source already supplies the continuous H-valued representative u of w.
The interval endpoint convention, absent from the displayed quotient in the
source, is constant extension u(t)=u(T) for t>T. This makes the forward
quotient defined throughout (0,T) without imposing a zero boundary trace.
The conclusion uses the actual L2 norm on the full interval and h -> 0+.
-/

namespace OMA.S_mo_261794

open scoped ContDiff

noncomputable def pivot
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (i : V →L[ℝ] H) (h : H) : V →L[ℝ] ℝ :=
  (innerSL ℝ h).comp i

def Reflexive (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∀ F : (V →L[ℝ] ℝ) →L[ℝ] ℝ,
    ∃ v : V, ∀ f : V →L[ℝ] ℝ, F f = f v

def HasWeakTimeDerivative
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (i : V →L[ℝ] H) (T : ℝ) (u : ℝ → H) (v : ℝ → V →L[ℝ] ℝ) : Prop :=
  ∀ (z : V) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Set.Ioo 0 T →
    (∫ t in (0 : ℝ)..T, deriv φ t * (pivot i (u t)) z) =
      -(∫ t in (0 : ℝ)..T, φ t * (v t) z)

theorem main :
    ∀ (V H : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
    Reflexive V →
    ∀ (i : V →L[ℝ] H), Function.Injective i → DenseRange i →
    ∀ T : ℝ, 0 < T →
    ∀ (w : ℝ → V) (u : ℝ → H) (v : ℝ → V →L[ℝ] ℝ),
      MeasureTheory.MemLp w 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T)) →
      MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T)) →
      ContinuousOn u (Set.Icc 0 T) →
      (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) T)), u t = i (w t)) →
      HasWeakTimeDerivative i T u v →
      Filter.Tendsto
        (fun h : ℝ => MeasureTheory.eLpNorm
          (fun t => h⁻¹ • (pivot i (u (min (t + h) T)) - pivot i (u t)) - v t)
          2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) T)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  sorry

end OMA.S_mo_261794
