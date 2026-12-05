import Mathlib

/-!
# Removing integral from norm by inequality
Source: https://mathoverflow.net/questions/365763

The question is about one step in the proof of Lemma 4.6 of Thorpe and van
Gennip, Deep Limits of Residual Neural Networks (arXiv:1810.11741). With
X : [0,1] → ℝ^d, σ Lipschitz with constant L_σ, and
Ẋ(t) = σ(K(t) X(t) + b(t)) for t ∈ [0,1], the paper uses

  sup_{s ∈ [0,t]} ‖∫_0^s Ẋ(r) dr + x‖
    ≤ sup_{s ∈ [0,t]} L_σ s ‖X‖_{L^∞([0,s])} ‖K‖_{L^∞} + L_σ ‖b‖_{L^∞} + ‖x‖.

The asker cannot confirm it: their own chain of estimates ends with ‖b‖_{L^∞}
multiplied by s as well, and they ask where that s went and why X carries the
L^∞([0,s]) norm while K and b carry the full L^∞ norm.

This file states the answer. The asker's sharper bound (with the factor s on
‖b‖_{L^∞} and the L^∞([0,s]) norm on X) holds, and the paper's bound follows
from it, because s ≤ t ≤ 1. That s ≤ 1 is the point was already said in a
comment by Giorgio Metafune on the question page; there is no posted answer.

Two modelling points.
* The post lists only that σ is Lipschitz. Lemma 4.6 of the paper also assumes
  σ(0) = 0, and the step ‖σ(y)‖ ≤ L_σ ‖y‖ needs it. The first part of `main`
  assumes σ(0) = 0; the second part shows the inequality fails without it, for
  every Lipschitz constant (constant σ, K = 0, b = 0, x = 0, t = 1).
* ℝ^d carries the Euclidean norm and K(t) is a linear map of ℝ^d with the
  operator norm, the smallest norm for which ‖K(t) v‖ ≤ ‖K(t)‖ ‖v‖. The L^∞
  norms are essential suprema with respect to Lebesgue measure, K and b are
  assumed to be in L^∞([0,1]), Ẋ is the derivative of X within [0,1], and the
  ODE is assumed at every t ∈ [0,1], with x an arbitrary vector and t ∈ [0,1].
-/
namespace OMA.S_mo_365763

open MeasureTheory Set
open scoped NNReal

/-- `ℝ^d` with the Euclidean norm. -/
abbrev V (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The `L^∞(S)` norm of `f` (essential supremum for Lebesgue measure on `S`). -/
noncomputable def supNorm {F : Type} [NormedAddCommGroup F] (f : ℝ → F) (S : Set ℝ) : ℝ :=
  (eLpNorm f ⊤ (volume.restrict S)).toReal

/-- The setting of the post: `σ` is Lipschitz with constant `L`, `K` and `b` are in
`L^∞([0,1])`, and `Ẋ(t) = σ (K(t) X(t) + b(t))` for every `t ∈ [0,1]`. -/
def Hyp (d : ℕ) (L : ℝ≥0) (σ : V d → V d) (K : ℝ → V d →L[ℝ] V d) (b X : ℝ → V d) : Prop :=
  LipschitzWith L σ ∧
  MemLp K ⊤ (volume.restrict (Icc 0 1)) ∧ MemLp b ⊤ (volume.restrict (Icc 0 1)) ∧
  ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt X (σ (K t (X t) + b t)) (Icc 0 1) t

/-- The left side: `sup_{s ∈ [0,t]} ‖∫_0^s Ẋ(r) dr + x‖`. -/
noncomputable def lhs {d : ℕ} (X : ℝ → V d) (x : V d) (t : ℝ) : ℝ :=
  sSup ((fun s : ℝ => ‖(∫ r in (0 : ℝ)..s, derivWithin X (Icc 0 1) r) + x‖) '' Icc 0 t)

/-- The right side in the paper:
`sup_{s ∈ [0,t]} L s ‖X‖_{L^∞([0,s])} ‖K‖_{L^∞} + L ‖b‖_{L^∞} + ‖x‖`. -/
noncomputable def rhsPaper {d : ℕ} (L : ℝ≥0) (K : ℝ → V d →L[ℝ] V d) (b X : ℝ → V d)
    (x : V d) (t : ℝ) : ℝ :=
  sSup ((fun s : ℝ => L * s * supNorm X (Icc 0 s) * supNorm K (Icc 0 1)) '' Icc 0 t)
    + L * supNorm b (Icc 0 1) + ‖x‖

/-- The right side the asker expected, with `‖b‖_{L^∞}` also multiplied by `s`:
`sup_{s ∈ [0,t]} (L s ‖X‖_{L^∞([0,s])} ‖K‖_{L^∞} + L s ‖b‖_{L^∞}) + ‖x‖`. -/
noncomputable def rhsSharp {d : ℕ} (L : ℝ≥0) (K : ℝ → V d →L[ℝ] V d) (b X : ℝ → V d)
    (x : V d) (t : ℝ) : ℝ :=
  sSup ((fun s : ℝ => L * s * supNorm X (Icc 0 s) * supNorm K (Icc 0 1)
    + L * s * supNorm b (Icc 0 1)) '' Icc 0 t) + ‖x‖

theorem main :
    (∀ (d : ℕ) (L : ℝ≥0) (σ : V d → V d) (K : ℝ → V d →L[ℝ] V d) (b X : ℝ → V d),
      Hyp d L σ K b X → σ 0 = 0 → ∀ (x : V d) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        lhs X x t ≤ rhsSharp L K b X x t ∧ rhsSharp L K b X x t ≤ rhsPaper L K b X x t) ∧
    (∀ L : ℝ≥0, ∃ (σ : V 1 → V 1) (K : ℝ → V 1 →L[ℝ] V 1) (b X : ℝ → V 1),
      Hyp 1 L σ K b X ∧ rhsPaper L K b X 0 1 < lhs X 0 1) := by
  sorry

end OMA.S_mo_365763
