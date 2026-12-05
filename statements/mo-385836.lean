import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-! MO 385836 asks for generator conditions ensuring short-time continuity in the
weighted supremum norm, even when a semigroup mixes coordinates. One such condition
on a positive semigroup is a coordinatewise bound on the generator at the given
vector. The right derivative below is the definition of membership in the generator
domain with value g. The two exponential bounds quantify the conclusion for all times.
Source: https://mathoverflow.net/questions/385836 (Sascha, CC BY-SA).
-/

namespace OMA.S_mo_385836

open Set Filter
open scoped Topology

abbrev Seq := lp (fun _ : ℕ => ℝ) 1

/-- A positive strongly continuous semigroup on real summable sequences. Only
values at nonnegative times enter any assumption or conclusion. -/
structure PositiveSemigroup where
  op : ℝ → Seq →L[ℝ] Seq
  zero_op : ∀ x, op 0 x = x
  add_op : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ x, op (s+t) x = op s (op t x)
  continuous_orbit : ∀ x, ContinuousOn (fun t => op t x) (Ici 0)
  positive : ∀ {t : ℝ}, 0 ≤ t → ∀ {u v : Seq}, (∀ i, u i ≤ v i) →
    ∀ i, op t u i ≤ op t v i

def errors (T : PositiveSemigroup) (x : Seq) (t : ℝ) : Set ℝ :=
  range fun i => |T.op t x i / x i - 1|

theorem main : ∀ (T : PositiveSemigroup) (x g : Seq) (C : ℝ),
    (∀ i, 0 < x i) → 0 ≤ C →
    HasDerivWithinAt (fun t => T.op t x) g (Ici 0) 0 →
    (∀ i, |g i| ≤ C * x i) →
    (∀ t : ℝ, 0 ≤ t → ∀ i, Real.exp (-C*t) * x i ≤ T.op t x i ∧
      T.op t x i ≤ Real.exp (C*t) * x i) ∧
    (∀ t : ℝ, 0 ≤ t → BddAbove (errors T x t) ∧
      sSup (errors T x t) ≤ Real.exp (C*t) - 1) ∧
    Tendsto (fun t => sSup (errors T x t)) (𝓝[>] 0) (𝓝 0) := by
  sorry

end OMA.S_mo_385836
