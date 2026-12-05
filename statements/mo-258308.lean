import Mathlib

/-!
# Dimension of a graph

Source: https://mathoverflow.net/questions/258308
Credit: @artnoage

The source asks: if phi : [0,1] -> R is discontinuous at every point, is the lower box
dimension of its graph strictly greater than 1? We state this positive claim.

Modelling choices. The ambient space is `ℝ × ℝ` with Mathlib's sup metric; any two
norms on the plane are bi-Lipschitz equivalent, which changes covering numbers by a bounded
factor and so does not change the box dimension. The covering number `coverNum S ε` is the
least cardinality of a finite family of sets of diameter at most `ε` covering `S` (the standard
variants with nets, grid squares or packings agree up to constants, hence give the same lower
box dimension). Diameter is the extended one (`Metric.ediam`) so that unbounded sets are not
given diameter 0. The lower box dimension is the liminf as ε -> 0+ of
log N(ε) / (-log ε), in `EReal`. For a nonempty bounded set N(ε) ≥ 1 and finite, so the
junk values (`sInf ∅ = 0`, `log 0 = 0`) never occur. Nowhere continuity is read on the domain
[0,1]: `¬ ContinuousWithinAt φ (Set.Icc 0 1) x` for every x in [0,1]; the graph is taken over [0,1].
-/

namespace OMA.S_mo_258308

/-- Covering number: least number of sets of diameter at most `ε` covering `S`
(0 if no finite cover exists, which cannot happen for bounded `S`). -/
noncomputable def coverNum (S : Set (ℝ × ℝ)) (ε : ℝ) : ℕ :=
  sInf {n : ℕ | ∃ t : Finset (Set (ℝ × ℝ)), t.card = n ∧
    (∀ U ∈ t, Metric.ediam U ≤ ENNReal.ofReal ε) ∧ S ⊆ ⋃ U ∈ t, U}

/-- Lower box dimension: `liminf_{ε → 0+} log N(S, ε) / (-log ε)`. -/
noncomputable def lowerBoxDim (S : Set (ℝ × ℝ)) : EReal :=
  Filter.liminf (fun ε : ℝ => ((Real.log (coverNum S ε) / (-Real.log ε) : ℝ) : EReal))
    (nhdsWithin 0 (Set.Ioi 0))

/-- The graph of `φ` over `[0,1]`. -/
def graphOn (φ : ℝ → ℝ) : Set (ℝ × ℝ) := (fun x => (x, φ x)) '' Set.Icc 0 1

theorem main : ∀ φ : ℝ → ℝ, (∀ x ∈ Set.Icc (0:ℝ) 1, ¬ ContinuousWithinAt φ (Set.Icc 0 1) x) →
    (1 : EReal) < lowerBoxDim (graphOn φ) := by
  sorry

end OMA.S_mo_258308
