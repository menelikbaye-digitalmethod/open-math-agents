import Mathlib

/-!
# Which function does this cross section optimize?
Source: https://mathoverflow.net/questions/488730

The proposed objectives with only a fixed volume cannot select a tanker
profile. Consider a straight horizontal tank of fixed length (take it to be
one), with the bottom at height zero. A cross-section of height `H` is
specified by its horizontal width `w u` at height `H * u`, for `0 ≤ u ≤ 1`.
The liquid surface is at `H * t`. The volume, filled volume, height of the
liquid centroid and interface area are respectively `H * ∫ w`, the same
integral cut off at `t`, `H * (∫ u * w u)/(∫ w)` with both integrals cut off
at `t`, and `w t`. The same centroid calculation applies to a full tank by
using the upper limit `1` in the moment and denominator.

Even keeping both volumes fixed, from any nondegenerate section one can
produce sections with strictly higher and strictly lower values of each of
these candidate objectives. No claim about a manufacturer's design criterion
or an exact geometry inferred from a picture is needed for this conclusion.
-/
namespace OMA.S_mo_488730

open MeasureTheory

noncomputable def volume (H : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  H * ∫ u in (0 : ℝ)..t, w u

noncomputable def centroid (H : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  H * ((∫ u in (0 : ℝ)..t, u * w u) / (∫ u in (0 : ℝ)..t, w u))

theorem main : ∀ (H t : ℝ) (w : ℝ → ℝ),
    0 < H → 0 < t → t < 1 → Continuous w → (∀ u, 0 ≤ w u) →
    0 < w t → 0 < centroid H w t → 0 < centroid H w 1 →
    ∃ (Hhi Hlo : ℝ) (whi wlo : ℝ → ℝ),
      (∀ (K : ℝ) (v : ℝ → ℝ), (K = Hhi ∧ v = whi) ∨ (K = Hlo ∧ v = wlo) →
        0 < K ∧ Continuous v ∧ (∀ u, 0 ≤ v u) ∧
        volume K v 1 = volume H w 1 ∧ volume K v t = volume H w t) ∧
      centroid Hlo wlo t < centroid H w t ∧ centroid H w t < centroid Hhi whi t ∧
      centroid Hlo wlo 1 < centroid H w 1 ∧ centroid H w 1 < centroid Hhi whi 1 ∧
      whi t < w t ∧ w t < wlo t := by
  sorry

end OMA.S_mo_488730
