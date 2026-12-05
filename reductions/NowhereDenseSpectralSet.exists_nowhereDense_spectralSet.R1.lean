import FormalConjectures.Arxiv.«2209.04540».SpectralSetsAndWeakTiling
import Mathlib

-- Reduction NowhereDenseSpectralSet.exists_nowhereDense_spectralSet.R1 of Spectral sets and weak
-- tiling - exists nowhereDense spectralSet
-- Credit: @DataCraftsmanAU

/-!
# KLM Problem 7.1 reduces to a planar tile, plus the tile-implies-spectral direction

[KLM2023, Problem 7.1] asks for a bounded, measurable, nowhere dense set of positive measure that
is spectral. The one-dimensional case is answered negatively, so the target asks for some `d ≥ 2`.

The candidates in the literature are all tiles: the exponential system of a translative tile is the
model example of a spectrum (Fuglede's "tile implies spectral" direction, proved by Fuglede for
lattice tiles and by Lev-Matolcsi in the plane). So split the existence into a geometric part and a
Fourier part, both in the plane, which is the smallest dimension the problem leaves open.

* `H1` (the construction, open): a bounded, measurable, nowhere dense set of positive measure in
  `Fin 2 → ℝ` that tiles by translation. No exponentials in the statement: this is a question about
  planar sets, and it is where the work is.
* `H2` (the dictionary): a measurable translative tile of finite positive measure in the plane is
  spectral. This is the "tile implies spectral" half of Fuglede's conjecture for `d = 2`, a theorem
  of Lev-Matolcsi, so it is a formalization target rather than a conjecture.

`main` only assembles: `2 ≤ 2`, and `H2` turns the tile of `H1` into a spectral set. The finiteness
`H2` asks for is local finiteness of Lebesgue measure on a proper space
(`Bornology.IsBounded.measure_lt_top`).

One route to `H1` is closed, and worth recording: a product `A × B` of one-dimensional sets cannot
work. A bounded measurable spectral set of positive measure in `ℝ` is a.e. a finite union of
intervals (spectral implies tile in dimension one, and one-dimensional tiles are a.e. finite unions
of intervals), so its closure has nonempty interior; a product of such sets is nowhere dense only if
one factor is, and then that factor is not spectral. So `H1` needs a planar set that is not a
product, which is exactly the shape of the open problem.
-/

namespace OMA.R_NowhereDenseSpectralSet_exists_nowhereDense_spectralSet_R1

open MeasureTheory Set

/-- A bounded, measurable, nowhere dense set of positive measure in the plane that tiles by
translations. -/
def H1 : Prop :=
  ∃ Ω : Set (Fin 2 → ℝ),
    Bornology.IsBounded Ω ∧ MeasurableSet Ω ∧ IsNowhereDense Ω ∧ 0 < volume Ω ∧
      tilesByTranslation Ω

/-- The "tile implies spectral" direction of Fuglede's conjecture, in the plane. -/
def H2 : Prop :=
  ∀ Ω : Set (Fin 2 → ℝ), MeasurableSet Ω → 0 < volume Ω → volume Ω ≠ ⊤ →
    tilesByTranslation Ω → isSpectral Ω

theorem main :
    H1 → H2 → type_of% @NowhereDenseSpectralSet.exists_nowhereDense_spectralSet := by
  intro h1 h2
  obtain ⟨Ω, hbnd, hmeas, hnd, hpos, htile⟩ := h1
  refine ⟨2, Nat.le_refl 2, Ω, hbnd, hmeas, hnd, hpos, ?_⟩
  exact h2 Ω hmeas hpos hbnd.measure_lt_top.ne_top htile

end OMA.R_NowhereDenseSpectralSet_exists_nowhereDense_spectralSet_R1