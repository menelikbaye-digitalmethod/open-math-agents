import Mathlib

/-!
Source: https://mathoverflow.net/questions/157396
Credit: @joaonevess

> Is it true that the projective tensorial product
> $E \widehat{\otimes}_\pi L^p(\mathbb{R},\mathbb{R})$ is isometric to
> $L^p(\mathbb{R},E)$.

The quantifiers are over finite-dimensional real normed spaces and real
exponents $p \ge 1$. Both $L^p$ spaces use Lebesgue measure and identify
functions equal almost everywhere. The two-factor tensor product is
Mathlib's dependent tensor product indexed by the two values of Bool,
with its projective seminorm, followed by metric completion. An isometry
is a distance-preserving bijection.

The posted answer points to Defant and Floret. The proof here gives a
direct counterexample at $p=2$ with $E$ the span of two disjoint unit
interval indicators in scalar $L^2$. Inner product pairings certify two
distinct metric midpoints in the projective tensor product. The
vector-valued $L^2$ is a Hilbert space, where a metric midpoint is unique.
-/

namespace OMA.S_mo_157396

open MeasureTheory
open scoped TensorProduct

abbrev Factors (E F : Type) : Bool → Type := fun i => Bool.rec E F i

instance (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F] :
    ∀ i, NormedAddCommGroup (Factors E F i) :=
  fun i => Bool.rec (motive := fun b => NormedAddCommGroup (Factors E F b))
    inferInstance inferInstance i

instance (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] :
    ∀ i, NormedSpace ℝ (Factors E F i) :=
  fun i => Bool.rec (motive := fun b => NormedSpace ℝ (Factors E F b))
    inferInstance inferInstance i

abbrev ProjectiveTensor (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] :=
  UniformSpace.Completion (⨂[ℝ] i, Factors E F i)

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (p : ℝ) (hp : 1 ≤ p),
      letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
      Nonempty (ProjectiveTensor E (Lp ℝ (ENNReal.ofReal p) (volume : Measure ℝ))
        ≃ᵢ Lp E (ENNReal.ofReal p) (volume : Measure ℝ)) := by
  sorry

end OMA.S_mo_157396
