import Mathlib

/-!
# Homeomorphism of the pointwise and weak function spaces on the Hilbert cube

Source: https://mathoverflow.net/questions/209608 (Dominic van der Zypen, 2015-06-18; CC BY-SA).
Credit: @Toolbloxindex

The space of continuous real-valued functions on the Hilbert cube is given the pointwise
topology `τ` and the weak topology `σ`. The question is
“Are $(C([0,1]^\omega), \tau)$ and $(C([0,1]^\omega), \sigma)$ homeomorphic?”

Conventions: The cube is the product indexed by all natural numbers, starting at zero,
of copies of Mathlib's closed subtype `unitInterval` of `ℝ`. The factors have the real
subspace topology and the cube has the product topology. Mathlib's `ContinuousMap`
supplies the continuous functions. The pointwise topology is induced by their coercion
to the product of copies of `ℝ` indexed by points of the cube. Mathlib's `WeakSpace`
gives the topology induced by all continuous real-linear functionals on the continuous
maps with their supremum norm. `Nonempty` of Mathlib's `Homeomorph` expresses existence
of a homeomorphism.

Not stated here: The comments on pointwise versus weak convergence, algebraic and
topological vector space isomorphisms, and the extension to general infinite compact
metric spaces.
-/

namespace OMA.S_mo_209608

/-- The countable product of closed real unit intervals with its product topology. -/
abbrev HilbertCube := ℕ → unitInterval

/-- The real-valued continuous maps on the Hilbert cube, with their usual Mathlib instances. -/
abbrev CubeFunctions := C(HilbertCube, ℝ)

/-- The topology of pointwise convergence, induced by viewing each map as a function. -/
abbrev pointwiseTopology : TopologicalSpace CubeFunctions :=
  TopologicalSpace.induced (fun f : CubeFunctions => (f : HilbertCube → ℝ)) inferInstance

theorem main :
    Nonempty
      (@Homeomorph CubeFunctions (WeakSpace ℝ CubeFunctions) pointwiseTopology inferInstance) := by
  sorry

end OMA.S_mo_209608
