import Mathlib

/-!
# Ultrapowers of Banach spaces without the continuum hypothesis

Source: https://mathoverflow.net/questions/144458 (M.González, 2013-10-10; CC BY-SA).
Credit: @Toolbloxindex

For each infinite, metrizable, totally disconnected compact space $K$ with no isolated
points, the question asks, ‘I want to know if it is posible to show without CH that $K^\mathcal{U}=\beta N\setminus N$, or that $C(K^\mathcal{U})$ is isomorphic to $\ell_\infty/c_0$, for some $\mathcal{U}$.’

Conventions: The index space is discrete $\mathbb{N}$, and the free ultrafilter
$\mathcal{U}$ refines the cofinite filter. Mathlib's `PerfectSpace` expresses the absence of
isolated points. Using `StoneCech`, the ultracoproduct is the fiber over $\mathcal{U}$
of the extension of the index projection on the sum $\mathbb{N}\times K$. The point of
$\beta\mathbb{N}$ associated with $\mathcal{U}$ is the limit of its image under the
Stone–Čech unit. The remainder has the subspace topology off the image of this unit.
Equality of spaces means homeomorphism. The scalar field is $\mathbb{R}$, and `ContinuousMap`
uses the compact-open topology, which on the compact fiber is the supremum-norm topology.
The bounded sequences are `BoundedContinuousFunction` on $\mathbb{N}$. The quotient is by
the range of the inclusion of `ZeroAtInftyContinuousMap` on $\mathbb{N}$, with the quotient
topology. Banach isomorphism means continuous linear equivalence. The proposition is
unconditional with respect to CH.

Not stated here: The background assertions about Parovičenko spaces, the Banach ultrapower
identification and the isomorphisms under CH, and the comments about other ultrapower
constructions and counts of ultrapower types.
-/

namespace OMA.S_mo_144458

open scoped BoundedContinuousFunction

universe u

/-- The point of the Stone–Čech compactification of the naturals associated with an ultrafilter. -/
noncomputable def ultrafilterPoint (U : Ultrafilter ℕ) : StoneCech ℕ :=
  (U.map stoneCechUnit).lim

/-- The extension to the Stone–Čech compactification of the index projection on the sum. -/
noncomputable def indexExtension (K : Type u) [TopologicalSpace K] :
    StoneCech (ℕ × K) → StoneCech ℕ :=
  stoneCechExtend (continuous_stoneCechUnit.comp continuous_fst)

/-- Bankston's ultracoproduct of the constant family with member K, with its subspace topology. -/
abbrev Ultracoproduct (K : Type u) [TopologicalSpace K] (U : Ultrafilter ℕ) :=
  {z : StoneCech (ℕ × K) // indexExtension K z = ultrafilterPoint U}

/-- The Stone–Čech remainder of the discrete natural numbers. -/
abbrev NatRemainder :=
  {z : StoneCech ℕ // z ∉ Set.range (stoneCechUnit (α := ℕ))}

/-- The submodule of bounded real sequences that tend to zero. -/
noncomputable def nullSequences : Submodule ℝ (ℕ →ᵇ ℝ) :=
  let inclusion : ZeroAtInftyContinuousMap ℕ ℝ →ₗ[ℝ] (ℕ →ᵇ ℝ) :=
    { toFun := ZeroAtInftyContinuousMap.toBCF
      map_add' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl
      map_smul' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl }
  LinearMap.range inclusion

theorem main :
    ∀ (K : Type u) [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K]
      [CompactSpace K] [TotallyDisconnectedSpace K] [Infinite K] [PerfectSpace K],
      ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite ∧
        (Nonempty (Ultracoproduct K U ≃ₜ NatRemainder) ∨
          Nonempty (C(Ultracoproduct K U, ℝ) ≃L[ℝ] ((ℕ →ᵇ ℝ) ⧸ nullSequences))) := by
  sorry

end OMA.S_mo_144458
