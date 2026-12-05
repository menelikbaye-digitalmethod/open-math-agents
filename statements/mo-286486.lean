import Mathlib

/-!
# Injective dimension of the Jacobson radical and global dimension

Source: https://mathoverflow.net/questions/286486
Asker: Mare
Credit: @evnsnclr

For every finite-dimensional algebra A over a field K, the global dimension
of A equals the injective dimension of its Jacobson radical J.

The opening sentence specifies a finite-dimensional algebra. Here K is an
arbitrary field, A is an associative unital K-algebra, and finiteness is
`Module.Finite K A`. The radical J is `Ring.jacobson A`.

For the equality in the second sentence, both dimensions use left modules,
as in Theorem 2.6 of the resolution. Global dimension is the supremum of
projective dimensions over all left modules in a universe at least as large
as the algebra universe, and `ULift` places J in that same module universe.
Dimensions take values in the extended naturals, with top denoting infinity.
The equality includes the semisimple case.
The introduction of the resolution assigns both dimensions zero in that
case, so we send Mathlib’s bottom dimension for a zero object to zero.
Resolution: https://arxiv.org/abs/2210.08691

Not stated here: The last sentence reports a generalization to semiperfect
noetherian rings. The question itself asks about finite-dimensional algebras.

Controls: Checked each dimension separately against zero in Lean for A = F₂.
For the dual numbers F₂[ε]/(ε²), enumerated the four elements and the ideals.
The radical, kernel, and image of multiplication by ε all equal {0, ε}.
This gives a periodic free resolution of A/J. Applying Hom into J gives
zero differentials and one-dimensional Ext in all positive degrees, so
both dimensions are infinite.
-/

namespace OMA.S_mo_286486

open CategoryTheory

universe u v w

noncomputable def leftGlobalDimension (A : Type u) [Ring A] : ℕ∞ :=
  ⨆ M : ModuleCat.{max u v} A, (projectiveDimension M).unbotD 0

noncomputable def radicalInjectiveDimension (A : Type u) [Ring A] : ℕ∞ :=
  (injectiveDimension (ModuleCat.of A (ULift.{v} ↥(Ring.jacobson A)))).unbotD 0

theorem main :
    ∀ (K : Type w) (A : Type u) [Field K] [Ring A] [Algebra K A] [Module.Finite K A],
      leftGlobalDimension.{u, v} A = radicalInjectiveDimension.{u, v} A := by
  sorry

end OMA.S_mo_286486

