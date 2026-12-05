import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Weak topology on a pre-Hilbert space

Source: https://mathoverflow.net/questions/199015/weak-topology-on-a-pre-hilbert-space

The question asks for an explicit description of the weak topology using
the inner product on the original space. Use the initial topology for the
scalar maps given by limits of inner products against Cauchy sequences.
-/

open Filter TopologicalSpace
open scoped InnerProductSpace

namespace OMA.S_mo_199015

/-- The Cauchy condition expressed using the inner product. -/
def InnerCauchy (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [Sub E] [Inner 𝕜 E] (u : ℕ → E) :
    Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
    Real.sqrt (RCLike.re ⟪u m - u n, u m - u n⟫_𝕜) < ε

/-- The scalar limit obtained by pairing a vector with a sequence. -/
noncomputable def innerLimit (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [Inner 𝕜 E]
    (u : ℕ → E) (x : E) : 𝕜 :=
  limUnder atTop (fun n => ⟪u n, x⟫_𝕜)

/-- The coarsest topology making all the scalar limits above continuous. -/
noncomputable abbrev weakFromInner (𝕜 E : Type*) [RCLike 𝕜] [Sub E] [Inner 𝕜 E] :
    TopologicalSpace E :=
  ⨅ u : {u : ℕ → E // InnerCauchy 𝕜 u},
    induced (innerLimit 𝕜 u.val) inferInstance

theorem main :
    ∀ (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E],
      (inferInstance : TopologicalSpace (WeakSpace 𝕜 E)) = weakFromInner 𝕜 E := by
  sorry

end OMA.S_mo_199015
