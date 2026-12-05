import Mathlib

/-!
# Switching preserves the complete lift matroid

Weili Guo and Michele Torielli, *On the Falk invariant of Shi and Linial
arrangements*, Corollary 3.5 in the representation of Definition 3.6
and Theorem 3.8.
https://arxiv.org/abs/2101.04517

The extra ground-set element indexes the hyperplane at infinity.
Each other element is an oriented edge of an additive rational gain
graph, including separate labels for parallel edges. Switching by a
vertex potential preserves every independent set of the canonical
complete lift representation.
-/

namespace OMA.S_arxiv_2101_04517

def liftCoordinate {V : Type*} (v : Option V) : (Option V → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.proj (φ := fun _ : Option V => ℚ) v

def liftNormal {V E : Type*} (src dst : E → V) (gain : E → ℚ) :
    Option E → ((Option V → ℚ) →ₗ[ℚ] ℚ)
  | none => liftCoordinate none
  | some e => liftCoordinate (some (src e)) - liftCoordinate (some (dst e)) +
      gain e • liftCoordinate none

theorem main : ∀ {V E : Type*} [Finite V] [Finite E]
    (src dst : E → V) (gain : E → ℚ) (potential : V → ℚ) (S : Set (Option E)),
    LinearIndepOn ℚ (liftNormal src dst gain) S ↔
      LinearIndepOn ℚ
        (liftNormal src dst (fun e => -potential (src e) + gain e + potential (dst e))) S := by
  sorry

end OMA.S_arxiv_2101_04517
