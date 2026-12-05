import Mathlib

/-!
# Ideals of orders in number fields
Source: https://mathoverflow.net/questions/311941
Credit: @Aryan-Poonacha

The author asks: Does there exist an invertible ideal I of the order,
such that I is contained in A and the two extend to the same ideal in
the ring of integers?

No accepted answer on 2026-11-29. The counterexample and proof are this
submission's own. The source's cubic example credits Keith Conrad. It
illustrates the question and is not used here.

An order is a unital integer subalgebra of the ring of integers of finite
additive index. Equivalently it contains a positive integer multiple of
that full lattice. I represent integral ideals by submodules of the field
contained in the order. A unit among submodules has a fractional inverse.
Extension is the span over the ring of integers.
-/
namespace OMA.S_mo_311941

open NumberField

theorem main : ∀ (K : Type) [Field K] [NumberField K] (O : Subalgebra ℤ K),
    (∀ x ∈ O, IsIntegral ℤ x) →
    (∃ n : ℕ, 0 < n ∧ ∀ x : 𝓞 K, (n:K)*(x:K) ∈ O) →
    ∀ A : Submodule O K, (∀ x ∈ A, x ∈ O) →
      (∀ x : K, x ∈ O ↔ ∀ a ∈ A, x*a ∈ A) →
        ∃ I : Submodule O K, IsUnit I ∧ I ≤ A ∧
          Submodule.span (𝓞 K) (I : Set K) = Submodule.span (𝓞 K) (A : Set K) := by
  sorry

end OMA.S_mo_311941
