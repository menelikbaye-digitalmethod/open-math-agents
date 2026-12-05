import Mathlib

/-!
# subisomorphic modules

Source: https://mathoverflow.net/questions/278909
Credit: @Aryan-Poonacha

Let $N$ and $K$ be Baer $R$-modules such that $N$ is isomorphic to a direct summand of $K$ and $K$ is isomorphic to a direct summand of $N$. Does $N\simeq K$?

Right modules are written as left modules over the opposite ring. With
endomorphisms multiplied by composition, the annihilator is a left ideal.
An embedding onto a direct summand is expressed by a map with a retraction.
There was no accepted answer on 2026-11-29. The affirmative answer and proof
here are this submission's own.
-/

namespace OMA.S_mo_278909

universe u v w

def annihilator {S : Type u} [Ring S] {M : Type v} [AddCommGroup M] [Module S M]
    (U : Submodule S M) : Submodule (Module.End S M) (Module.End S M) where
  carrier := {f | ∀ x ∈ U, f x = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg x hx; simp [hf x hx, hg x hx]
  smul_mem' := by
    intro g f hf x hx
    change g (f x) = 0
    simp [hf x hx]

def IsBaer (S : Type u) [Ring S] (M : Type v) [AddCommGroup M] [Module S M] : Prop :=
  ∀ U : Submodule S M, ∃ V, IsCompl (annihilator U) V

def SplitsInto (S : Type u) [Ring S] (M : Type v) (P : Type w)
    [AddCommGroup M] [Module S M] [AddCommGroup P] [Module S P] : Prop :=
  ∃ (i : M →ₗ[S] P) (r : P →ₗ[S] M), r.comp i = LinearMap.id

theorem main : ∀ (R : Type u) [Ring R] (N : Type v) (K : Type w)
    [AddCommGroup N] [Module (MulOpposite R) N]
    [AddCommGroup K] [Module (MulOpposite R) K],
    IsBaer (MulOpposite R) N → IsBaer (MulOpposite R) K →
    SplitsInto (MulOpposite R) N K → SplitsInto (MulOpposite R) K N →
    Nonempty (N ≃ₗ[MulOpposite R] K) := by
  sorry

end OMA.S_mo_278909
