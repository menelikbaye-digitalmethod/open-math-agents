import Mathlib

/-!
# Associated barrelled topology of norm topology on $C_c(X)$

Source: https://mathoverflow.net/questions/353495
Credit: @Aryan-Poonacha
I would like to know whether $\eta^\beta = \tau$
Yes. On 2026-11-29 UTC I read the question and displayed comments.
There was no accepted answer. The question gives the sigma-compact
case; yada (2020-02-27) gives a truncation argument in the discrete
case, and user131781 (2020-02-28) suggests using partitions of unity.
Only the Lean formalization is this submission's own. The strong
topology uses weakly bounded families of norm-continuous forms.
The result includes paracompact spaces. The later equalities for the
associated barrelled and ultrabornological topologies are left implicit
in the chain of inclusions in the question.
-/

namespace OMA.S_mo_353495

def inductiveLimitTopology (X : Type*) (𝕜 : Type*) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [RCLike 𝕜] : TopologicalSpace (CompactlySupportedContinuousMap X 𝕜) :=
  let E := CompactlySupportedContinuousMap X 𝕜
  TopologicalSpace.generateFrom { U : Set E | ∃ p : Seminorm 𝕜 E,
    (∀ K : Set X, IsCompact K → ∃ M : ℝ, ∀ f : E,
      (∀ x : X, x ∉ K → f x = 0) → (∀ x : X, ‖f x‖ ≤ 1) → p f ≤ M) ∧
    ∃ (a : E) (r : ℝ), 0 < r ∧ U = { f : E | p (f - a) < r } }

def strongTopology (X : Type*) (𝕜 : Type*) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [RCLike 𝕜] : TopologicalSpace (CompactlySupportedContinuousMap X 𝕜) :=
  let E := CompactlySupportedContinuousMap X 𝕜
  TopologicalSpace.generateFrom { U : Set E | ∃ A : Set (E →ₗ[𝕜] 𝕜),
    (∀ L ∈ A, ∃ M : ℝ, ∀ f : E, (∀ x : X, ‖f x‖ ≤ 1) → ‖L f‖ ≤ M) ∧
    (∀ f : E, ∃ M : ℝ, ∀ L ∈ A, ‖L f‖ ≤ M) ∧
    ∃ (a : E) (r : ℝ), 0 < r ∧
      U = { f : E | ∃ s : ℝ, s < r ∧ ∀ L ∈ A, ‖L (f - a)‖ ≤ s } }

theorem main :
    ∀ (X : Type*) (𝕜 : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
      [RCLike 𝕜], strongTopology X 𝕜 = inductiveLimitTopology X 𝕜 := by
  sorry

end OMA.S_mo_353495
