import Mathlib
/-! # What subspaces of n-tuples of rational functions can be the solution space to a system of differential equations?
https://mathoverflow.net/questions/36480
An intrinsic criterion: a uniform finite jet order separates every outside vector from the rational span of the subspace's jets.
-/
namespace OMA.S_mo_36480
open scoped BigOperators
abbrev K := RatFunc ℂ
noncomputable def dx (f : K) : K := (algebraMap (Polynomial ℂ) K (f.num.derivative * f.denom - f.num * f.denom.derivative)) / (algebraMap (Polynomial ℂ) K f.denom)^2
abbrev J (n d : ℕ) := (Fin n × Fin d) → K
noncomputable def jet {n : ℕ} (d : ℕ) (f : Fin n → K) : J n d := fun p => dx^[p.2.val] (f p.1)
noncomputable def jetRank {n : ℕ} (d : ℕ) (S : Set (Fin n → K)) := Module.finrank K (Submodule.span K (jet d '' S))
theorem main : ∀ (n : ℕ) (V : Submodule ℂ (Fin n → K)),
 (∃ (m d : ℕ) (a : Fin m → Fin n × Fin d → K), ∀ f, f ∈ V ↔ ∀ i, ∑ p, a i p * jet d f p = 0) ↔
 ∃ d, ∀ (f : Fin n → K), f ∉ V → jetRank d (↑V : Set (Fin n → K)) < jetRank d (insert f (↑V : Set (Fin n → K))) := by sorry
end OMA.S_mo_36480
