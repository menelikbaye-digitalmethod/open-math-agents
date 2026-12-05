import Mathlib
/-! # Stability property for differential graded algebras
https://mathoverflow.net/questions/331681

Alternative homotopy colimit: apply the group algebra degreewise to the Čech nerve
of the quotient. The augmented realization maps to the quotient group algebra. We
state the quasi-isomorphism as exactness of the unnormalized augmented chains,
fiberwise in the coset grading. In degree n-1 a basis element in grading c is a
tuple of n lifts of c. The empty tuple represents c in the target group algebra.
-/
namespace OMA.S_mo_331681
abbrev Tuples (F : Type*) : ℕ → Type _
| 0 => PUnit
| n+1 => F × Tuples F n
abbrev Chains (k F : Type*) [Zero k] (n : ℕ) := Tuples F n →₀ k
noncomputable def prepend {k F : Type*} [Field k] {n : ℕ} (a : F) : Chains k F n →ₗ[k] Chains k F (n+1) := Finsupp.lmapDomain k k (fun t => (a,t))
noncomputable def boundary {k F : Type*} [Field k] : (n : ℕ) → Chains k F (n+1) →ₗ[k] Chains k F n
| 0 => Finsupp.lmapDomain k k (fun _ => PUnit.unit)
| n+1 => Finsupp.linearCombination k (fun t : F × Tuples F (n+1) => Finsupp.single t.2 (1 : k) - prepend t.1 (boundary n (Finsupp.single t.2 1)))
theorem main : ∀ (k B C : Type*) [Field k] [Group B] [Group C] (π : B →* C), Function.Surjective π → ∀ c : C, let F := {b : B // π b = c}; Function.Surjective (boundary (k := k) (F := F) 0) ∧ ∀ n : ℕ, LinearMap.range (boundary (k := k) (F := F) (n+1)) = LinearMap.ker (boundary (k := k) (F := F) n) := by sorry
end OMA.S_mo_331681
