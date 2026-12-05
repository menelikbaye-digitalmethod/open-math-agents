import Mathlib
/-! # Differential operators on a nonreduced algebra
Source: https://mathoverflow.net/questions/357227

An example answering the question is the algebra of dual numbers over any
characteristic-zero field: every linear endomorphism is a differential operator
of order at most two, and some have order exactly two. Thus the definition
continues to give nontrivial operators in the presence of nilpotents.
-/
namespace OMA.S_mo_357227
abbrev Dual (K : Type) := TrivSqZeroExt K K
def comm {K : Type} [Field K] (D : Dual K → Dual K) (a : Dual K) : Dual K → Dual K :=
 fun x => D (a * x) - a * D x
def Order {K : Type} [Field K] : ℕ → (Dual K → Dual K) → Prop
 | 0, D => ∀ a x, D (a * x) = a * D x
 | n+1, D => ∀ a, Order n (comm D a)
theorem main : ∀ (K : Type) [Field K] [CharZero K],
 (∃ e : Dual K, e ≠ 0 ∧ e * e = 0) ∧
 (∀ D : Dual K →ₗ[K] Dual K, Order 2 D) ∧
 (∃ D : Dual K →ₗ[K] Dual K, Order 2 D ∧ ¬ Order 1 D) := by sorry
end OMA.S_mo_357227
