import Mathlib
/-! # Extension-field subgroups of GL(n,K)
https://mathoverflow.net/questions/303976

Does the join always exhaust the automorphisms over the intersection? -/
namespace OMA.S_mo_303976
open Matrix
abbrev M (n : ℕ) (K : Type*) := Matrix (Fin n) (Fin n) K
def aut {n : ℕ} {K : Type*} [Field K] (S : Set (M n K)) : Subgroup (M n K)ˣ where
  carrier := {g | ∀ x ∈ S, Commute (g : M n K) x}
  one_mem' := fun x _ => Commute.one_left x
  mul_mem' := fun ha hb x hx => (ha x hx).mul_left (hb x hx)
  inv_mem' := fun h x hx => (h x hx).units_inv_left

theorem main : ∀ (n : ℕ) (K E F : Type) [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F] [FiniteDimensional K E] [FiniteDimensional K F] (e : E →ₐ[K] M n K) (f : F →ₐ[K] M n K), aut (Set.range e) ⊔ aut (Set.range f) = aut (Set.range e ∩ Set.range f) := by sorry
end OMA.S_mo_303976
