import Mathlib
/-! # Incidence relations of subspaces with infinite descending flags
https://mathoverflow.net/questions/374817 -/
namespace OMA.S_mo_374817
variable {K : Type*} [Field K] {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
def Agree (n : ℕ) (x y : ∀ i, V i) : Prop := ∀ i < n, x i = y i
def Full (S : Submodule K (∀ i, V i)) : Prop := ∀ n x, ∃ s : S, Agree n s.val x
/-- The complete invariant is the abstract filtered space, without its embedding. -/
theorem main : ∀ (S T : Submodule K (∀ i, V i)), Full S → Full T →
 ( (∃ b : (∀ i, V i) ≃ₗ[K] (∀ i, V i), S.map b.toLinearMap = T ∧ ∀ n x, Agree n (b x) 0 ↔ Agree n x 0) ↔
   ∃ f : S ≃ₗ[K] T, ∀ n (s : S), Agree n (f s).val 0 ↔ Agree n s.val 0 ) := by sorry
end OMA.S_mo_374817
