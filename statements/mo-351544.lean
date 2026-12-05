import Mathlib
/-! # Relative projectivness and tensor products
https://mathoverflow.net/questions/351544

Relative projectivity is expressed by lifting across G-maps that split over H.
No finiteness assumptions are imposed on the group pair. -/
namespace OMA.S_mo_351544
universe u
variable {R G V W : Type u} [CommRing R] [Group G] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
def EquivMap (a : Representation R G V) (b : Representation R G W) (f : V →ₗ[R] W) := ∀ g v, f (a g v) = b g (f v)
def Relative (H : Subgroup G) (a : Representation R G V) :=
  ∀ (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (b : Representation R G M) (c : Representation R G N) (q : M →ₗ[R] N), EquivMap b c q → ∀ s : N →ₗ[R] M, (∀ n, q (s n) = n) → (∀ h : H, ∀ n, s (c h n) = b h (s n)) → ∀ f : V →ₗ[R] N, EquivMap a c f → ∃ l : V →ₗ[R] M, EquivMap a b l ∧ ∀ v, q (l v) = f v
theorem main : ∀ (H : Subgroup G) (a : Representation R G V) (x : Representation R G W), Relative H a → Relative H (a.tprod x) := by sorry
end OMA.S_mo_351544
