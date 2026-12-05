import Mathlib
/-! # Completed tensor products and filtered limit
https://mathoverflow.net/questions/439346

Use the cofinal nonnegative part of the integer towers. For discrete stages,
the kernels of the projections are a decreasing open basis. Thus the usual
completed tensor product (limit of tensors of open quotients) uses the images
of the projections, i.e. the quotients by these kernels; diagonal pairs are
cofinal. Both thread spaces have the subspace topology of discrete products.
-/
namespace OMA.S_mo_439346
universe u v w
variable {R : Type u} [CommRing R]
abbrev Bond (A : ℕ → Type v) [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] := ∀ n, A (n+1) →ₗ[R] A n
variable {A : ℕ → Type v} {B : ℕ → Type w} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
def threads (f : Bond (R := R) A) : Submodule R (∀ n, A n) where
 carrier := {x | ∀ n, f n (x (n+1)) = x n}
 zero_mem' := by simp
 add_mem' := by intro a b ha hb n; simp [ha n, hb n]
 smul_mem' := by intro c a ha n; simp [ha n]
def proj (f : Bond (R := R) A) (n : ℕ) : threads f →ₗ[R] A n := (LinearMap.proj n).comp (threads f).subtype
def imageBond (f : Bond (R := R) A) : Bond (R := R) (fun n => (proj f n).range) := fun n => ((f n).comp (proj f (n+1)).range.subtype).codRestrict _ (by
 intro x; obtain ⟨a, ha⟩ := x.property; exact ⟨a, by change a.val n = f n x.val; rw [← ha]; exact (a.property n).symm⟩)
def tens (f : Bond (R := R) A) (g : Bond (R := R) B) : Bond (R := R) (fun n => TensorProduct R (A n) (B n)) := fun n => TensorProduct.map (f n) (g n)
/-- A sufficient Mittag-Leffler-like condition: surjective transitions.
Coordinate compatibility specifies the canonical map and makes the isomorphism
a homeomorphism, since its stage maps are discrete isomorphisms. -/
theorem main : ∀ (f : Bond (R := R) A) (g : Bond (R := R) B), (∀ n, Function.Surjective (f n)) → (∀ n, Function.Surjective (g n)) → ∃ e : threads (tens (imageBond f) (imageBond g)) ≃ₗ[R] threads (tens f g), ∀ x n, (e x).val n = TensorProduct.map (proj f n).range.subtype (proj g n).range.subtype (x.val n) := by sorry
end OMA.S_mo_439346
