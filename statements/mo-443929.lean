import Mathlib
/-! # Multiplicativity of Tot_n
https://mathoverflow.net/questions/443929

Discrete cosimplicial rings: a partial totalization is a compatible section on the truncated simplex category. For discrete values these sections also compute the space-valued homotopy limit. The assertion below is a necessary condition for the requested filtered multiplication: products must restrict to the levelwise product at every common lower stage. No bilinearity, associativity, or unitality is demanded, so a disproof rules out even this weaker form of the proposed maps. -/
namespace OMA.S_mo_443929
open CategoryTheory
abbrev CR := SimplexCategory ⥤ RingCat.{0}
abbrev Ix (n : ℕ) := {a : SimplexCategory // a.len ≤ n}
def Tot (R : CR) (n : ℕ) : Subring ((a : Ix n) → R.obj a.val) where
 carrier := {x | ∀ (a b : Ix n) (f : a.val ⟶ b.val), R.map f (x a) = x b}
 mul_mem' := by intro x y hx hy a b f; change R.map f (x a * y a) = x b * y b; rw [map_mul, hx a b f, hy a b f]
 add_mem' := by intro x y hx hy a b f; change R.map f (x a + y a) = x b + y b; rw [map_add, hx a b f, hy a b f]
 neg_mem' := by intro x hx a b f; change R.map f (-x a) = -x b; rw [map_neg, hx a b f]
 one_mem' := by intro a b f; exact map_one _
 zero_mem' := by intro a b f; exact map_zero _
/-- Compatibility with the induced multiplication after restriction to any common lower stage. -/
theorem main : ∀ R : CR, ∃ p : ∀ i j, Tot R i → Tot R j → Tot R (i+j), ∀ i j x y (a : SimplexCategory) (hi : a.len ≤ i) (hj : a.len ≤ j), (p i j x y).val ⟨a, by omega⟩ = x.val ⟨a,hi⟩ * y.val ⟨a,hj⟩ := by sorry
end OMA.S_mo_443929
