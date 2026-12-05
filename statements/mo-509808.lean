import Mathlib
/-! # A Fraïssé class without strong amalgamation and with primitive limit
Source: https://mathoverflow.net/questions/509808

Use the countable rational affine line with one ternary relation for each rational ratio. Objects of the age are represented up to isomorphism by the finite induced substructures. -/
namespace OMA.S_mo_509808

def R (t x y z : ℚ) : Prop := z = x + t * (y-x)
/-- Relational embeddings on a subset, represented by total extensions of the map. -/
def Emb (A : Set ℚ) (f : ℚ → ℚ) : Prop := Set.InjOn f A ∧ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ t, R t x y z ↔ R t (f x) (f y) (f z)
def Aut (p : Equiv.Perm ℚ) := Emb Set.univ p

theorem main :
 (∀ (A : Finset ℚ) (f : ℚ → ℚ), Emb (A : Set ℚ) f → ∃ p : Equiv.Perm ℚ, Aut p ∧ ∀ x ∈ A, p x = f x) ∧
 (∀ a b c d : ℚ, a ≠ b → c ≠ d → ∃ p : Equiv.Perm ℚ, Aut p ∧ p a = c ∧ p b = d) ∧
 (∃ A B : Finset ℚ, A ⊆ B ∧ ¬ ∃ f g : ℚ → ℚ, Emb (B : Set ℚ) f ∧ Emb (B : Set ℚ) g ∧ (∀ x ∈ A, f x = g x) ∧ ∀ x ∈ B, ∀ y ∈ B, f x = g y → x ∈ A) := by sorry
end OMA.S_mo_509808
