import Mathlib
/-! # When is a quotient of an affine scheme by a group scheme action a uniform categorical quotient?
https://mathoverflow.net/questions/404989

Counterexample for a constant (not quasi-compact) group scheme over ℤ. Its group is the finitely supported bit flips on the two sheets of Spec(A × A). Invariants are the diagonal A. Localize on the quotient by the cofinite idempotents: base change of the two sheets is again two sheets, but every individual flip becomes trivial. We express failure of the categorical property by an invariant function (map to the affine line) not pulled back from the quotient.
-/
namespace OMA.S_mo_404989
abbrev A := ℕ → ℤ
abbrev G := ℕ →₀ ZMod 2
def swapBits (g : G) (x : A × A) : A × A :=
 ((fun i => if g i = 0 then x.1 i else x.2 i), (fun i => if g i = 0 then x.2 i else x.1 i))
def S : Submonoid A where
 carrier := {a | ∀ᶠ i in Filter.atTop, a i = 1}
 one_mem' := Filter.Eventually.of_forall fun _ => rfl
 mul_mem' := by intro x y hx hy; filter_upwards [hx,hy] with i hi hj; change x i * y i = 1; rw [hi,hj,mul_one]
abbrev B := Localization S
def bc (x : A × A) : B × B := (algebraMap A B x.1, algebraMap A B x.2)
theorem main :
 (∀ x : A × A, (∀ g, swapBits g x = x) ↔ ∃ a : A, x = (a,a)) ∧
 Module.Flat A B ∧ (∀ g x, bc (swapBits g x) = bc x) ∧
 (∃ y : B × B, ∀ b : B, y ≠ (b,b)) := by sorry
end OMA.S_mo_404989
