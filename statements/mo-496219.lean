import Mathlib
/-! # How to achieve the PBW property?
https://mathoverflow.net/questions/496219

A filtered (classical PBW) criterion: given the ordered power-product basis,
require the generator commutators to be scalar-plus-linear. Then reordering
any word changes it only in strictly lower tensor degree. In particular the
length filtration has the ordered basis degree by degree, and the leading
product is sorted concatenation, as in the polynomial algebra.
-/
namespace OMA.S_mo_496219
variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}
def word (x : Fin n → A) (w : List (Fin n)) : A := (w.map x).prod
def low (x : Fin n → A) (d : ℕ) : Submodule K A := Submodule.span K {a | ∃ w, w.length < d ∧ word x w = a}
abbrev Ordered (n : ℕ) := {w : List (Fin n) // w.Pairwise (· ≤ ·)}
theorem main : ∀ (x : Fin n → A) (b : Module.Basis (Ordered n) K A),
    (∀ w, b w = word x w.val) →
    (∀ i j, x i * x j - x j * x i ∈ low (K := K) x 2) →
    (∀ u v : List (Fin n), u.Perm v → word x u - word x v ∈ low (K := K) x u.length) ∧
    (∀ d, low (K := K) x d = Submodule.span K {a | ∃ w : Ordered n, w.val.length < d ∧ b w = a}) := by sorry
end OMA.S_mo_496219
