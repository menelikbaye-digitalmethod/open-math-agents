import Mathlib

/-!
# Are most semigroups nilpotent of degree 3?

Source: https://mathoverflow.net/questions/357489
Credit: @jarrettbranch

A semigroup is nilpotent of degree `3` if every product of `3` elements gives the same result.
*Conjecture. If `S(n)` is the number of isomorphism classes of semigroups with `n` elements, and
`S_3(n)` is the number of isomorphism classes of semigroups with `n` elements that are nilpotent of
degree `3`, then `lim_{n→∞} S_3(n)/S(n) = 1`.*

Conventions:
* A semigroup with `n` elements is an associative operation `m` on `Fin n`; `m₁, m₂` are isomorphic
  when some permutation `σ` has `σ (m₁ a b) = m₂ (σ a) (σ b)` for all `a, b`. `classes P` is the
  number of isomorphism classes of operations with property `P` (isomorphism-invariant here).
* Nilpotent of degree `3`: associative, and some `z` has `(a b) c = z` for all `a, b, c`.
* `main` states the conjecture.
-/

namespace OMA.S_mo_357489

open Filter Topology

/-- Associativity of an operation on `Fin n`. -/
def Assoc {n : ℕ} (m : Fin n → Fin n → Fin n) : Prop := ∀ a b c, m (m a b) c = m a (m b c)

/-- Nilpotency of degree `3`. -/
def Nil3 {n : ℕ} (m : Fin n → Fin n → Fin n) : Prop := Assoc m ∧ ∃ z, ∀ a b c, m (m a b) c = z

/-- The number of isomorphism classes of operations on `Fin n` with property `P`. -/
noncomputable def classes (n : ℕ) (P : (Fin n → Fin n → Fin n) → Prop) : ℕ :=
  Nat.card (Quot fun m₁ m₂ : {m // P m} =>
    ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (m₁.1 a b) = m₂.1 (σ a) (σ b))

/-- The conjecture of mo-357489. -/
theorem main : Tendsto (fun n : ℕ => (classes n Nil3 : ℝ) / classes n Assoc) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_357489
