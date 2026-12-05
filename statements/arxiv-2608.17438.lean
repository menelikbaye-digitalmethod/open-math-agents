import Mathlib

/-!
# Opposite edges of a square carry the same canonical join label in a join-semidistributive lattice

Source: https://arxiv.org/abs/2608.17438, Lemma 3.2 (Koji Matsushita, Sora Miyashita and
Koichiro Tani, "Algebras with straightening laws on join- or meet-semidistributive lattices")

A lattice is join-semidistributive if a ⊔ b = a ⊔ c implies a ⊔ (b ⊓ c) = a ⊔ b. For a cover
relation x ⋖ y in such a lattice, the canonical join label lambda(x, y) is the unique minimal
element of the set of all z with x ⊔ z = y. Lemma 3.2 says that if u ⋖ p ⋖ v and u ⋖ q ⋖ v with
p ≠ q, then lambda(u, p) = lambda(q, v) and lambda(u, q) = lambda(p, v).

Modelling notes. The label is not introduced as a function; instead each of the four labels is an
element assumed to be a minimal element (Mathlib `Minimal`) of the corresponding set, which is the
paper's defining property of lambda. The paper works with finite lattices, where such minimal
elements exist; since existence is a hypothesis here, finiteness and the bounds are not needed and
are not assumed. Only this lemma is stated, not the paper's main theorems on maximal-chain exchange
graphs or on algebras with straightening laws.
-/

namespace OMA.S_arxiv_2608_17438

/-- A lattice is join-semidistributive if `a ⊔ b = a ⊔ c` implies `a ⊔ (b ⊓ c) = a ⊔ b`. -/
def JoinSemidistributive (L : Type*) [Lattice L] : Prop :=
  ∀ a b c : L, a ⊔ b = a ⊔ c → a ⊔ (b ⊓ c) = a ⊔ b

/-- `IsJoinLabel x y j` says that `j` is a minimal element of `{z | x ⊔ z = y}`; for a cover
`x ⋖ y` in a join-semidistributive lattice this is the paper's `j = lambda(x, y)`. -/
def IsJoinLabel {L : Type*} [Lattice L] (x y j : L) : Prop :=
  Minimal (fun z => x ⊔ z = y) j

theorem main : ∀ (L : Type*) [Lattice L], JoinSemidistributive L →
    ∀ u p q v : L, u ⋖ p → u ⋖ q → p ⋖ v → q ⋖ v → p ≠ q →
    ∀ a b c d : L, IsJoinLabel u p a → IsJoinLabel q v b → IsJoinLabel u q c →
      IsJoinLabel p v d → a = b ∧ c = d := by
  sorry

end OMA.S_arxiv_2608_17438
