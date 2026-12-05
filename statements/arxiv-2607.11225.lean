import Mathlib

/-!
# Combinatorial interpretation of the coefficients of the order polynomial of fence posets

Source: https://arxiv.org/abs/2607.11225 (full text https://arxiv.org/html/2607.11225)

Claim (Theorem 1, the paper's main result, stated in the introduction and proved in Section 3 and Appendix A):
for a fence poset `P` of size `n`, with order polynomial `Ω(P, t)` (the number of maps `f : P → [t]` with
`f x ≤ f y` whenever `x ≤ y`), we have `n! · Ω(P, t) = ∑_{σ ∈ S_n} t ^ bl_P(σ)`, where `bl_P(σ)` is the number of
blocks in the unique valid block partition of the labelled fence poset `(P, σ)` (Definition 3.1, 3.2, Lemma 3.3).

Conventions (all as in Section 2.3 and 3 of the paper):
* The fence poset has ground set `{z_1, …, z_n}` and descent positions `2 ≤ α_1 < … ≤ n` (the finset `D`); the Hasse
  diagram is the path `z_1 – z_2 – … – z_n` and `z_{α-1} ≻ z_α` exactly for `α ∈ D`, otherwise `z_{α-1} ≺ z_α`.
  In Lean the element `z_i` is `(i - 1 : Fin n)`.
* An element is a descent element if it is lower than the element at its left; it is an ascent element if it is
  greater than the element at its left or is the leftmost element.
* A labeling is a bijection `σ : P → {1, …, n}` (here `Equiv.Perm (Fin n)`), so `S_n` is the sum over all `σ`.
* A block (Definition 3.1) is a connected subposet (an interval of positions), whose leftmost element `x` is the root,
  such that every other element `y` has `σ y < σ x` if `y` is an ascent element and `σ y > σ x` if `y` is a descent
  element. A block partition is valid (Definition 3.2) if `B_i < B_j` in the poset (some `y ∈ B_i`, `z ∈ B_j` with
  `y < z`) implies `σ(root B_i) < σ(root B_j)`. By Lemma 3.3 a valid block partition exists and is unique; `bl` is its
  number of blocks (here taken as the least size of a valid block partition, which is that number).
* The identity is stated for every natural number `t` (both sides are polynomials in `t`, so this is the polynomial
  identity of the paper).
-/

namespace OMA.S_arxiv_2607_11225

/-- The descent set `D ⊆ {2, …, n}` is one-indexed: position `i` is a descent iff `i ∈ D`.
The element `x : Fin n` (zero-indexed) is a descent element iff `x + 1 ∈ D`. -/
def IsDescent {n : ℕ} (D : Finset ℕ) (x : Fin n) : Prop := x.val + 1 ∈ D

/-- Cover relation of the fence poset: `x ⋖ y`. Either `y` is the right neighbour of `x` and `y` is an ascent
element, or `x` is the right neighbour of `y` and `x` is a descent element. -/
def Cover {n : ℕ} (D : Finset ℕ) (x y : Fin n) : Prop :=
  (y.val = x.val + 1 ∧ ¬ IsDescent D y) ∨ (x.val = y.val + 1 ∧ IsDescent D x)

/-- The order of the fence poset: reflexive transitive closure of the cover relation. -/
def PLE {n : ℕ} (D : Finset ℕ) (x y : Fin n) : Prop := Relation.ReflTransGen (Cover D) x y

/-- The strict order of the fence poset. -/
def PLT {n : ℕ} (D : Finset ℕ) (x y : Fin n) : Prop := PLE D x y ∧ x ≠ y

/-- The order polynomial `Ω(P, t)`: number of maps `f : P → [t]` with `f x ≤ f y` whenever `x ≤ y` in `P`. -/
noncomputable def orderPoly {n : ℕ} (D : Finset ℕ) (t : ℕ) : ℕ :=
  Nat.card {f : Fin n → Fin t // ∀ x y, PLE D x y → f x ≤ f y}

/-- A block of the labelled fence poset `(P, σ)` (Definition 3.1): an interval of positions whose leftmost
element `x` (the root) satisfies: every other `y` in the block has `σ y < σ x` when `y` is an ascent element and
`σ y > σ x` when `y` is a descent element. -/
def IsBlock {n : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin n)) (B : Finset (Fin n)) : Prop :=
  B.Nonempty ∧ (∀ a ∈ B, ∀ c ∈ B, ∀ b : Fin n, a ≤ b → b ≤ c → b ∈ B) ∧
    ∃ x ∈ B, (∀ y ∈ B, x ≤ y) ∧
      ∀ y ∈ B, y ≠ x → ((¬ IsDescent D y → σ y < σ x) ∧ (IsDescent D y → σ x < σ y))

/-- A valid block partition (Definition 3.2): a partition of the ground set into blocks such that whenever two
distinct blocks `B < C` in the poset (some `y ∈ B`, `z ∈ C` with `y < z`), the root of `B` has a smaller label
than the root of `C`. -/
def IsValidBlockPartition {n : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin n))
    (Q : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  (∀ B ∈ Q.parts, IsBlock D σ B) ∧
    ∀ B ∈ Q.parts, ∀ C ∈ Q.parts, B ≠ C → (∃ y ∈ B, ∃ z ∈ C, PLT D y z) →
      ∀ x ∈ B, ∀ x' ∈ C, (∀ y ∈ B, x ≤ y) → (∀ z ∈ C, x' ≤ z) → σ x < σ x'

/-- The block statistic `bl_P(σ)`: the number of blocks of the (unique, by Lemma 3.3) valid block partition. -/
noncomputable def bl {n : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  sInf {k | ∃ Q : Finpartition (Finset.univ : Finset (Fin n)),
    IsValidBlockPartition D σ Q ∧ Q.parts.card = k}

/-- Theorem 1 of the paper: for a fence poset `P` of size `n` with descent set `D ⊆ {2, …, n}`,
`n! · Ω(P, t) = ∑_{σ ∈ S_n} t ^ bl_P(σ)`. -/
theorem main : ∀ (n : ℕ) (D : Finset ℕ), D ⊆ Finset.Icc 2 n → ∀ t : ℕ,
    n.factorial * orderPoly (n := n) D t = ∑ σ : Equiv.Perm (Fin n), t ^ bl D σ := by
  sorry

end OMA.S_arxiv_2607_11225
