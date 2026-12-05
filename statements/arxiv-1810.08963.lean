import Mathlib

/-!
# The semigroup ({1, 3, 4, 6, 7}, ⊕_S, ≤): associativity, blocks and two types of pairs of balls

Source: https://arxiv.org/abs/1810.08963 (Matěj Konečný, Semigroup-valued metric spaces,
Example 4.15 (Types of pairs of blocks); ⊕_S is defined in Example 1.3 (1), blocks in Section 4.1,
block equivalences and balls at the start of Section 4.2)

> Let S = {1, 3, 4, 6, 7}. One can verify that ⊕_S (see Example 1.3) is well-defined and
> associative. 𝐌 = (S, ⊕_S, ≤) has three blocks: 𝟎, {1} and the rest. For every pair of distinct
> balls of diameter 1 in an 𝐌-metric space it holds that either all distances between them are
> from {3, 4} or they are from {6, 7}.

with the definitions

> Let S be a set of positive reals and for a, b ∈ S define a ⊕_S b = sup{c ∈ S; c ≤ a + b}.
> We say that 𝐌 is archimedean if for every a, b ∈ M there is a positive integer n such that
> n × a ⪰ b. [n × a = a ⊕ a ⊕ ⋯ ⊕ a, n times.] A block 𝐁 of 𝐌 is either a subset of M such
> that it induces a maximal archimedean subsemigroup of 𝐌 or a special block 𝟎 (corresponding to
> the empty set).
> [(A, d) is an 𝐌-metric space if] for every x, y, z ∈ A it holds that
> d({x, z}) ⪯ d({x, y}) ⊕ d({y, z}).
> A block equivalence ∼_𝐁 on vertices of 𝐀 is given by u ∼_𝐁 v whenever there exists a ∈ 𝐁 such
> that d(u, v) ⪯ a. A ball of diameter 𝐁 in 𝐀 is any equivalence class of ∼_𝐁 in 𝐀.

What is stated: all four claims of the example. (1) well-definedness: a ⊕_S b ∈ S for a, b ∈ S;
(2) associativity of ⊕_S on S; (3) the blocks other than the special block 𝟎 (which is added by
definition) are exactly {1} and {3, 4, 6, 7}; (4) in every 𝐌-metric space, for any two distinct
balls of diameter {1}, either every distance between a point of the first and a point of the second
is 3 or 4, or every such distance is 6 or 7.

Conventions: S is the finset {1, 3, 4, 6, 7} of natural numbers, and a ⊕_S b is `op a b`, the
supremum (= maximum) of the finite set {c ∈ S : c ≤ a + b}, which is nonempty for a, b ∈ S since
1 ≤ a + b; this is the same operation as for S viewed as a set of positive reals. The order is
the usual order of ℕ. `times n a` is n × a for n ≥ 1. A subset B ⊆ S (a finset) is an archimedean
subsemigroup when it is closed under ⊕_S and for all a, b ∈ B some n ≥ 1 has b ≤ n × a;
`IsBlock B` says it is a maximal one. An 𝐌-metric space is a type A with d : A → A → ℕ, where
d x y ∈ S for x ≠ y, d is symmetric, and the triangle inequality holds for pairwise distinct
x, y, z (d is only defined on 2-element subsets in the source, its diagonal values are ignored).
`sim1 d u v` is u ∼_{1} v: u = v or d(u, v) ≤ 1 (so u ∼ u, matching the convention that ∼_𝟎 is
equality); `ball d u` is the class {v | u ∼_{1} v}.
-/

namespace OMA.S_arxiv_1810_08963

/-- The distance set S = {1, 3, 4, 6, 7}. -/
def S : Finset ℕ := {1, 3, 4, 6, 7}

/-- a ⊕_S b = sup {c ∈ S : c ≤ a + b}. -/
def op (a b : ℕ) : ℕ := (S.filter (fun c => c ≤ a + b)).sup id

/-- `times n a` = n × a = a ⊕_S ⋯ ⊕_S a (n times) for n ≥ 1 (the value at n = 0 is unused). -/
def times : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, a => a
  | (n + 2), a => op (times (n + 1) a) a

/-- B ⊆ S is closed under ⊕_S and archimedean. -/
def IsArchSubsemigroup (B : Finset ℕ) : Prop :=
  B ⊆ S ∧ (∀ a ∈ B, ∀ b ∈ B, op a b ∈ B) ∧ (∀ a ∈ B, ∀ b ∈ B, ∃ n, 1 ≤ n ∧ b ≤ times n a)

/-- B is a (non-special) block: a maximal archimedean subsemigroup. -/
def IsBlock (B : Finset ℕ) : Prop :=
  IsArchSubsemigroup B ∧ ∀ B' : Finset ℕ, IsArchSubsemigroup B' → B ⊆ B' → B' = B

/-- (A, d) is an (S, ⊕_S, ≤)-metric space. -/
def IsSMetric {A : Type} (d : A → A → ℕ) : Prop :=
  (∀ x y, x ≠ y → d x y ∈ S) ∧ (∀ x y, d x y = d y x) ∧
  (∀ x y z, x ≠ y → y ≠ z → x ≠ z → d x z ≤ op (d x y) (d y z))

/-- The block equivalence of the block {1}. -/
def sim1 {A : Type} (d : A → A → ℕ) (u v : A) : Prop := u = v ∨ d u v ≤ 1

/-- The ball of diameter {1} containing u. -/
def ball {A : Type} (d : A → A → ℕ) (u : A) : Set A := {v | sim1 d u v}

theorem main :
    (∀ a ∈ S, ∀ b ∈ S, op a b ∈ S) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, op (op a b) c = op a (op b c)) ∧
    (∀ B : Finset ℕ, IsBlock B ↔ (B = {1} ∨ B = {3, 4, 6, 7})) ∧
    (∀ (A : Type) (d : A → A → ℕ), IsSMetric d → ∀ u0 v0 : A, ball d u0 ≠ ball d v0 →
      (∀ u ∈ ball d u0, ∀ v ∈ ball d v0, d u v = 3 ∨ d u v = 4) ∨
      (∀ u ∈ ball d u0, ∀ v ∈ ball d v0, d u v = 6 ∨ d u v = 7)) := by
  sorry

end OMA.S_arxiv_1810_08963
