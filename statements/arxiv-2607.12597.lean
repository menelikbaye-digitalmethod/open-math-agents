import Mathlib

/-!
# Pinned-spine graceful labelings of comb full binary trees

Source: https://arxiv.org/abs/2607.12597, Theorem 2.4 (Bogdan Dumitru and Mihai
Nacu, Alternating extremes in graceful labelings of full binary trees and spider
trees).

For ℓ ≥ 1 the comb full binary tree C_ℓ has internal vertices v_0, …, v_{ℓ-1}
and leaves w_0, …, w_{ℓ-1}, v_ℓ, where v_i has the two children v_{i+1} and w_i.
It has n = 2ℓ + 1 vertices and its 2ℓ edges are the spine edges v_i v_{i+1} and
the teeth v_i w_i (0 ≤ i < ℓ). The spine v_0 v_1 ⋯ v_ℓ is a longest root-to-leaf
path (the leaf w_i has depth i + 1 ≤ ℓ).

A graceful labeling of a tree on n vertices is an injective labeling of the
vertices by {0, 1, …, n - 1} whose edge differences |f(x) - f(y)| are exactly
{1, …, n - 1}; since a tree has n - 1 edges this means the differences are
pairwise distinct and lie in {1, …, n - 1}. The alternating extreme spine
assignment puts s(v_i) = i/2 for even i and s(v_i) = n - 1 - (i - 1)/2 for odd i
on the spine, that is 0, n - 1, 1, n - 2, … . The paper proves that for every
ℓ ≥ 1 the comb C_ℓ has a graceful labeling that restricts to the alternating
extreme spine assignment on the spine (the pinned-spine conjecture for combs).

Vertices are `Sum.inl i` for v_i (i ≤ ℓ) and `Sum.inr i` for w_i (i < ℓ); edges
are `Sum.inl i` for v_i v_{i+1} and `Sum.inr i` for v_i w_i.
-/

namespace OMA.S_arxiv_2607_12597

/-- The vertices of the comb `C_ℓ`: spine vertices `v_0, …, v_ℓ` and teeth
`w_0, …, w_{ℓ-1}`. -/
abbrev Vert (ℓ : ℕ) := Fin (ℓ + 1) ⊕ Fin ℓ

/-- The edges of the comb `C_ℓ`, as pairs of vertices: spine edge `v_i v_{i+1}`
and tooth `v_i w_i`. -/
def ends (ℓ : ℕ) : Fin ℓ ⊕ Fin ℓ → Vert ℓ × Vert ℓ
  | Sum.inl i => (Sum.inl i.castSucc, Sum.inl i.succ)
  | Sum.inr i => (Sum.inl i.castSucc, Sum.inr i)

/-- The difference |f(x) - f(y)| along an edge. -/
def diff {ℓ : ℕ} (f : Vert ℓ → ℕ) (e : Fin ℓ ⊕ Fin ℓ) : ℕ :=
  Int.natAbs ((f (ends ℓ e).1 : ℤ) - f (ends ℓ e).2)

/-- `f` is a graceful labeling of `C_ℓ` (which has `2ℓ + 1` vertices). -/
def IsGraceful {ℓ : ℕ} (f : Vert ℓ → ℕ) : Prop :=
  (∀ x, f x < 2 * ℓ + 1) ∧ Function.Injective f ∧ Function.Injective (diff f) ∧
    ∀ e, 1 ≤ diff f e ∧ diff f e ≤ 2 * ℓ

/-- The alternating extreme spine assignment `0, n - 1, 1, n - 2, …` on `n` labels. -/
def spineLabel (n i : ℕ) : ℕ := if i % 2 = 0 then i / 2 else n - 1 - (i - 1) / 2

theorem main : ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ f : Vert ℓ → ℕ,
    IsGraceful f ∧ ∀ i : Fin (ℓ + 1), f (Sum.inl i) = spineLabel (2 * ℓ + 1) i := by
  sorry

end OMA.S_arxiv_2607_12597
