import Mathlib

/-!
# Minimum size for a planar bipartite graph with a prescribed power of two
perfect matchings

Source: https://mathoverflow.net/questions/273408

This treats the planar case. The disjoint union of copies of K₃,₃
with one edge deleted (four perfect matchings), plus a square if
needed (two perfect matchings), gives the upper bound. The planar
bipartite edge bound gives average degree at most four on each
side. The Bregman permanent bound and discrete concavity of
log(d!)/d give at most 24^(m/4) perfect matchings.
-/

namespace OMA.S_mo_273408

open Set

abbrev Point := ℝ × ℝ
abbrev Edges (m : ℕ) := Fin m → Fin m → Bool
abbrev Edge {m : ℕ} (A : Edges m) := {ij : Fin m × Fin m // A ij.1 ij.2 = true}

def Planar {m : ℕ} (A : Edges m) : Prop :=
  ∃ (v : Fin m ⊕ Fin m → Point) (p : Edge A → ℝ → Point),
    Function.Injective v ∧
    (∀ e,
      ContinuousOn (p e) (Icc 0 1) ∧ InjOn (p e) (Icc 0 1) ∧
      p e 0 = v (.inl e.val.1) ∧ p e 1 = v (.inr e.val.2) ∧
      Disjoint (p e '' Ioo 0 1) (range v)) ∧
    ∀ e f, e ≠ f → Disjoint (p e '' Ioo 0 1) (p f '' Ioo 0 1)

noncomputable def matchings {m : ℕ} (A : Edges m) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin m) // ∀ i, A i (σ i) = true}

theorem main :
    ∀ n : ℕ, ∃ m : ℕ,
      0 < m ∧ (∃ A : Edges m, Planar A ∧ matchings A = 2 ^ n) ∧
      (∀ k : ℕ, 0 < k → (∃ B : Edges k, Planar B ∧ matchings B = 2 ^ n) → m ≤ k) ∧
      2 ^ (4 * n) ≤ 24 ^ m ∧ m ≤ max 1 ((3 * n + 1) / 2) := by
  sorry

end OMA.S_mo_273408
