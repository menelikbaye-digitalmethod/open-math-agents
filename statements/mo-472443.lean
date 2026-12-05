import Mathlib

namespace OMA.S_mo_472443

open Finset

abbrev Sample {G : Type*} (S : Finset G) (k : ℕ) := G × (Fin k → S)

def visited {G : Type*} [Group G] [DecidableEq G] {S : Finset G} {k : ℕ}
    (p : Sample S k) : Finset G :=
  univ.image fun i : Fin (k+1) =>
    p.1 * (((List.ofFn fun j => (p.2 j : G)).take i.val).prod)

noncomputable def hit {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Finset G} {k : ℕ} (w : Sample S k → ℝ) (B : Finset G) : ℝ :=
  (∑ p, if Disjoint (visited p) B then 0 else w p) / Fintype.card G

noncomputable def histogram {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Finset G} {k : ℕ} (w : Sample S k → ℝ) (A : Finset G) : ℝ :=
  ∑ p, if visited p = A then w p else 0

noncomputable def sweep {G : Type*} [DecidableEq G] (f : Finset G → ℝ) :
    List G → Finset G → ℝ
  | [], A => f A
  | x :: l, A => sweep f l A + if x ∈ A then sweep f l (A.erase x) else 0

noncomputable def score {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Finset G} {k : ℕ} (w : Sample S k → ℝ) (B : Finset G) : ℝ :=
  sweep (histogram w) (univ : Finset G).toList Bᶜ

noncomputable def best {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Finset G} {k : ℕ} (w : Sample S k → ℝ) (N : ℕ) : Finset (Finset G) := by
  classical
  let masks := (univ : Finset G).powersetCard N
  let vals := masks.image (score w)
  exact if h : vals.Nonempty then masks.filter fun B => score w B = vals.min' h else ∅

theorem main : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G), Subgroup.closure (↑S : Set G) = ⊤ →
    ∀ k N : ℕ, N ≤ Fintype.card G → ∀ w : Sample S k → ℝ,
    (∀ p, 0 ≤ w p) → (∀ g : G, ∑ u : Fin k → S, w (g,u) = 1) →
    (best w N).Nonempty ∧ ∀ B : Finset G,
      B ∈ best w N ↔ B.card = N ∧ ∀ T : Finset G, T.card = N → hit w T ≤ hit w B := by
  sorry

end OMA.S_mo_472443
