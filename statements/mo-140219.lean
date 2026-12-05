import Mathlib

/-!
# Balog-Szemeredi-Gowers-type question: partial product sets in F_p
Source: https://mathoverflow.net/questions/140219
Credit: @max-otc

Claim (as asked, answered in the affirmative direction): for every ε > 0 there is c > 0 such that
for every prime p, every B ⊆ F_p with |B| < √p, and every graph G on F_p whose number of ordered
adjacent pairs inside B × B is at least ε|B|², the set of sums x₁+x₂+x₃−y₁−y₂−y₃ with all xᵢ, yᵢ in
the partial product set {ab : a, b ∈ B, a ~ b} has at least c|B|² elements.
Conventions: edge density is counted over ordered pairs in B × B (G is a SimpleGraph, so symmetric);
|B| < √p is written as |B|² < p. The implied constant in ≫_ε is c(ε).
Not stated here: Konyagin's lemma for the full product set.
-/

namespace OMA.S_mo_140219

/-- The partial product set of B along the edges of G. -/
def partialProd (p : ℕ) (B : Finset (ZMod p)) (G : SimpleGraph (ZMod p)) : Set (ZMod p) :=
  {z | ∃ x ∈ B, ∃ y ∈ B, G.Adj x y ∧ z = x * y}

/-- The set P + P + P - P - P - P for P the partial product set. -/
def sixfold (p : ℕ) (B : Finset (ZMod p)) (G : SimpleGraph (ZMod p)) : Set (ZMod p) :=
  {s | ∃ a₁ ∈ partialProd p B G, ∃ a₂ ∈ partialProd p B G, ∃ a₃ ∈ partialProd p B G,
    ∃ b₁ ∈ partialProd p B G, ∃ b₂ ∈ partialProd p B G, ∃ b₃ ∈ partialProd p B G,
    s = a₁ + a₂ + a₃ - b₁ - b₂ - b₃}

theorem main : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime →
    ∀ B : Finset (ZMod p), ((B.card : ℝ) ^ 2 < p) →
    ∀ G : SimpleGraph (ZMod p),
      ε * (B.card : ℝ) ^ 2 ≤
        ({x : ZMod p × ZMod p | x.1 ∈ B ∧ x.2 ∈ B ∧ G.Adj x.1 x.2}.ncard : ℝ) →
      c * (B.card : ℝ) ^ 2 ≤ ((sixfold p B G).ncard : ℝ) := by
  sorry

end OMA.S_mo_140219
