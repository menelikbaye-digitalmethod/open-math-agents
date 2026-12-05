import Mathlib
/-! # Bounds for the upper tail of triangles in G(n,p)
Source: https://mathoverflow.net/questions/106392

We describe the finite Bernoulli law by its joint edge-presence probabilities:
for every set F of valid edges, the probability that all of F are present is
p^|F|. This is equivalent to independent Bernoulli(p) edges. Extra non-edge
subsets in the configuration space are ignored. The bounds hold for all p
in [0,1], hence in particular for p = n^(-1+epsilon) in that range.
-/
namespace OMA.S_mo_106392
abbrev Config (n : ℕ) := Finset (Finset (Fin n))
def prob {n : ℕ} (w : Config n → ℝ) (A : Config n → Prop) [DecidablePred A] : ℝ :=
  ∑ g : Config n, if A g then w g else 0
def triangles {n : ℕ} (g : Config n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).powersetCard 3 |>.filter (fun t => t.powersetCard 2 ⊆ g)).card
theorem main : ∀ (n : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 →
    ∀ (w : Config n → ℝ), (∀ g, 0 ≤ w g) →
    (∀ F : Config n, F ⊆ (Finset.univ : Finset (Fin n)).powersetCard 2 →
      prob w (fun g => F ⊆ g) = p ^ F.card) →
    (∑ g : Config n, w g * triangles g) = (n.choose 3 : ℝ) * p^3 ∧
    (0 < (n.choose 3 : ℝ) * p^3 →
      prob w (fun g => (3/2 : ℝ) * ((n.choose 3 : ℝ) * p^3) < triangles g) ≤ 2/3) ∧
    (∀ s : Finset (Fin n),
      (3/2 : ℝ) * ((n.choose 3 : ℝ) * p^3) < (s.card.choose 3 : ℝ) →
      p ^ (s.card.choose 2) ≤
        prob w (fun g => (3/2 : ℝ) * ((n.choose 3 : ℝ) * p^3) < triangles g)) := by sorry
end OMA.S_mo_106392
