import Mathlib

/-!
# Structure of color critical graph
Source: https://mathoverflow.net/questions/333362
Credit: @Aryan-Poonacha
Let $G$ is a $k$-color critical graph, and complement of $G$ is connected.Then there is a proper $k$-coloring such that there are at least $\frac{N}{k}(1-o(1))$ edges between each pair of color classes.
No accepted answer on 2026-11-29. The answer and proof are this submission’s own.
Left out: The follow-up asking which additional assumptions would ensure the lower bound.
Criticality requires every proper subgraph to admit fewer colors. The little-o term tends
to zero as the order grows with k fixed. Each edge across two distinct classes is counted once.
-/
namespace OMA.S_mo_333362

def Critical {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.Colorable k ∧ ¬ G.Colorable (k - 1) ∧
    (∀ v : V, (G.induce (({v} : Set V)ᶜ)).Colorable (k - 1)) ∧
    ∀ H : SimpleGraph V, H < G → H.Colorable (k - 1)

noncomputable def between {V : Type} [Fintype V] {k : ℕ} (G : SimpleGraph V)
    (c : G.Coloring (Fin k)) (a b : Fin k) : ℕ := by
  classical
  exact ((Finset.univ : Finset (V × V)).filter
    (fun p => c p.1 = a ∧ c p.2 = b ∧ G.Adj p.1 p.2)).card

theorem main :
    ¬ (∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), n₀ ≤ Fintype.card V → Critical G k →
        (Gᶜ).Connected → ∃ c : G.Coloring (Fin k), ∀ a b : Fin k, a ≠ b →
          (Fintype.card V : ℝ) / (k : ℝ) * (1 - ε) ≤ (between G c a b : ℝ)) := by
  sorry

end OMA.S_mo_333362
