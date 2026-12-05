import Mathlib

namespace OMA.S_arxiv_2111_09037

open scoped ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Hashimoto matrix indexed by oriented edges. -/
def transition : Matrix G.Dart G.Dart ℕ :=
  fun e f => if e.snd = f.fst ∧ e.fst ≠ f.snd then 1 else 0

/-- Use the complex spectrum, including when the transition matrix is defective. -/
noncomputable def perron : ℝ≥0∞ :=
  spectralRadius ℂ ((transition G).map (Nat.castRingHom ℂ))

/-- Number of ways to go from dart e to dart f in k non-backtracking transitions. -/
def walks : ℕ → G.Dart → G.Dart → ℕ
  | 0, e, f => if e = f then 1 else 0
  | k + 1, e, f => ∑ g : G.Dart,
      if g.snd = f.fst ∧ g.fst ≠ f.snd then walks k e g else 0

/-- Columns record counts at each length for each ordered pair of endpoints. -/
def openCounts : Matrix (G.Dart × G.Dart) (Fin (Fintype.card G.Dart)) ℂ :=
  fun ef k => walks G k ef.1 ef.2

/-- The Hankel matrix of closed walk counts. The initial dart is distinguished. -/
def closedCounts : Matrix (Fin (Fintype.card G.Dart)) (Fin (Fintype.card G.Dart)) ℂ :=
  fun i j => ∑ e : G.Dart, (walks G (i.val + j.val) e e : ℂ)

/-- The eigenspaces span the complex dart space precisely when the two finite
walk-count tables have equal rank. Adding a vertex with any neighbor set
can only increase the Perron value, with an upper bound from each walk length. -/
theorem main :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ((⨆ z : ℂ, Module.End.eigenspace (((transition G).map (Nat.castRingHom ℂ)).toLin') z) = ⊤) ↔
        (openCounts G).rank = (closedCounts G).rank) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (H : SimpleGraph (Option V)) [DecidableRel G.Adj] [DecidableRel H.Adj],
      (∀ u v, H.Adj (some u) (some v) ↔ G.Adj u v) →
      perron G ≤ perron H ∧ ∀ k : ℕ, 0 < k →
        perron H ≤ (↑(Finset.univ.sup (fun e : H.Dart => ∑ f : H.Dart, walks H k e f)) :
          ℝ≥0∞) ^ (1 / (k : ℝ))) := by
  sorry

end OMA.S_arxiv_2111_09037
