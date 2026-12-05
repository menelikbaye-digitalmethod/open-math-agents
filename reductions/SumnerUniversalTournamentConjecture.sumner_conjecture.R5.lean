import FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture

/-!
Reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R5 of Sumner's universal tournament
conjecture (1971): from tournaments to boards.

Credit: @tonyseetonydo

**Idea.** Order the tournament by a local median order and keep only the forward arcs. What is left is
a relation `a i j` on positions `i < j` with two interval densities: every position beats at least half
of each block right after it, and is beaten by at least half of each block right before it. The claim
is that these two densities alone force every oriented tree on `n` vertices into `2n - 2` positions,
with every tree arc placed forward. Backward arcs of the tournament are never used.

**H1 (known).** Every finite tournament has a local median order. This is property (M2) of Havet and
Thomassé (J. Graph Theory 35 (2000)); a Lean proof is part of the merged proof of
`sumner_conjecture.variants.el_sahili` (`exists_localMedian`).

**H2 (open, stronger than the conjecture).** The forward embedding statement on boards. Evidence,
from exhaustive and SAT searches run for this reduction (2026-12-01): it holds on all 410,569,181 boards
with 10 positions for all 91 oriented trees on 6 vertices, and for all smaller sizes; for all 350 and
1376 oriented trees on 7 and 8 vertices it holds even on `n + k - 1` positions, `k` the number of
leaves (the Havet–Thomassé bound); the same for 52 random trees on 9 and 10 vertices. Havet and
Thomassé proved it for arborescences on `2n - 2` positions, Dross and Havet on `n + k - 1`.

`main` composes the two: number the vertices by the order of H1, read the forward arcs as a board,
place the tree by H2.
-/

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R5

open Finset SumnerUniversalTournamentConjecture

/-- **Local median orders exist** (Havet–Thomassé, property (M2)). Every finite tournament has an
ordering `σ 0, σ 1, …` of its vertices in which every vertex beats at least half of every block of
vertices that follows it immediately, and is beaten by at least half of every block that precedes
it immediately. (Take an ordering with the most forward arcs.) -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    0 < Fintype.card V → G.IsTournament →
    ∃ σ : ℕ → V, Set.InjOn σ (Set.Iio (Fintype.card V)) ∧
      ∀ i j, i < j → j < Fintype.card V →
        j - i ≤ 2 * #((Ioc i j).filter (fun k => G.Adj (σ i) (σ k))) ∧
        j - i ≤ 2 * #((Ico i j).filter (fun k => G.Adj (σ k) (σ j)))

/-- **Forward embedding on a board.** Let `a i j` (`i < j < 2n - 2`) be any relation on positions
with the two half-density properties above (no tournament is involved any more). Then every
oriented tree on `n` vertices can be placed injectively on the positions so that every tree arc
`u → v` goes to an arc `a (f u) (f v)` with `f u < f v`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (a : ℕ → ℕ → Prop) [DecidableRel a],
    (∀ i j, i < j → j < 2 * n - 2 →
      j - i ≤ 2 * #((Ioc i j).filter (fun k => a i k)) ∧
      j - i ≤ 2 * #((Ico i j).filter (fun k => a k j))) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      ∃ f : W → ℕ, Function.Injective f ∧ (∀ w, f w < 2 * n - 2) ∧
        ∀ u v, D.Adj u v → f u < f v ∧ a (f u) (f v)

theorem main : H1 → H2 → type_of% @SumnerUniversalTournamentConjecture.sumner_conjecture := by
  intro h1 h2 n hn W _ _ D _ hW hT V _ _ G _ hV hG
  have hpos : 0 < Fintype.card V := by omega
  obtain ⟨σ, hinj, hσ⟩ := h1 G hpos hG
  obtain ⟨f, hf, hlt, harc⟩ := @h2 n hn (fun i k => G.Adj (σ i) (σ k)) (fun i k => inferInstance)
    (fun i j hij hj => hσ i j hij (by omega)) W _ _ D _ hW hT
  refine ⟨⟨fun w => σ (f w), fun {u v} huv => (harc u v huv).2⟩, ?_⟩
  intro u v huv
  have hu : f u ∈ Set.Iio (Fintype.card V) := by rw [hV]; exact hlt u
  have hv : f v ∈ Set.Iio (Fintype.card V) := by rw [hV]; exact hlt v
  exact hf (hinj hu hv huv)

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R5
