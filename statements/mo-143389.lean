import Mathlib

/-!
# A traveling time problem: the least-used-link explorer visits every city in bounded time

Source: https://mathoverflow.net/questions/143389

The question (MathOverflow 143389) considers a connected simple graph `G` on `N` cities and a
traveler who only sees local information. Each city remembers how many times each of its links
has been used (in either direction). The proposed rule: staying in city `i`, the traveler moves
to a neighbor of `i` whose link with `i` has been used the least number of times so far, except
the city he visited at the previous step; ties are broken arbitrarily. The question asks:
  Whether there exists a function f such that after f(N) times, all the cities will be
  visited for sure.

What is stated: there is a function `f : ℕ → ℕ` such that for every finite connected simple
graph on `N` vertices and every walk obeying the rule (any start, any tie breaking), every vertex
is reached at some time `t ≤ f N`.

Reading choices:
* The walk is `w : ℕ → V`, `w t` is the city after `t` moves; every move goes along an edge.
* `uses w t a b` is the number of the first `t` moves that traverse the link `{a, b}` in either
  direction, as in the question (3 trips one way and 2 the other count as 5 uses).
* At time `0` there is no previous city, so the traveler takes a least used link (all counts
  are still `0`, so this allows any neighbor).
* At a later time, for every neighbor `z` other than the previous city, the next city is not
  the previous city and its link is used at most as often as the link to `z`. When the previous
  city is the only neighbor (a city of degree one), the rule excludes nothing else and the
  traveler must go back; this is the only possible move, and it is what the formula gives.
* Visiting all cities after `f(N)` moves is read as: each vertex `v` equals `w t` for some
  `t ≤ f N`. The arbitrary tie breaking is covered because every rule-abiding walk is quantified.

Where it is settled: answer 252594 (score 1) proves existence with `f(N) = N^N` by a
counting argument (a city whose least used link has `m` uses is visited at most `d (m + 1)`
times). The exact optimal `f` is not asked for here and is not stated. The April 2024 Stack
Exchange data dump was used, so later answers were not seen.
-/

namespace OMA.S_mo_143389

/-- The number of the first `t` moves of the walk `w` that traverse the link `{a, b}`. -/
def uses {V : Type} [DecidableEq V] (w : ℕ → V) (t : ℕ) (a b : V) : ℕ :=
  ((Finset.range t).filter (fun s => s(w s, w (s + 1)) = s(a, b))).card

/-- The traveler's rule of the question: always move along an edge, to a neighbor whose link has
been used least, the previous city excluded. -/
def IsGreedyWalk {V : Type} [DecidableEq V] (G : SimpleGraph V) (w : ℕ → V) : Prop :=
  (∀ t, G.Adj (w t) (w (t + 1))) ∧
  (∀ z, G.Adj (w 0) z → uses w 0 (w 0) (w 1) ≤ uses w 0 (w 0) z) ∧
  (∀ t z, G.Adj (w (t + 1)) z → z ≠ w t →
    w (t + 2) ≠ w t ∧ uses w (t + 1) (w (t + 1)) (w (t + 2)) ≤ uses w (t + 1) (w (t + 1)) z)

/-- There is a bound `f N` on the time needed to visit all `N` cities, whatever the graph,
the start and the tie breaking. -/
theorem main : ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → ∀ w : ℕ → V, IsGreedyWalk G w →
      ∀ v : V, ∃ t ≤ f (Fintype.card V), w t = v := by
  sorry

end OMA.S_mo_143389
