import OMAStatements.S_opg_caccetta_haggkvist_conjecture

/-!
# Caccetta–Häggkvist: split off the dense range `n ≤ 2r`

H1 is the range `n ≤ 2r`, where the conjectured bound `⌈n/r⌉` is `2`. Counting arcs: there are at
least `nr ≥ n²/2` of them, but a digraph with no pair of opposite arcs has at most `n(n-1)/2`, so
some pair `u → v → u` forms a directed `2`-cycle (and `r ≤ n - 1` forces `⌈n/r⌉ ≥ 2`).
H2 is the remaining range `n > 2r`.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R2

open OMA.S_opg_caccetta_haggkvist_conjecture

/-- The dense range `n ≤ 2r`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ),
    1 ≤ r → (∀ v, ¬ G.Adj v v) → (∀ v, r ≤ outdegree G v) → Fintype.card V ≤ 2 * r →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

/-- The remaining range `n > 2r`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ),
    1 ≤ r → (∀ v, ¬ G.Adj v v) → (∀ v, r ≤ outdegree G v) → 2 * r < Fintype.card V →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

theorem main : H1 → H2 → type_of% @OMA.S_opg_caccetta_haggkvist_conjecture.main := by
  intro h1 h2 V _ _ G _ r hr hl hd
  by_cases h : Fintype.card V ≤ 2 * r
  · exact h1 V G r hr hl hd h
  · exact h2 V G r hr hl hd (lt_of_not_ge h)

end OMA.R_opg_caccetta_haggkvist_conjecture_R2
