import OMAStatements.S_opg_strong_edge_colouring_conjecture

-- Reduction opg-strong-edge-colouring-conjecture.R1 of Strong edge colouring conjecture
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Strong edge colouring: maximum degree at most one proved here, degrees two and three, the rest

The cases `Δ ≤ 1` are proved in this file.

* `Δ = 0`: there are no edges, so zero colours suffice.
* `Δ = 1`: every vertex has at most one neighbour, so two different edges share no vertex and
  no edge joins them. One colour is a strong edge-colouring, and the bound for odd `Δ` is
  `(5 - 2 + 1) / 4 = 1`.

What is left is split by `Δ`.

* `H1`: `Δ = 2` or `Δ = 3`, the two smallest remaining degrees (bounds `5` and `10`).
* `H2`: `Δ ≥ 4`, the rest.
-/

namespace OMA.R_opg_strong_edge_colouring_conjecture_R1

open OMA.S_opg_strong_edge_colouring_conjecture

/-- Maximum degree two or three. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    2 ≤ G.maxDegree → G.maxDegree ≤ 3 →
    ∃ (m : ℕ) (c : G.edgeSet → Fin m), IsStrongEdgeColouring G c ∧
      (Even G.maxDegree → 4 * m ≤ 5 * G.maxDegree ^ 2) ∧
      (Odd G.maxDegree → 4 * m + 2 * G.maxDegree ≤ 5 * G.maxDegree ^ 2 + 1)

/-- Maximum degree at least four. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    4 ≤ G.maxDegree →
    ∃ (m : ℕ) (c : G.edgeSet → Fin m), IsStrongEdgeColouring G c ∧
      (Even G.maxDegree → 4 * m ≤ 5 * G.maxDegree ^ 2) ∧
      (Odd G.maxDegree → 4 * m + 2 * G.maxDegree ≤ 5 * G.maxDegree ^ 2 + 1)

/-- With maximum degree at most one, a vertex has at most one neighbour. -/
lemma adj_unique {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 1) {x a b : V} (ha : G.Adj x a) (hb : G.Adj x b) : a = b := by
  have hdeg : (G.neighborFinset x).card ≤ 1 := (G.degree_le_maxDegree x).trans hΔ
  exact Finset.card_le_one.mp hdeg a (by simp [ha]) b (by simp [hb])

/-- The conjecture for maximum degree at most one. -/
lemma small_case {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 1) :
    ∃ (m : ℕ) (c : G.edgeSet → Fin m), IsStrongEdgeColouring G c ∧
      (Even G.maxDegree → 4 * m ≤ 5 * G.maxDegree ^ 2) ∧
      (Odd G.maxDegree → 4 * m + 2 * G.maxDegree ≤ 5 * G.maxDegree ^ 2 + 1) := by
  have key : ∀ e f : G.edgeSet, e ≠ f → ∀ x ∈ (e : Sym2 V), ∀ y ∈ (f : Sym2 V),
      x ≠ y ∧ ¬ G.Adj x y := by
    intro e f hef x hx y hy
    obtain ⟨x', hx'⟩ := Sym2.mem_iff_exists.mp hx
    obtain ⟨y', hy'⟩ := Sym2.mem_iff_exists.mp hy
    have hxx : G.Adj x x' := by
      have h := e.2
      rw [hx'] at h
      exact h
    have hyy : G.Adj y y' := by
      have h := f.2
      rw [hy'] at h
      exact h
    constructor
    · intro hxy
      subst hxy
      have h1 : x' = y' := adj_unique G hΔ hxx hyy
      exact hef (Subtype.ext (by rw [hx', hy', h1]))
    · intro hxy
      have h1 : y = x' := adj_unique G hΔ hxy hxx
      have h2 : x = y' := adj_unique G hΔ hxy.symm hyy
      exact hef (Subtype.ext (by rw [hx', hy', ← h1, ← h2]; exact Sym2.eq_swap))
  rcases Nat.eq_zero_or_pos G.maxDegree with h0 | hpos
  · have hempty : ∀ e : G.edgeSet, False := by
      intro e
      have h := e.2
      revert h
      refine Sym2.ind (fun a b => ?_) (e : Sym2 V)
      intro hab
      have hadj : G.Adj a b := hab
      have hpos : 0 < G.degree a := (G.degree_pos_iff_exists_adj a).mpr ⟨b, hadj⟩
      have hle := G.degree_le_maxDegree a
      omega
    refine ⟨0, fun e => (hempty e).elim, fun e => (hempty e).elim, fun _ => by simp, fun _ => ?_⟩
    rw [h0]
    norm_num
  · have h1 : G.maxDegree = 1 := by omega
    refine ⟨1, fun _ => 0, fun e f hef _ => key e f hef, fun he => ?_, fun _ => ?_⟩
    · rw [h1] at he
      exact absurd he (by decide)
    · rw [h1]
      norm_num

theorem main : H1 → H2 → type_of% @OMA.S_opg_strong_edge_colouring_conjecture.main := by
  intro h1 h2 V _ G _
  rcases Nat.lt_or_ge G.maxDegree 2 with hlt | hge
  · exact small_case G (by omega)
  · rcases Nat.lt_or_ge G.maxDegree 4 with h4 | h4
    · exact h1 V G hge (by omega)
    · exact h2 V G h4

end OMA.R_opg_strong_edge_colouring_conjecture_R1
