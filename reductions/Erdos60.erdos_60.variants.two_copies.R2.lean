import FormalConjectures.ErdosProblems.«60»

/-!
# Reduction of Erdős Problem 60, two copies variant, by the arithmetic of `n`

The catalogue statement asks that, for all sufficiently large `n`, every `n`-vertex graph with
more than `ex(n, C4)` edges contain at least two copies of `C4`.  It is the open Erdős-Simonovits
two-copy conjecture (erdosproblems.com/60 lists it as open; the upstream solved tag has no source).

This file reduces it along the arithmetic of `n` to three regimes.

* `H1` is the polarity regime `n = q^2 + q + 1`, `q` a power of two.  This regime is known:
  He, Ma and Yang, J. Combin. Theory Ser. B 149 (2021), Corollary 1.6, prove
  `h(q^2+q+1) = q - 1` copies of `C4` for `q = 2^k`, `k >= 40`; in particular at least two.
* `H2` is the critical regime `n = q^2 + q + 2`, `q` a power of two.  The vertex-splitting
  construction of He-Ma-Yang (Section 10 of the preprint, also Lemma 2.1 of Howe-Huffman-
  Kohlmeyer-Kruer, hexagonmath 2611.00751, 12 November 2026) gives, unconditionally, a graph on
  `q^2 + q + 2` vertices with `q(q+1)^2/2 + 3` edges and exactly one `C4` for every power of two
  `q >= 2`.  Hence `H2` forces `ex(q^2+q+2, C4) >= q(q+1)^2/2 + 3` at every large power of two,
  which is the negation of He-Ma-Yang Conjecture 10.2 (`ex(q^2+q+2, C4) = q(q+1)^2/2 + 2`).
  Conversely, if that conjecture holds at some large power of two, `H2` is false.
* `H3` is every other order.

Only `H1`, `H2`, `H3` are assumed; `main` is unconditional.
-/

namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R2

open SimpleGraph Filter

/-- The two-copy statement restricted to polarity orders `n = q^2 + q + 1`, `q` a power of two,
in the boundary case of exactly one edge above the extremal number.  This regime is a theorem of
He, Ma and Yang (2021): it admits `q - 1 >= 2` copies of `C4`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (∃ q : ℕ, q.isPowerOfTwo ∧ n = q ^ 2 + q + 1) →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.edgeFinset.card = extremalNumber n (cycleGraph 4) + 1 →
      {H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4)}.ncard ≠ 1

/-- The two-copy statement restricted to the critical orders `n = q^2 + q + 2`, `q` a power of
two, in the boundary case of exactly one edge above the extremal number.  The splitting
construction gives a one-copy graph with `q(q+1)^2/2 + 3` edges here, so `H2` implies that
He-Ma-Yang Conjecture 10.2 fails at every large power of two. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (∃ q : ℕ, q.isPowerOfTwo ∧ n = q ^ 2 + q + 2) →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.edgeFinset.card = extremalNumber n (cycleGraph 4) + 1 →
      {H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4)}.ncard ≠ 1

/-- The two-copy statement at every order that is neither a polarity order `q^2 + q + 1` nor a
critical order `q^2 + q + 2` (`q` a power of two), in the boundary case of exactly one edge above
the extremal number. -/
def H3 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (∀ q : ℕ, q.isPowerOfTwo → n ≠ q ^ 2 + q + 1) →
    (∀ q : ℕ, q.isPowerOfTwo → n ≠ q ^ 2 + q + 2) →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.edgeFinset.card = extremalNumber n (cycleGraph 4) + 1 →
      {H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4)}.ncard ≠ 1

lemma ncard_eq_filter_card {α : Type*} [Fintype α] (p q : α → Prop) [DecidablePred q]
    (h : ∀ a, p a ↔ q a) :
    {a | p a}.ncard = (Finset.univ.filter q).card := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  apply congrArg Finset.card
  ext a
  simpa only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter_univ] using h a

/-- The number of subgraphs of `G` isomorphic to `H` is `G.copyCount H`. -/
lemma cycleCount {V W : Type*} [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W) :
    {S : G.Subgraph | Nonempty (S.coe ≃g H)}.ncard = G.copyCount H := by
  classical
  unfold SimpleGraph.copyCount
  apply ncard_eq_filter_card
  intro S
  exact ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩

lemma cycleGraph_four_ne_bot : (cycleGraph 4 : SimpleGraph (Fin 4)) ≠ ⊥ := by
  intro h
  have adj : (cycleGraph 4).Adj 0 1 := by decide
  rw [h] at adj
  exact adj

/-- The number of edges as a `Set.ncard`, independent of the `Fintype` instance on `edgeSet`. -/
lemma edgeCount {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _

/-- Two edges above the extremal number already force two four-cycles: deleting one edge from
each copy leaves a four-cycle-free graph with at least `ex(n, C4) + 1` edges. -/
lemma excess_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : extremalNumber n (cycleGraph 4) + 2 ≤ G.edgeFinset.card) :
    2 ≤ {S : G.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard := by
  classical
  rw [cycleCount]
  by_contra hlt
  have hc : G.copyCount (cycleGraph 4) ≤ 1 := by omega
  have hfree : (cycleGraph 4).Free (G.killCopies (cycleGraph 4)) :=
    free_killCopies cycleGraph_four_ne_bot
  have hle : (G.killCopies (cycleGraph 4)).edgeSet.ncard ≤ extremalNumber n (cycleGraph 4) := by
    have hcard := card_edgeFinset_le_extremalNumber (G := G.killCopies (cycleGraph 4)) hfree
    rw [← edgeCount] at hcard
    simpa using hcard
  have hlow : G.edgeSet.ncard ≤
      (G.killCopies (cycleGraph 4)).edgeSet.ncard + G.copyCount (cycleGraph 4) := by
    have hk := le_card_edgeFinset_killCopies_add_copyCount (G := G) (H := cycleGraph 4)
    rw [← edgeCount, ← edgeCount] at hk
    exact hk
  have h' : extremalNumber n (cycleGraph 4) + 2 ≤ G.edgeSet.ncard := by
    rw [edgeCount]
    exact h
  omega

/-- Above the extremal number there is at least one four-cycle. -/
lemma ncard_pos_of_ex_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : extremalNumber n (cycleGraph 4) < G.edgeFinset.card) :
    0 < {S : G.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard := by
  classical
  rw [cycleCount]
  by_contra h0
  have hz : G.copyCount (cycleGraph 4) = 0 := by omega
  have hfree : (cycleGraph 4).Free G := copyCount_eq_zero.mp hz
  have hle := card_edgeFinset_le_extremalNumber (G := G) hfree
  simp only [Fintype.card_fin] at hle
  omega

/-- In the boundary case of exactly one edge above the extremal number, excluding the
one-copy configuration is the same as the two-copy statement. -/
lemma target_of_excess_one {n : ℕ}
    (hQ : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.edgeFinset.card = extremalNumber n (cycleGraph 4) + 1 →
      {H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4)}.ncard ≠ 1) :
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      extremalNumber n (cycleGraph 4) < G.edgeFinset.card →
      2 ≤ {H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4)}.ncard := by
  intro G _ hG
  have hpos := ncard_pos_of_ex_lt G hG
  by_cases hcase : G.edgeFinset.card = extremalNumber n (cycleGraph 4) + 1
  · have hne := hQ G hcase
    omega
  · have hge : extremalNumber n (cycleGraph 4) + 2 ≤ G.edgeFinset.card := by omega
    exact excess_two G hge

theorem main : H1 → H2 → H3 → type_of% @Erdos60.erdos_60.variants.two_copies := by
  intro h1 h2 h3
  filter_upwards [h1, h2, h3] with n hpol_order hcrit_order hother_order
  refine target_of_excess_one ?_
  intro G _ hG
  by_cases hcrit : ∃ q : ℕ, q.isPowerOfTwo ∧ n = q ^ 2 + q + 2
  · exact hcrit_order hcrit G hG
  · by_cases hpol : ∃ q : ℕ, q.isPowerOfTwo ∧ n = q ^ 2 + q + 1
    · exact hpol_order hpol G hG
    · refine hother_order ?_ ?_ G hG
      · intro q hq heq
        exact hpol ⟨q, hq, heq⟩
      · intro q hq heq
        exact hcrit ⟨q, hq, heq⟩

end OMA.R_Erdos60_erdos_60_variants_two_copies_R2
