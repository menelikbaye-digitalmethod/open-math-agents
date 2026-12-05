import OMAStatements.S_arxiv_2504_16205
import Mathlib

/-!
# Reduction of arxiv-2504.16205 (hamiltonicity of connected bicirculants) to its two core regimes

The target is Conjecture 1 of Bonvicini, Pisanski and Žitnik: a connected `d`-regular (`d ≥ 2`)
graph `G` on `ZMod m × Fin 2` that is invariant under `(x, i) ↦ (x + 1, i)` has a Hamiltonian
cycle, unless it is a generalized Petersen graph `G(m', 2)` with `m' ≡ 5 (mod 6)`.

Call `c` a spoke of `G` when `(0, 0)` is adjacent to `(c, 1)`. By invariance the spokes at any
vertex `(x, 0)` are the vertices `(x + c, 1)`.

Proved here, with no hypothesis:

* `exists_hamiltonianCycle_of_two_regular`: every finite connected graph in which every vertex has
  exactly two neighbours has a Hamiltonian cycle. This settles the whole case `d = 2`.
* `adj_add`, `adj_iff_base`: invariance under every translation; `G` is determined by the
  neighbours of `(0, 0)` and `(0, 1)` (the sets `R`, `S`, `T` of the paper).
* `exists_spoke`: a connected invariant graph has a spoke (`s ≥ 1`).
* `bicirculant_representation`: an invariant `d`-regular graph is the bicirculant `B(m, R, S, T)`
  of the paper, with `R`, `T` symmetric, `0 ∉ R`, `0 ∉ T` and `|R| + |S| = |T| + |S| = d`.
* `hamiltonianCycle_of_two_spokes`: if `G` has two distinct spokes `a`, `b` such that `a - b` is a
  unit of `ZMod m`, then `G` has a Hamiltonian cycle, for every valence. The edges of the two
  spoke classes form a connected 2-regular spanning subgraph (one cycle of length `2 m`).
* `hamiltonianCycle_mono`: a Hamiltonian cycle of a spanning subgraph is one of the graph.

What is left is the conjecture for `d ≥ 3` in two regimes:

* `H1`: `G` has exactly one spoke (`s = 1`). For `d = 3` these are the I-graphs, among them the
  generalized Petersen graphs; this is where the exceptions live.
* `H2`: `G` has at least two spokes, and no two distinct spokes differ by a unit of `ZMod m`.
-/

namespace OMA.R_arxiv_2504_16205_R1

open OMA.S_arxiv_2504_16205

/-- The conjecture for valence at least 3 and exactly one spoke per vertex. -/
def H1 : Prop :=
  ∀ (m : ℕ) [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)) (d : ℕ),
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) →
    (∀ v, (G.neighborSet v).ncard = d) → 3 ≤ d → G.Connected →
    ¬ (∃ m' : ℕ, ∃ _ : NeZero m', m' % 6 = 5 ∧ Nonempty (G ≃g GP2 m')) →
    (∃ c : ZMod m, ∀ y : ZMod m, G.Adj (0, 0) (y, 1) ↔ y = c) →
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle

/-- The conjecture for valence at least 3 and at least two spokes per vertex, when no two distinct
spokes differ by a unit of `ZMod m`. -/
def H2 : Prop :=
  ∀ (m : ℕ) [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)) (d : ℕ),
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) →
    (∀ v, (G.neighborSet v).ncard = d) → 3 ≤ d → G.Connected →
    ¬ (∃ m' : ℕ, ∃ _ : NeZero m', m' % 6 = 5 ∧ Nonempty (G ≃g GP2 m')) →
    (∃ a b : ZMod m, a ≠ b ∧ G.Adj (0, 0) (a, 1) ∧ G.Adj (0, 0) (b, 1)) →
    (∀ a b : ZMod m, a ≠ b → G.Adj (0, 0) (a, 1) → G.Adj (0, 0) (b, 1) → ¬ IsUnit (a - b)) →
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle

/-- A finite connected graph in which every vertex has exactly two neighbours has a Hamiltonian
cycle. -/
theorem exists_hamiltonianCycle_of_two_regular {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (hreg : ∀ v, (G.neighborSet v).ncard = 2) (hconn : G.Connected) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨v⟩ := hconn.nonempty
  have hcyc : G.IsCycles := fun w _ => hreg w
  have hn : (G.neighborSet v).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hreg v]
    norm_num
  obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk v) (v := v) SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    hn
  have hall : ∀ w, w ∈ p.support := by
    intro w
    rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hverts, SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact SimpleGraph.ConnectedComponent.sound (hconn.preconnected w v)
  refine ⟨v, p, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  refine ⟨hp, fun a => ?_⟩
  have hmem : a ∈ p.support.tail := by
    rcases (SimpleGraph.Walk.mem_support_iff p).mp (hall a) with rfl | h
    · exact p.end_mem_tail_support hp.not_nil
    · exact h
  exact List.count_eq_one_of_mem hp.support_nodup hmem

/-- A Hamiltonian cycle of a spanning subgraph is a Hamiltonian cycle of the graph. -/
theorem hamiltonianCycle_mono {V : Type*} [DecidableEq V] {H G : SimpleGraph V} (hle : H ≤ G)
    (h : ∃ (a : V) (p : H.Walk a a), p.IsHamiltonianCycle) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨a, p, hp⟩ := h
  have hb : Function.Bijective (SimpleGraph.Hom.ofLE hle) := ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩
  exact ⟨a, p.map (SimpleGraph.Hom.ofLE hle), hp.map hb⟩

/-- Invariance under `x ↦ x + 1` gives invariance under every translation by a natural number. -/
lemma adj_add_nat {m : ℕ} {G : SimpleGraph (ZMod m × Fin 2)}
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) (k : ℕ) :
    ∀ u v, G.Adj u v → G.Adj (u.1 + (k : ZMod m), u.2) (v.1 + (k : ZMod m), v.2) := by
  induction k with
  | zero =>
    intro u v h
    simpa using h
  | succ k ih =>
    intro u v h
    have h2 := hinv _ _ (ih u v h)
    simpa [add_assoc] using h2

/-- Invariance under every translation of `ZMod m`. -/
lemma adj_add {m : ℕ} [NeZero m] {G : SimpleGraph (ZMod m × Fin 2)}
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) (t : ZMod m)
    (u v : ZMod m × Fin 2) (h : G.Adj u v) : G.Adj (u.1 + t, u.2) (v.1 + t, v.2) := by
  have h2 := adj_add_nat hinv t.val u v h
  rw [ZMod.natCast_zmod_val] at h2
  exact h2

/-- The graph is determined by the neighbours of `(0, 0)` and `(0, 1)`: the sets `R`, `S`, `T` of
the bicirculant `B(m, R, S, T)`. -/
lemma adj_iff_base {m : ℕ} [NeZero m] {G : SimpleGraph (ZMod m × Fin 2)}
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) (x y : ZMod m) (i j : Fin 2) :
    G.Adj (x, i) (y, j) ↔ G.Adj (0, i) (y - x, j) := by
  constructor
  · intro h
    have h2 := adj_add hinv (-x) _ _ h
    simpa [sub_eq_add_neg] using h2
  · intro h
    have h2 := adj_add hinv x _ _ h
    simpa using h2

/-- A connected invariant graph has a spoke. -/
lemma exists_spoke {m : ℕ} [NeZero m] (G : SimpleGraph (ZMod m × Fin 2))
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) (hconn : G.Connected) :
    ∃ c : ZMod m, G.Adj (0, 0) (c, 1) := by
  by_contra hno
  have hlev : ∀ u v : ZMod m × Fin 2, G.Adj u v → u.2 = v.2 := by
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    by_contra hij
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) :=
      (by decide : ∀ i j : Fin 2, ¬ i = j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) i j hij
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hno ⟨y - x, (adj_iff_base hinv x y 0 1).mp h⟩
    · exact hno ⟨x - y, (adj_iff_base hinv y x 0 1).mp h.symm⟩
  have hwalk : ∀ (u v : ZMod m × Fin 2) (p : G.Walk u v), u.2 = v.2 := by
    intro u v p
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hlev _ _ h).trans ih
  obtain ⟨p⟩ := hconn.preconnected ((0 : ZMod m), (0 : Fin 2)) ((0 : ZMod m), (1 : Fin 2))
  exact absurd (hwalk _ _ p) (by decide : ¬ (0 : Fin 2) = 1)

/-- Representation as the bicirculant `B(m, R, S, T)` of the paper: an invariant `d`-regular graph
is given by rim sets `R`, `T` (symmetric, without `0`) and a spoke set `S`, with
`|R| + |S| = |T| + |S| = d`. So `|R| = |T| = d - s` for `s = |S|`. -/
theorem bicirculant_representation {m : ℕ} [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)) (d : ℕ)
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2))
    (hreg : ∀ v, (G.neighborSet v).ncard = d) :
    ∃ R S T : Finset (ZMod m),
      (∀ x y : ZMod m, G.Adj (x, 0) (y, 0) ↔ y - x ∈ R) ∧
      (∀ x y : ZMod m, G.Adj (x, 0) (y, 1) ↔ y - x ∈ S) ∧
      (∀ x y : ZMod m, G.Adj (x, 1) (y, 1) ↔ y - x ∈ T) ∧
      (∀ t : ZMod m, t ∈ R ↔ -t ∈ R) ∧ (∀ t : ZMod m, t ∈ T ↔ -t ∈ T) ∧
      (0 : ZMod m) ∉ R ∧ (0 : ZMod m) ∉ T ∧ R.card + S.card = d ∧ T.card + S.card = d := by
  classical
  have hbase := adj_iff_base hinv
  have hsymm : ∀ (i j : Fin 2) (t : ZMod m), G.Adj (0, i) (t, j) ↔ G.Adj (0, j) (-t, i) := by
    intro i j t
    rw [SimpleGraph.adj_comm, hbase t 0 j i, zero_sub]
  obtain ⟨R, hR⟩ : ∃ R : Finset (ZMod m), ∀ t, t ∈ R ↔ G.Adj (0, 0) (t, 0) :=
    ⟨Finset.univ.filter fun t => G.Adj (0, 0) (t, 0), fun t => by simp⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (ZMod m), ∀ t, t ∈ S ↔ G.Adj (0, 0) (t, 1) :=
    ⟨Finset.univ.filter fun t => G.Adj (0, 0) (t, 1), fun t => by simp⟩
  obtain ⟨S', hS'⟩ : ∃ S' : Finset (ZMod m), ∀ t, t ∈ S' ↔ G.Adj (0, 1) (t, 0) :=
    ⟨Finset.univ.filter fun t => G.Adj (0, 1) (t, 0), fun t => by simp⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (ZMod m), ∀ t, t ∈ T ↔ G.Adj (0, 1) (t, 1) :=
    ⟨Finset.univ.filter fun t => G.Adj (0, 1) (t, 1), fun t => by simp⟩
  have hcard : S'.card = S.card :=
    Finset.card_bijective Neg.neg neg_involutive.bijective fun t => by
      rw [hS', hS]
      exact hsymm 1 0 t
  have hdisj : ∀ A B : Finset (ZMod m),
      Disjoint (A ×ˢ ({0} : Finset (Fin 2))) (B ×ˢ ({1} : Finset (Fin 2))) := by
    intro A B
    rw [Finset.disjoint_left]
    rintro ⟨y, j⟩ h1 h2
    rw [Finset.mem_product, Finset.mem_singleton] at h1 h2
    exact absurd (h1.2.symm.trans h2.2) (by decide : ¬ (0 : Fin 2) = 1)
  have hN0 : G.neighborSet (0, 0) =
      ↑(R ×ˢ ({0} : Finset (Fin 2)) ∪ S ×ˢ ({1} : Finset (Fin 2))) := by
    ext ⟨y, j⟩
    revert j
    rw [Fin.forall_fin_two]
    constructor <;> simp [hR, hS]
  have hN1 : G.neighborSet (0, 1) =
      ↑(S' ×ˢ ({0} : Finset (Fin 2)) ∪ T ×ˢ ({1} : Finset (Fin 2))) := by
    ext ⟨y, j⟩
    revert j
    rw [Fin.forall_fin_two]
    constructor <;> simp [hS', hT]
  have h0 := hreg (0, 0)
  rw [hN0, Set.ncard_coe_finset, Finset.card_union_of_disjoint (hdisj R S), Finset.card_product,
    Finset.card_product, Finset.card_singleton, Finset.card_singleton, mul_one, mul_one] at h0
  have h1 := hreg (0, 1)
  rw [hN1, Set.ncard_coe_finset, Finset.card_union_of_disjoint (hdisj S' T), Finset.card_product,
    Finset.card_product, Finset.card_singleton, Finset.card_singleton, mul_one, mul_one, hcard,
    add_comm] at h1
  refine ⟨R, S, T, fun x y => ?_, fun x y => ?_, fun x y => ?_, fun t => ?_, fun t => ?_, ?_, ?_,
    h0, h1⟩
  · rw [hbase, hR]
  · rw [hbase, hS]
  · rw [hbase, hT]
  · rw [hR, hR]
    exact hsymm 0 0 t
  · rw [hT, hT]
    exact hsymm 1 1 t
  · rw [hR]
    exact G.irrefl
  · rw [hT]
    exact G.irrefl

/-- Two distinct spokes whose difference is a unit of `ZMod m` give a Hamiltonian cycle: the edges
of the two spoke classes form one cycle through all `2 m` vertices. -/
theorem hamiltonianCycle_of_two_spokes {m : ℕ} [NeZero m] (G : SimpleGraph (ZMod m × Fin 2))
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) {a b : ZMod m} (hab : a ≠ b)
    (ha : G.Adj (0, 0) (a, 1)) (hb : G.Adj (0, 0) (b, 1)) (hu : IsUnit (a - b)) :
    ∃ (v : ZMod m × Fin 2) (p : G.Walk v v), p.IsHamiltonianCycle := by
  -- the spanning subgraph formed by the two spoke classes
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph (ZMod m × Fin 2), H = SimpleGraph.fromRel
      (fun u v : ZMod m × Fin 2 => u.2 = 0 ∧ v.2 = 1 ∧ (v.1 = u.1 + a ∨ v.1 = u.1 + b)) := ⟨_, rfl⟩
  have hadj0 : ∀ (x y : ZMod m) (j : Fin 2),
      H.Adj (x, 0) (y, j) ↔ j = 1 ∧ (y = x + a ∨ y = x + b) := by
    intro x y j
    rw [hH, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, ⟨-, hj, h⟩ | ⟨-, h01, -⟩⟩
      · exact ⟨hj, h⟩
      · exact absurd h01 (by decide : ¬ (0 : Fin 2) = 1)
    · rintro ⟨rfl, h⟩
      refine ⟨fun hxy => absurd (congrArg Prod.snd hxy) (by decide : ¬ (0 : Fin 2) = 1), ?_⟩
      exact Or.inl ⟨rfl, rfl, h⟩
  have hadj1 : ∀ (x y : ZMod m) (j : Fin 2),
      H.Adj (y, 1) (x, j) ↔ j = 0 ∧ (x + a = y ∨ x + b = y) := by
    intro x y j
    rw [hH, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, ⟨h10, -, -⟩ | ⟨hj, -, h⟩⟩
      · exact absurd h10 (by decide : ¬ (1 : Fin 2) = 0)
      · exact ⟨hj, h.imp Eq.symm Eq.symm⟩
    · rintro ⟨rfl, h⟩
      refine ⟨fun hxy => absurd (congrArg Prod.snd hxy) (by decide : ¬ (1 : Fin 2) = 0), ?_⟩
      exact Or.inr ⟨rfl, rfl, h.imp Eq.symm Eq.symm⟩
  -- the subgraph lies in `G`
  have hle : H ≤ G := by
    have hspoke : ∀ x y : ZMod m, (y = x + a ∨ y = x + b) → G.Adj (x, 0) (y, 1) := by
      intro x y h
      rw [adj_iff_base hinv]
      rcases h with rfl | rfl
      · rw [add_sub_cancel_left]
        exact ha
      · rw [add_sub_cancel_left]
        exact hb
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    rw [hH, SimpleGraph.fromRel_adj] at h
    rcases h with ⟨-, ⟨hi, hj, h⟩ | ⟨hj, hi, h⟩⟩
    · dsimp only at hi hj h
      subst hi
      subst hj
      exact hspoke x y h
    · dsimp only at hi hj h
      subst hi
      subst hj
      exact (hspoke y x h).symm
  -- it is 2-regular
  have hreg : ∀ v, (H.neighborSet v).ncard = 2 := by
    have key : ∀ i : Fin 2, ∀ x : ZMod m, (H.neighborSet (x, i)).ncard = 2 := by
      rw [Fin.forall_fin_two]
      constructor
      · intro x
        have hset : H.neighborSet (x, 0) = {(x + a, 1), (x + b, 1)} := by
          ext ⟨y, j⟩
          rw [SimpleGraph.mem_neighborSet, hadj0]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
          tauto
        rw [hset]
        exact Set.ncard_pair fun h => hab (add_left_cancel (congrArg Prod.fst h))
      · intro y
        have hset : H.neighborSet (y, 1) = {(y - a, 0), (y - b, 0)} := by
          ext ⟨x, j⟩
          rw [SimpleGraph.mem_neighborSet, hadj1]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, eq_sub_iff_add_eq]
          tauto
        rw [hset]
        exact Set.ncard_pair fun h => hab (sub_right_inj.mp (congrArg Prod.fst h))
    rintro ⟨x, i⟩
    exact key i x
  -- it is connected
  have hstep : ∀ x : ZMod m, H.Reachable (x, 0) (x + (a - b), 0) := by
    intro x
    have h1 : H.Adj (x, 0) (x + a, 1) := (hadj0 _ _ _).mpr ⟨rfl, Or.inl rfl⟩
    have h2 : H.Adj (x + a, 1) (x + (a - b), 0) :=
      (hadj1 _ _ _).mpr ⟨rfl, Or.inr (by ring)⟩
    exact h1.reachable.trans h2.reachable
  have hmul : ∀ k : ℕ, H.Reachable (0, 0) ((k : ZMod m) * (a - b), 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h3 := ih.trans (hstep _)
      have he : ((k + 1 : ℕ) : ZMod m) * (a - b) = (k : ZMod m) * (a - b) + (a - b) := by
        push_cast
        ring
      rw [he]
      exact h3
  have hrim0 : ∀ x : ZMod m, H.Reachable (0, 0) (x, 0) := by
    obtain ⟨u, hu'⟩ := hu
    intro x
    have h4 := hmul (x * (↑u⁻¹ : ZMod m)).val
    rw [ZMod.natCast_zmod_val, ← hu', mul_assoc, Units.inv_mul, mul_one] at h4
    exact h4
  have hrim1 : ∀ y : ZMod m, H.Reachable (0, 0) (y, 1) := by
    intro y
    have h5 : H.Adj (y - a, 0) (y, 1) := (hadj0 _ _ _).mpr ⟨rfl, Or.inl (sub_add_cancel y a).symm⟩
    exact (hrim0 (y - a)).trans h5.reachable
  have hall : ∀ v : ZMod m × Fin 2, H.Reachable (0, 0) v := by
    have key : ∀ i : Fin 2, ∀ x : ZMod m, H.Reachable (0, 0) (x, i) := by
      rw [Fin.forall_fin_two]
      exact ⟨hrim0, hrim1⟩
    rintro ⟨x, i⟩
    exact key i x
  have hconn : H.Connected :=
    { preconnected := fun u v => (hall u).symm.trans (hall v)
      nonempty := ⟨((0 : ZMod m), (0 : Fin 2))⟩ }
  exact hamiltonianCycle_mono hle (exists_hamiltonianCycle_of_two_regular H hreg hconn)

/-- The conjecture follows from its two core regimes: one spoke (`H1`), and several spokes with no
unit difference (`H2`), both for valence at least 3. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_16205.main := by
  intro h1 h2 m _ G d hinv hreg hd hconn hGP
  by_cases hunit : ∃ a b : ZMod m, a ≠ b ∧ G.Adj (0, 0) (a, 1) ∧ G.Adj (0, 0) (b, 1) ∧
      IsUnit (a - b)
  · obtain ⟨a, b, hab, ha, hb, hu⟩ := hunit
    exact hamiltonianCycle_of_two_spokes G hinv hab ha hb hu
  · rcases Nat.lt_or_ge d 3 with hd3 | hd3
    · have hd2 : d = 2 := by omega
      subst hd2
      exact exists_hamiltonianCycle_of_two_regular G hreg hconn
    · by_cases htwo : ∃ a b : ZMod m, a ≠ b ∧ G.Adj (0, 0) (a, 1) ∧ G.Adj (0, 0) (b, 1)
      · exact h2 m G d hinv hreg hd3 hconn hGP htwo
          fun a b hab ha hb hu => hunit ⟨a, b, hab, ha, hb, hu⟩
      · obtain ⟨c, hc⟩ := exists_spoke G hinv hconn
        refine h1 m G d hinv hreg hd3 hconn hGP ⟨c, fun y => ⟨fun hy => ?_, fun hy => hy ▸ hc⟩⟩
        by_contra hne
        exact htwo ⟨y, c, hne, hy, hc⟩

end OMA.R_arxiv_2504_16205_R1
