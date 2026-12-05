import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H2_R1
import Mathlib

/-!
# Hexagon-intersection dichotomy and honeycomb elimination (Erdős #64, girth-6 non-bipartite VT branch)

Reduction `Erdos64.erdos_64.R4.H2.R1.H2.R1.H2.R1` of step `H2` of
`Erdos64.erdos_64.R4.H2.R1.H2.R1` (connected bridgeless cubic vertex-transitive non-bipartite
girth-6 `{C3, C4, C5, C8}`-free graphs of even order `|V| ≥ 18`, not `2^k` or `2p`, with no
transitive-commuting involution).

This reduction proves four unconditional structural theorems in Lean 4:
1. **No `Theta(3,3,3)` and independent hexagon collars (`no_theta333`, `collar_indep`)**:
   if any `6`-cycle has an antipodal spoke chord `G.Adj (w i) (w (i + 3))`, then vertex-transitivity
   places every vertex at the apex of a `Theta(3,3,3)` subgraph. Absence of `C3, C4, C8` forces each
   vertex `a` to have a unique `Theta(3,3,3)` partner `σ a`, and absence of `C3, C4, C8` forces `σ`
   to preserve adjacency, producing a fixed-point-free graph automorphism `σ : G ≃g G` commuting with
   every automorphism of `G` — contradicting `hinv`. Hence every `6`-cycle collar `w : Fin 6 ↪ V` is
   an independent set (`∀ i j, ¬ G.Adj (w i) (w j)`).
2. **Unique `6`-cycle per `2`-edge path (`no_shared_path2`)**:
   no two distinct `6`-cycles share a `2`-edge path `x - v - y`. Consequently, at every vertex `v`,
   at most `3` pairs of incident edges lie on `6`-cycles.
3. **Complete elimination of the `c = 3` honeycomb case (`sixteen_cycle_of_all_pairs`)**:
   if every pair of distinct edges at a vertex lies on a `6`-cycle, then `G` contains an explicit
   simple `16`-cycle formed by a `4`-hexagon cluster around a base `6`-cycle `c` (or its `+1`
   rotation when the opposite attached hexagons `H2` and `H5` collapse onto a shared antipodal edge,
   as `hpair` forbids simultaneous collapse of adjacent opposite pairs).
4. **Dichotomy into disjoint hexagons (`H1`, `c = 1`) and heavy-edge matching (`H2`, `c = 2`)**:
   - In `H1`, `6`-cycles are pairwise vertex-disjoint. Between any two distinct `6`-cycles, parallel
     spokes can only occur at distances `(2, 3)` or `(3, 2)` (at most `2` spokes total), and
     vertex-transitivity eliminates the asymmetric `(2, 3)` configuration completely. Thus no two
     distinct `6`-cycles share more than one spoke edge, `6 ∣ |V|`, and `42 ≤ |V|` (upgraded from
     `18 ≤ |V|`).
   - In `H2`, the edges lying in two distinct `6`-cycles form a canonical `Aut(G)`-equivariant
     perfect matching `μ`, every `6`-cycle alternates heavy and light edges, and `6 ∣ |V|`.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset Function
open scoped Classical

/-- Disjoint-hexagon branch (`c = 1`): connected bridgeless cubic vertex-transitive non-bipartite
girth-`6` `{C3, C4, C5, C8, C16}`-free graphs covered by pairwise vertex-disjoint `6`-cycles, with
independent `6`-spoke collars, no parallel spoke edges between distinct `6`-cycles, `6 ∣ |V|`, and
upgraded order bound `42 ≤ |V|`. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    ¬ G.IsBipartite →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 5 ⊑ G) →
    cycleGraph 6 ⊑ G →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    (∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v) →
    (∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2) →
    (∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3)) →
    (∀ c1 c2 : (cycleGraph 6).Copy G, Set.range c1 ≠ Set.range c2 →
      ∀ i1 i2 j1 j2 : Fin 6, G.Adj (c1 i1) (c2 j1) → G.Adj (c1 i2) (c2 j2) →
        i1 = i2 ∧ j1 = j2) →
    6 ∣ Fintype.card V →
    42 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- Heavy-matching branch (`c = 2`): connected bridgeless cubic vertex-transitive non-bipartite
girth-`6` `{C3, C4, C5, C8, C16}`-free graphs where every vertex lies on exactly two `6`-cycles
sharing a unique heavy edge, forming a canonical `Aut(G)`-equivariant perfect matching `μ` with
alternating `6`-cycles, independent `6`-spoke collars, no shared `2`-edge paths between distinct
`6`-cycles, and `6 ∣ |V|`. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    ¬ G.IsBipartite →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 5 ⊑ G) →
    cycleGraph 6 ⊑ G →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    (∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v) →
    (∀ c1 c2 : (cycleGraph 6).Copy G,
      c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 → Set.range c1 = Set.range c2) →
    (∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3)) →
    (∃ μ : V → V,
      (∀ v, G.Adj v (μ v)) ∧
      (∀ v, μ (μ v) = v) ∧
      (∀ g : G ≃g G, ∀ v, g (μ v) = μ (g v)) ∧
      (∀ c : (cycleGraph 6).Copy G,
        (∀ i : Fin 3, μ (c ⟨2 * i.val, by omega⟩) = c ⟨2 * i.val + 1, by omega⟩) ∨
        (∀ i : Fin 3, μ (c ⟨2 * i.val + 1, by omega⟩) = c ⟨(2 * i.val + 2) % 6, by omega⟩))) →
    6 ∣ Fintype.card V →
    18 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

section DecidableHelpers

private lemma fin6_cycle_step : ∀ i : Fin 6, (cycleGraph 6).Adj i (i + 1) := by decide
private lemma fin6_rot_adj : ∀ k i j : Fin 6, (cycleGraph 6).Adj i j → (cycleGraph 6).Adj (i + k) (j + k) := by decide
private lemma fin6_neg_adj : ∀ i j : Fin 6, (cycleGraph 6).Adj i j → (cycleGraph 6).Adj (-i) (-j) := by decide
private lemma fin6_adj_iff : ∀ i j : Fin 6, (cycleGraph 6).Adj i j ↔ j = i + 1 ∨ j = i + 5 := by decide
private lemma fin6_sub_add : ∀ a b : Fin 6, a - b + b = a := by decide
private lemma fin6_neg_neg : ∀ a : Fin 6, - -a = a := by decide
private lemma fin6_add5_add1 : ∀ i : Fin 6, i + 5 + 1 = i := by decide
private lemma fin6_add1_add1 : ∀ i : Fin 6, i + 1 + 1 = i + 2 := by decide
private lemma fin6_add2_add1 : ∀ i : Fin 6, i + 2 + 1 = i + 3 := by decide
private lemma fin6_add3_add1 : ∀ i : Fin 6, i + 3 + 1 = i + 4 := by decide
private lemma fin6_add4_add1 : ∀ i : Fin 6, i + 4 + 1 = i + 5 := by decide
private lemma fin6_add1_add5 : ∀ i : Fin 6, i + 1 + 5 = i := by decide
private lemma fin6_zero_add : ∀ i : Fin 6, (0 : Fin 6) + i = i := by decide
private lemma fin6_one_add : ∀ i : Fin 6, (1 : Fin 6) + i = i + 1 := by decide
private lemma fin6_two_add : ∀ i : Fin 6, (2 : Fin 6) + i = i + 1 + 1 := by decide
private lemma fin6_align1 : ∀ i : Fin 6,
    (0 : Fin 6) + (i + 5) = i + 5 ∧ (1 : Fin 6) + (i + 5) = i ∧ (2 : Fin 6) + (i + 5) = i + 1 := by decide
private lemma fin6_align2 : ∀ i : Fin 6,
    -((0 : Fin 6) + (-i + 5)) = i + 1 ∧ -((1 : Fin 6) + (-i + 5)) = i ∧ -((2 : Fin 6) + (-i + 5)) = i + 5 := by decide
private lemma fin6_ne_shifts : ∀ i : Fin 6,
    i ≠ i + 1 ∧ i ≠ i + 2 ∧ i ≠ i + 3 ∧ i ≠ i + 4 ∧ i ≠ i + 5 ∧
    i + 1 ≠ i + 2 ∧ i + 1 ≠ i + 3 ∧ i + 1 ≠ i + 4 ∧ i + 1 ≠ i + 5 ∧
    i + 2 ≠ i + 3 ∧ i + 2 ≠ i + 4 ∧ i + 2 ≠ i + 5 ∧
    i + 3 ≠ i + 4 ∧ i + 3 ≠ i + 5 ∧ i + 4 ≠ i + 5 := by decide
private lemma fin6_ne_add3 : ∀ i : Fin 6, i ≠ i + 3 := by decide
private lemma fin6_ne_add1_add5 : ∀ i : Fin 6, i + 1 ≠ i + 5 := by decide
private lemma fin6_ne_add5_add1 : ∀ i : Fin 6, i + 5 ≠ i + 1 := by decide
private lemma fin6_add_anti : ∀ a b i : Fin 6, b + i = a + i ∨ b + i = a + i + 3 → b = a ∨ b = a + 3 := by decide
private lemma fin6_neg_anti : ∀ a b : Fin 6, -b = -a ∨ -b = -a + 3 → b = a ∨ b = a + 3 := by decide
private lemma card_opt_fin6 : Fintype.card (Option (Fin 6)) = 7 := by decide

end DecidableHelpers

open scoped Classical

section Helpers

private lemma copy4_of_four {V : Type} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G :=
  OMA.R_Erdos64_erdos_64_R4.square_of_four ab bc cd da ac bd

private lemma copy5_of_five {V : Type} {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e40 : G.Adj v4 v0)
    (hnd : ([v0, v1, v2, v3, v4] : List V).Nodup) :
    cycleGraph 5 ⊑ G := by
  have h := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G [v0, v1, v2, v3, v4]
    (by simp) hnd (by simp [e01, e12, e23, e34]) (by simpa using e40)
  simpa using h

private lemma copy8_of_eight {V : Type} {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 v5 v6 v7 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e67 : G.Adj v6 v7) (e70 : G.Adj v7 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List V).Nodup) :
    cycleGraph 8 ⊑ G := by
  have h := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G [v0, v1, v2, v3, v4, v5, v6, v7]
    (by simp) hnd (by simp [e01, e12, e23, e34, e45, e56, e67]) (by simpa using e70)
  simpa using h

private lemma copy16_of_sixteen {V : Type} {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e67 : G.Adj v6 v7) (e78 : G.Adj v7 v8)
    (e89 : G.Adj v8 v9) (e9a : G.Adj v9 v10) (eab : G.Adj v10 v11) (ebc : G.Adj v11 v12)
    (ecd : G.Adj v12 v13) (ede : G.Adj v13 v14) (eef : G.Adj v14 v15) (ef0 : G.Adj v15 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] : List V).Nodup) :
    cycleGraph 16 ⊑ G := by
  have h := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G
    [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
    (by simp) hnd
    (by simp [e01, e12, e23, e34, e45, e56, e67, e78, e89, e9a, eab, ebc, ecd, ede, eef])
    (by simpa using ef0)
  simpa using h

private lemma copy6_of_six {V : Type} {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 v5 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5) (e50 : G.Adj v5 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5] : List V).Nodup) :
    ∃ c : (cycleGraph 6).Copy G,
      c 0 = v0 ∧ c 1 = v1 ∧ c 2 = v2 ∧ c 3 = v3 ∧ c 4 = v4 ∧ c 5 = v5 := by
  let f : Fin 6 → V := ![v0, v1, v2, v3, v4, v5]
  have hf_inj : Function.Injective f := by
    intro a b hab
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢ <;>
      first | rfl | exact absurd hab hnd.1.1 | exact absurd hab.symm hnd.1.1
            | exact absurd hab hnd.1.2.1 | exact absurd hab.symm hnd.1.2.1
            | exact absurd hab hnd.1.2.2.1 | exact absurd hab.symm hnd.1.2.2.1
            | exact absurd hab hnd.1.2.2.2.1 | exact absurd hab.symm hnd.1.2.2.2.1
            | exact absurd hab hnd.1.2.2.2.2 | exact absurd hab.symm hnd.1.2.2.2.2
            | exact absurd hab hnd.2.1.1 | exact absurd hab.symm hnd.2.1.1
            | exact absurd hab hnd.2.1.2.1 | exact absurd hab.symm hnd.2.1.2.1
            | exact absurd hab hnd.2.1.2.2.1 | exact absurd hab.symm hnd.2.1.2.2.1
            | exact absurd hab hnd.2.1.2.2.2 | exact absurd hab.symm hnd.2.1.2.2.2
            | exact absurd hab hnd.2.2.1.1 | exact absurd hab.symm hnd.2.2.1.1
            | exact absurd hab hnd.2.2.1.2.1 | exact absurd hab.symm hnd.2.2.1.2.1
            | exact absurd hab hnd.2.2.1.2.2 | exact absurd hab.symm hnd.2.2.1.2.2
            | exact absurd hab hnd.2.2.2.1.1 | exact absurd hab.symm hnd.2.2.2.1.1
            | exact absurd hab hnd.2.2.2.1.2 | exact absurd hab.symm hnd.2.2.2.1.2
            | exact absurd hab hnd.2.2.2.2.1 | exact absurd hab.symm hnd.2.2.2.2.1
  have hf_adj : ∀ {i j : Fin 6}, (cycleGraph 6).Adj i j → G.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [fin6_adj_iff] at hij <;>
      first
        | exact absurd hij (by decide)
        | (dsimp only [f]
           first | exact e01 | exact e12 | exact e23 | exact e34 | exact e45 | exact e50
                 | exact e01.symm | exact e12.symm | exact e23.symm
                 | exact e34.symm | exact e45.symm | exact e50.symm)
  exact ⟨⟨⟨f, hf_adj⟩, hf_inj⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma copy6_adj {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) (i : Fin 6) :
    G.Adj (c i) (c (i + 1)) :=
  c.toHom.map_rel' (fin6_cycle_step i)

private lemma copy6_adj_prev {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) (i : Fin 6) :
    G.Adj (c i) (c (i + 5)) := by
  have h := (copy6_adj c (i + 5)).symm
  rwa [fin6_add5_add1 i] at h

private lemma copy6_rotate {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) (k : Fin 6) :
    ∃ c' : (cycleGraph 6).Copy G, (∀ i : Fin 6, c' i = c (i + k)) ∧ Set.range c' = Set.range c := by
  let c' : (cycleGraph 6).Copy G :=
    ⟨⟨fun i => c (i + k), fun {_ _} h => c.toHom.map_rel' (fin6_rot_adj k _ _ h)⟩,
      fun i j h => add_right_cancel (c.injective h)⟩
  refine ⟨c', fun _ => rfl, ?_⟩
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i + k, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨i - k, ?_⟩
    change c (i - k + k) = c i
    rw [fin6_sub_add]

private lemma copy6_rev {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G) :
    ∃ c' : (cycleGraph 6).Copy G, (∀ i : Fin 6, c' i = c (-i)) ∧ Set.range c' = Set.range c := by
  let c' : (cycleGraph 6).Copy G :=
    ⟨⟨fun i => c (-i), fun {_ _} h => c.toHom.map_rel' (fin6_neg_adj _ _ h)⟩,
      fun i j h => neg_inj.mp (c.injective h)⟩
  refine ⟨c', fun _ => rfl, ?_⟩
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨-i, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨-i, ?_⟩
    change c (- -i) = c i
    rw [fin6_neg_neg]

private lemma copy6_align_at {V : Type} {G : SimpleGraph V} (c : (cycleGraph 6).Copy G)
    {i : Fin 6} {x y : V} (hx : x = c (i + 5) ∨ x = c (i + 1))
    (hy : y = c (i + 5) ∨ y = c (i + 1)) (hxy : x ≠ y) :
    ∃ c' : (cycleGraph 6).Copy G, c' 0 = x ∧ c' 1 = c i ∧ c' 2 = y ∧ Set.range c' = Set.range c := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · obtain ⟨c', hc', hr⟩ := copy6_rotate c (i + 5)
    obtain ⟨h0, h1, h2⟩ := fin6_align1 i
    exact ⟨c', by rw [hc' 0, h0], by rw [hc' 1, h1], by rw [hc' 2, h2], hr⟩
  · obtain ⟨cr, hcr, hrr⟩ := copy6_rev c
    obtain ⟨c', hc', hr⟩ := copy6_rotate cr (-i + 5)
    obtain ⟨h0, h1, h2⟩ := fin6_align2 i
    exact ⟨c', by rw [hc' 0, hcr, h0], by rw [hc' 1, hcr, h1], by rw [hc' 2, hcr, h2], hr.trans hrr⟩
  · exact absurd rfl hxy

private lemma cubic_three_nbrs {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ x : V, G.Adj v x → x = a ∨ x = b ∨ x = c := by
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [G.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have heq : ({a, b, c} : Finset V) = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hdeg v, hcard])
  intro x hx
  have hxm : x ∈ ({a, b, c} : Finset V) := by rw [heq, G.mem_neighborFinset]; exact hx
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hxm

private lemma cubic_third_nbr {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    ∃ c : V, G.Adj v c ∧ c ≠ a ∧ c ≠ b ∧ ∀ x : V, G.Adj v x → x = a ∨ x = b ∨ x = c := by
  let S : Finset V := (G.neighborFinset v).erase a |>.erase b
  have ha' : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr ha
  have hb' : b ∈ (G.neighborFinset v).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, (G.mem_neighborFinset v b).mpr hb⟩
  have hcard : S.card = 1 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha', card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hcv : G.Adj v c := (G.mem_neighborFinset v c).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
  exact ⟨c, hcv, hca, hcb, cubic_three_nbrs hdeg ha hb hcv hab hca.symm hcb.symm⟩

private lemma cubic_exists_three_nbrs {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) (v : V) :
    ∃ a b c : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ x : V, G.Adj v x → x = a ∨ x = b ∨ x = c := by
  have hcard : (G.neighborFinset v).card = 3 := by rw [card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
  have h1 : ((G.neighborFinset v).erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hcard]
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset v).erase a).card)
  have hab : b ≠ a := (Finset.mem_erase.mp hb).1
  have ha' : G.Adj v a := (G.mem_neighborFinset v a).mp ha
  have hb' : G.Adj v b := (G.mem_neighborFinset v b).mp (Finset.mem_erase.mp hb).2
  obtain ⟨c, hc, hca, hcb, hall⟩ := cubic_third_nbr hdeg ha' hb' hab.symm
  exact ⟨a, b, c, ha', hb', hc, hab.symm, hca.symm, hcb.symm, hall⟩

private lemma collar_nbr_cases {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c i ≠ w j) (hspoke : ∀ i, G.Adj (c i) (w i)) (i : Fin 6) :
    ∀ x : V, G.Adj (c i) x → x = c (i + 1) ∨ x = c (i + 5) ∨ x = w i := by
  exact cubic_three_nbrs hdeg (copy6_adj c i) (copy6_adj_prev c i) (hspoke i)
    (fun h => fin6_ne_add1_add5 i (c.injective h)) (hdisj (i + 1) i) (hdisj (i + 5) i)

private lemma common_nbr_eq {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    {a b x y : V} (hab : a ≠ b)
    (hxa : G.Adj a x) (hxb : G.Adj b x) (hya : G.Adj a y) (hyb : G.Adj b y) :
    x = y := by
  have hx : x ∈ G.neighborFinset a ∩ G.neighborFinset b :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a x).mpr hxa, (G.mem_neighborFinset b x).mpr hxb⟩
  have hy : y ∈ G.neighborFinset a ∩ G.neighborFinset b :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a y).mpr hya, (G.mem_neighborFinset b y).mpr hyb⟩
  exact Finset.card_le_one.mp (hpair a b hab) x hx y hy

/- Theorem 1: No `Theta(3,3,3)` via central automorphism contradicting `hinv`, hence `collar_indep` -/

private lemma theta_partner_unique {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    {a b b' u0 u1 u2 v0 v1 v2 u0' u1' u2' v0' v1' v2' : V}
    (hnd : ([a, b, u0, u1, u2, v0, v1, v2] : List V).Nodup)
    (eau0 : G.Adj a u0) (euv0 : G.Adj u0 v0) (evb0 : G.Adj v0 b)
    (eau1 : G.Adj a u1) (euv1 : G.Adj u1 v1) (evb1 : G.Adj v1 b)
    (eau2 : G.Adj a u2) (euv2 : G.Adj u2 v2) (evb2 : G.Adj v2 b)
    (hnd' : ([a, b', u0', u1', u2', v0', v1', v2'] : List V).Nodup)
    (eau0' : G.Adj a u0') (euv0' : G.Adj u0' v0') (evb0' : G.Adj v0' b')
    (eau1' : G.Adj a u1') (euv1' : G.Adj u1' v1') (evb1' : G.Adj v1' b')
    (eau2' : G.Adj a u2') (euv2' : G.Adj u2' v2') (evb2' : G.Adj v2' b') :
    b = b' := by
  by_contra hbb'
  have hbb'_ne : b ≠ b' := hbb'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    ← ne_eq, not_false_eq_true, List.nodup_nil, and_true] at hnd hnd'
  obtain ⟨⟨hab, hau0, hau1, hau2, hav0, hav1, hav2⟩,
    ⟨hbu0, hbu1, hbu2, hbv0, hbv1, hbv2⟩,
    ⟨hu01, hu02, hu0v0, hu0v1, hu0v2⟩,
    ⟨hu12, hu1v0, hu1v1, hu1v2⟩,
    ⟨hu2v0, hu2v1, hu2v2⟩,
    ⟨hv01, hv02⟩, hv12⟩ := hnd
  obtain ⟨⟨hab', hau0', hau1', hau2', hav0', hav1', hav2'⟩,
    ⟨hb'u0', hb'u1', hb'u2', hb'v0', hb'v1', hb'v2'⟩,
    ⟨hu01', hu02', hu0v0', hu0v1', hu0v2'⟩,
    ⟨hu12', hu1v0', hu1v1', hu1v2'⟩,
    ⟨hu2v0', hu2v1', hu2v2'⟩,
    ⟨hv01', hv02'⟩, hv12'⟩ := hnd'
  obtain ⟨s0, es0, hs0a, hs0v0, hallu0⟩ := cubic_third_nbr hdeg eau0.symm euv0 hav0
  obtain ⟨s1, es1, hs1a, hs1v1, hallu1⟩ := cubic_third_nbr hdeg eau1.symm euv1 hav1
  obtain ⟨s2, es2, hs2a, hs2v2, hallu2⟩ := cubic_third_nbr hdeg eau2.symm euv2 hav2
  have halla := cubic_three_nbrs hdeg eau0 eau1 eau2 hu01 hu02 hu12
  have halla' := cubic_three_nbrs hdeg eau0' eau1' eau2' hu01' hu02' hu12'
  have has_mid : ∀ u : V, G.Adj a u → ∃ x : V, G.Adj u x ∧ G.Adj x b' ∧ x ≠ a ∧ x ≠ b' := by
    intro u hau
    rcases halla' u hau with rfl | rfl | rfl
    · exact ⟨v0', euv0', evb0', hav0'.symm, hb'v0'.symm⟩
    · exact ⟨v1', euv1', evb1', hav1'.symm, hb'v1'.symm⟩
    · exact ⟨v2', euv2', evb2', hav2'.symm, hb'v2'.symm⟩
  obtain ⟨x0, ex0u, ex0b', hx0a, hx0b'⟩ := has_mid u0 eau0
  obtain ⟨x1, ex1u, ex1b', hx1a, hx1b'⟩ := has_mid u1 eau1
  obtain ⟨x2, ex2u, ex2b', hx2a, hx2b'⟩ := has_mid u2 eau2
  have hb'u0 : b' ≠ u0 := by
    rcases halla' u0 eau0 with rfl | rfl | rfl <;> assumption
  have hb'u1 : b' ≠ u1 := by
    rcases halla' u1 eau1 with rfl | rfl | rfl <;> assumption
  have hb'u2 : b' ≠ u2 := by
    rcases halla' u2 eau2 with rfl | rfl | rfl <;> assumption
  have hx0_or : x0 = v0 ∨ x0 = s0 := by
    rcases hallu0 x0 ex0u with rfl | h | h
    · exact absurd rfl hx0a
    · exact Or.inl h
    · exact Or.inr h
  have hx1_or : x1 = v1 ∨ x1 = s1 := by
    rcases hallu1 x1 ex1u with rfl | h | h
    · exact absurd rfl hx1a
    · exact Or.inl h
    · exact Or.inr h
  have hx2_or : x2 = v2 ∨ x2 = s2 := by
    rcases hallu2 x2 ex2u with rfl | h | h
    · exact absurd rfl hx2a
    · exact Or.inl h
    · exact Or.inr h
  -- Distinctness of s0, s1, s2 from {a, b, u0, u1, u2, v0, v1, v2} and each other
  have hs0b : s0 ≠ b := fun h => htf u0 v0 b euv0 evb0 (h ▸ es0.symm)
  have hs1b : s1 ≠ b := fun h => htf u1 v1 b euv1 evb1 (h ▸ es1.symm)
  have hs2b : s2 ≠ b := fun h => htf u2 v2 b euv2 evb2 (h ▸ es2.symm)
  have hs0u0 : s0 ≠ u0 := es0.ne.symm
  have hs0u1 : s0 ≠ u1 := fun h => htf a u0 u1 eau0 (h ▸ es0) eau1.symm
  have hs0u2 : s0 ≠ u2 := fun h => htf a u0 u2 eau0 (h ▸ es0) eau2.symm
  have hs1u0 : s1 ≠ u0 := fun h => htf a u1 u0 eau1 (h ▸ es1) eau0.symm
  have hs1u1 : s1 ≠ u1 := es1.ne.symm
  have hs1u2 : s1 ≠ u2 := fun h => htf a u1 u2 eau1 (h ▸ es1) eau2.symm
  have hs2u0 : s2 ≠ u0 := fun h => htf a u2 u0 eau2 (h ▸ es2) eau0.symm
  have hs2u1 : s2 ≠ u1 := fun h => htf a u2 u1 eau2 (h ▸ es2) eau1.symm
  have hs2u2 : s2 ≠ u2 := es2.ne.symm
  have hs0v1 : s0 ≠ v1 := fun h => hc4 (copy4_of_four eau0 (h ▸ es0) euv1.symm eau1.symm hav1 hu01)
  have hs0v2 : s0 ≠ v2 := fun h => hc4 (copy4_of_four eau0 (h ▸ es0) euv2.symm eau2.symm hav2 hu02)
  have hs1v0 : s1 ≠ v0 := fun h => hc4 (copy4_of_four eau1 (h ▸ es1) euv0.symm eau0.symm hav0 hu01.symm)
  have hs1v2 : s1 ≠ v2 := fun h => hc4 (copy4_of_four eau1 (h ▸ es1) euv2.symm eau2.symm hav2 hu12)
  have hs2v0 : s2 ≠ v0 := fun h => hc4 (copy4_of_four eau2 (h ▸ es2) euv0.symm eau0.symm hav0 hu02.symm)
  have hs2v1 : s2 ≠ v1 := fun h => hc4 (copy4_of_four eau2 (h ▸ es2) euv1.symm eau1.symm hav1 hu12.symm)
  have hs01 : s0 ≠ s1 := fun h => hc4 (copy4_of_four eau0 es0 (h ▸ es1.symm) eau1.symm hs0a.symm hu01)
  have hs02 : s0 ≠ s2 := fun h => hc4 (copy4_of_four eau0 es0 (h ▸ es2.symm) eau2.symm hs0a.symm hu02)
  have hs12 : s1 ≠ s2 := fun h => hc4 (copy4_of_four eau1 es1 (h ▸ es2.symm) eau2.symm hs1a.symm hu12)
  -- Helper for 1 v_k + 1 s_j + 1 untouched arm (k, j, l distinct)
  have hb'_ne_v : ∀ (vj sj uj : V), G.Adj uj vj → G.Adj uj sj →
      (G.Adj vj b' ∨ G.Adj sj b') → b' ≠ vj ∧ b' ≠ sj := by
    intro vj sj uj euv eus h
    rcases h with hvb | hsb
    · exact ⟨hvb.ne.symm, fun heq => htf uj vj sj euv (heq ▸ hvb) eus.symm⟩
    · exact ⟨fun heq => htf uj sj vj eus (heq ▸ hsb) euv.symm, hsb.ne.symm⟩
  have ⟨hb'v0, hb's0⟩ := hb'_ne_v v0 s0 u0 euv0 es0 (by rcases hx0_or with rfl | rfl; exact Or.inl ex0b'; exact Or.inr ex0b')
  have ⟨hb'v1, hb's1⟩ := hb'_ne_v v1 s1 u1 euv1 es1 (by rcases hx1_or with rfl | rfl; exact Or.inl ex1b'; exact Or.inr ex1b')
  have ⟨hb'v2, hb's2⟩ := hb'_ne_v v2 s2 u2 euv2 es2 (by rcases hx2_or with rfl | rfl; exact Or.inl ex2b'; exact Or.inr ex2b')
  rcases hx0_or with hx0 | hx0 <;> rcases hx1_or with hx1 | hx1 <;> rcases hx2_or with hx2 | hx2
  · rw [hx0] at ex0b'; rw [hx1] at ex1b'
    exact hc4 (copy4_of_four evb0.symm ex0b' ex1b'.symm evb1 hbb'_ne hv01)
  · rw [hx0] at ex0b'; rw [hx1] at ex1b'
    exact hc4 (copy4_of_four evb0.symm ex0b' ex1b'.symm evb1 hbb'_ne hv01)
  · rw [hx0] at ex0b'; rw [hx2] at ex2b'
    exact hc4 (copy4_of_four evb0.symm ex0b' ex2b'.symm evb2 hbb'_ne hv02)
  · rw [hx0] at ex0b'; rw [hx1] at ex1b'; rw [hx2] at ex2b'
    exact hc8 (copy8_of_eight b' s1 u1 a u2 v2 b v0
      ex1b'.symm es1.symm eau1.symm eau2 euv2 evb2 evb0.symm ex0b'
      (by simp [hb's1, hb'u1, hab'.symm, hb'u2, hb'v2, hbb'_ne.symm, hb'v0,
            hs1u1, hs1a, hs1u2, hs1v2, hs1b, hs1v0,
            hau1.symm, hu12, hu1v2, hbu1.symm, hu1v0,
            hau2, hav2, hab, hav0, hu2v2, hbu2.symm, hu2v0,
            hbv2.symm, hv02.symm, hbv0]))
  · rw [hx1] at ex1b'; rw [hx2] at ex2b'
    exact hc4 (copy4_of_four evb1.symm ex1b' ex2b'.symm evb2 hbb'_ne hv12)
  · rw [hx0] at ex0b'; rw [hx1] at ex1b'; rw [hx2] at ex2b'
    exact hc8 (copy8_of_eight b' s0 u0 a u2 v2 b v1
      ex0b'.symm es0.symm eau0.symm eau2 euv2 evb2 evb1.symm ex1b'
      (by simp [hb's0, hb'u0, hab'.symm, hb'u2, hb'v2, hbb'_ne.symm, hb'v1,
            hs0u0, hs0a, hs0u2, hs0v2, hs0b, hs0v1,
            hau0.symm, hu02, hu0v2, hbu0.symm, hu0v1,
            hau2, hav2, hab, hav1, hu2v2, hbu2.symm, hu2v1,
            hbv2.symm, hv12.symm, hbv1]))
  · rw [hx0] at ex0b'; rw [hx1] at ex1b'; rw [hx2] at ex2b'
    exact hc8 (copy8_of_eight b' s0 u0 a u1 v1 b v2
      ex0b'.symm es0.symm eau0.symm eau1 euv1 evb1 evb2.symm ex2b'
      (by simp [hb's0, hb'u0, hab'.symm, hb'u1, hb'v1, hbb'_ne.symm, hb'v2,
            hs0u0, hs0a, hs0u1, hs0v1, hs0b, hs0v2,
            hau0.symm, hu01, hu0v1, hbu0.symm, hu0v2,
            hau1, hav1, hab, hav2, hu1v1, hbu1.symm, hu1v2,
            hbv1.symm, hv12, hbv2]))
  · rw [hx0] at ex0b'; rw [hx1] at ex1b'; rw [hx2] at ex2b'
    exact hc8 (copy8_of_eight b' s0 u0 v0 b v1 u1 s1
      ex0b'.symm es0.symm euv0 evb0 evb1.symm euv1.symm es1 ex1b'
      (by simp [hb's0, hb'u0, hb'v0, hbb'_ne.symm, hb'v1, hb'u1, hb's1,
            hs0u0, hs0v0, hs0b, hs0v1, hs0u1, hs01,
            hu0v0, hbu0.symm, hu0v1, hu01, hs1u0.symm,
            hbv0.symm, hv01, hu1v0.symm, hs1v0.symm,
            hbv1, hbu1, hs1b.symm, hu1v1.symm, hs1v1.symm, hs1u1.symm]))

private lemma theta_partner_adj_arm {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    {a b u0 u1 u2 v0 v1 v2 b' x0 x1 x2 y0 y1 y2 : V}
    (hnd : ([a, b, u0, u1, u2, v0, v1, v2] : List V).Nodup)
    (eau0 : G.Adj a u0) (euv0 : G.Adj u0 v0) (evb0 : G.Adj v0 b)
    (eau1 : G.Adj a u1) (euv1 : G.Adj u1 v1) (evb1 : G.Adj v1 b)
    (eau2 : G.Adj a u2) (euv2 : G.Adj u2 v2) (evb2 : G.Adj v2 b)
    (hnd' : ([u0, b', x0, x1, x2, y0, y1, y2] : List V).Nodup)
    (ex0 : G.Adj u0 x0) (exy0 : G.Adj x0 y0) (eyb0 : G.Adj y0 b')
    (ex1 : G.Adj u0 x1) (exy1 : G.Adj x1 y1) (eyb1 : G.Adj y1 b')
    (ex2 : G.Adj u0 x2) (exy2 : G.Adj x2 y2) (eyb2 : G.Adj y2 b') :
    G.Adj b b' := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    ← ne_eq, not_false_eq_true, List.nodup_nil, and_true] at hnd hnd'
  obtain ⟨⟨hab, hau0, hau1, hau2, hav0, hav1, hav2⟩,
    ⟨hbu0, hbu1, hbu2, hbv0, hbv1, hbv2⟩,
    ⟨hu01, hu02, hu0v0, hu0v1, hu0v2⟩,
    ⟨hu12, hu1v0, hu1v1, hu1v2⟩,
    ⟨hu2v0, hu2v1, hu2v2⟩,
    ⟨hv01, hv02⟩, hv12⟩ := hnd
  obtain ⟨⟨hu0b', hu0x0, hu0x1, hu0x2, hu0y0, hu0y1, hu0y2⟩,
    ⟨hb'x0, hb'x1, hb'x2, hb'y0, hb'y1, hb'y2⟩,
    ⟨hx01, hx02, hx0y0, hx0y1, hx0y2⟩,
    ⟨hx12, hx1y0, hx1y1, hx1y2⟩,
    ⟨hx2y0, hx2y1, hx2y2⟩,
    ⟨hy01, hy02⟩, hy12⟩ := hnd'
  have hallu0' := cubic_three_nbrs hdeg ex0 ex1 ex2 hx01 hx02 hx12
  have has_mid : ∀ x : V, G.Adj u0 x → ∃ y : V, G.Adj x y ∧ G.Adj y b' ∧ y ≠ u0 ∧ y ≠ b' := by
    intro x hx
    rcases hallu0' x hx with rfl | rfl | rfl
    · exact ⟨y0, exy0, eyb0, hu0y0.symm, hb'y0.symm⟩
    · exact ⟨y1, exy1, eyb1, hu0y1.symm, hb'y1.symm⟩
    · exact ⟨y2, exy2, eyb2, hu0y2.symm, hb'y2.symm⟩
  obtain ⟨ya, eya1, eya2, hya_u0, hya_b'⟩ := has_mid a eau0.symm
  obtain ⟨yv, eyv1, eyv2, hyv_u0, hyv_b'⟩ := has_mid v0 euv0
  have hb'a : b' ≠ a := by
    rcases hallu0' a eau0.symm with rfl | rfl | rfl <;> assumption
  have hb'v0 : b' ≠ v0 := by
    rcases hallu0' v0 euv0 with rfl | rfl | rfl <;> assumption
  obtain ⟨t0, et0, ht0u0, ht0b, hallv0⟩ := cubic_third_nbr hdeg euv0.symm evb0 hbu0.symm
  have hyv_or : yv = b ∨ yv = t0 := by
    rcases hallv0 yv eyv1 with rfl | h | h
    · exact absurd rfl hyv_u0
    · exact Or.inl h
    · exact Or.inr h
  rcases hyv_or with hyv | hyv
  · exact hyv ▸ eyv2
  · rw [hyv] at eyv2
    have halla := cubic_three_nbrs hdeg eau0 eau1 eau2 hu01 hu02 hu12
    have hya_or : ya = u1 ∨ ya = u2 := by
      rcases halla ya eya1 with rfl | h | h
      · exact absurd rfl hya_u0
      · exact Or.inl h
      · exact Or.inr h
    have hkill : ∀ (ui vi uj vj : V),
        G.Adj a ui → G.Adj ui vi → G.Adj vi b →
        G.Adj a uj → G.Adj uj vj → G.Adj vj b →
        G.Adj ui b' →
        a ≠ ui → a ≠ uj → a ≠ vi → a ≠ vj →
        b ≠ ui → b ≠ uj → b ≠ vi → b ≠ vj →
        u0 ≠ ui → u0 ≠ uj → u0 ≠ vi → u0 ≠ vj →
        v0 ≠ ui → v0 ≠ uj → v0 ≠ vi → v0 ≠ vj →
        ui ≠ uj → ui ≠ vi → ui ≠ vj → uj ≠ vj → vi ≠ vj →
        False := by
      intro ui vi uj vj eaui euvi evbi eauj euvj evbj euib'
        haui hauj havi havj hbui hbuj hbvi hbvj hu0i hu0j hu0vi hu0vj
        hv0i hv0j hv0vi hv0vj huij huivi huivj hujvj hvij
      obtain ⟨si, esi, hsia, hsivi, hallui⟩ := cubic_third_nbr hdeg eaui.symm euvi havi
      have hb'_or : b' = vi ∨ b' = si := by
        rcases hallui b' euib' with rfl | h | h
        · exact absurd rfl hb'a
        · exact Or.inl h
        · exact Or.inr h
      rcases hb'_or with hb' | hb'
      · exact hc4 (copy4_of_four evbi evb0.symm et0 (hb' ▸ eyv2) hv0vi.symm ht0b.symm)
      · rw [hb'] at eyv2 hb'v0
        have ht0a : t0 ≠ a := fun h => htf a u0 v0 eau0 euv0 (h ▸ et0)
        have ht0ui : t0 ≠ ui := fun h => hc4 (copy4_of_four eau0 euv0 (h ▸ et0) eaui.symm hav0 hu0i)
        have ht0uj : t0 ≠ uj := fun h => hc4 (copy4_of_four eau0 euv0 (h ▸ et0) eauj.symm hav0 hu0j)
        have ht0vj : t0 ≠ vj := fun h => htf b v0 vj evb0.symm (h ▸ et0) evbj
        have ht0si : t0 ≠ si := eyv2.ne
        have ht0v0 : t0 ≠ v0 := et0.ne.symm
        have hsib : si ≠ b := fun h => htf ui vi b euvi evbi (h ▸ esi.symm)
        have hsiui : si ≠ ui := esi.ne.symm
        have hsiuj : si ≠ uj := fun h => htf a ui uj eaui (h ▸ esi) eauj.symm
        have hsivj : si ≠ vj := fun h => hc4 (copy4_of_four eaui (h ▸ esi) euvj.symm eauj.symm havj huij)
        have hsiv0 : si ≠ v0 := hb'v0
        exact hc8 (copy8_of_eight a ui si t0 v0 b vj uj
          eaui esi eyv2.symm et0.symm evb0 evbj.symm euvj.symm eauj.symm
          (by simp [haui, hsia.symm, ht0a.symm, hav0, hab, havj, hauj,
                hsiui.symm, ht0ui.symm, hv0i.symm, hbui.symm, huivj, huij,
                ht0si.symm, hsiv0, hsib, hsivj, hsiuj,
                ht0v0, ht0b, ht0vj, ht0uj,
                hbv0.symm, hv0vj, hv0j, hbvj, hbuj, hujvj.symm]))
    rcases hya_or with hya | hya
    · rw [hya] at eya2
      exact (hkill u1 v1 u2 v2 eau1 euv1 evb1 eau2 euv2 evb2 eya2
        hau1 hau2 hav1 hav2 hbu1 hbu2 hbv1 hbv2 hu01 hu02 hu0v1 hu0v2
        hu1v0.symm hu2v0.symm hv01 hv02 hu12 hu1v1 hu1v2 hu2v2 hv12).elim
    · rw [hya] at eya2
      exact (hkill u2 v2 u1 v1 eau2 euv2 evb2 eau1 euv1 evb1 eya2
        hau2 hau1 hav2 hav1 hbu2 hbu1 hbv2 hbv1 hu02 hu01 hu0v2 hu0v1
        hu2v0.symm hu1v0.symm hv02 hv01 hu12.symm hu2v2 hu2v1 hu1v1 hv12.symm).elim

private lemma no_theta333 {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hinv : ¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z)))
    {a0 b0 u0 u1 u2 v0 v1 v2 : V}
    (hnd : ([a0, b0, u0, u1, u2, v0, v1, v2] : List V).Nodup)
    (eau0 : G.Adj a0 u0) (euv0 : G.Adj u0 v0) (evb0 : G.Adj v0 b0)
    (eau1 : G.Adj a0 u1) (euv1 : G.Adj u1 v1) (evb1 : G.Adj v1 b0)
    (eau2 : G.Adj a0 u2) (euv2 : G.Adj u2 v2) (evb2 : G.Adj v2 b0) : False := by
  let TP (a b : V) : Prop :=
    ∃ (x0 x1 x2 y0 y1 y2 : V),
      ([a, b, x0, x1, x2, y0, y1, y2] : List V).Nodup ∧
      G.Adj a x0 ∧ G.Adj x0 y0 ∧ G.Adj y0 b ∧
      G.Adj a x1 ∧ G.Adj x1 y1 ∧ G.Adj y1 b ∧
      G.Adj a x2 ∧ G.Adj x2 y2 ∧ G.Adj y2 b
  have hTP_ne : ∀ {a b : V}, TP a b → a ≠ b := by
    rintro a b ⟨x0, x1, x2, y0, y1, y2, hnd', _⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
    exact hnd'.1.1
  have hTP_symm : ∀ {a b : V}, TP a b → TP b a := by
    rintro a b ⟨x0, x1, x2, y0, y1, y2, hnd', ea0, e0, eb0, ea1, e1, eb1, ea2, e2, eb2⟩
    refine ⟨y0, y1, y2, x0, x1, x2, ?_, eb0.symm, e0.symm, ea0.symm,
      eb1.symm, e1.symm, ea1.symm, eb2.symm, e2.symm, ea2.symm⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      ← ne_eq, not_false_eq_true, List.nodup_nil, and_true] at hnd' ⊢
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, ⟨h8, h9, h10, h11, h12, h13⟩,
      ⟨h14, h15, h16, h17, h18⟩, ⟨h19, h20, h21, h22⟩, ⟨h23, h24, h25⟩,
      ⟨h26, h27⟩, h28⟩ := hnd'
    exact ⟨⟨h1.symm, h11, h12, h13, h8, h9, h10⟩,
      ⟨h5, h6, h7, h2, h3, h4⟩,
      ⟨h26, h27, h16.symm, h20.symm, h23.symm⟩,
      ⟨h28, h17.symm, h21.symm, h24.symm⟩,
      ⟨h18.symm, h22.symm, h25.symm⟩,
      ⟨h14, h15⟩, h19⟩
  have hTP_iso : ∀ (g : G ≃g G) {a b : V}, TP a b → TP (g a) (g b) := by
    rintro g a b ⟨x0, x1, x2, y0, y1, y2, hnd', ea0, e0, eb0, ea1, e1, eb1, ea2, e2, eb2⟩
    refine ⟨g x0, g x1, g x2, g y0, g y1, g y2, ?_,
      g.map_rel_iff.mpr ea0, g.map_rel_iff.mpr e0, g.map_rel_iff.mpr eb0,
      g.map_rel_iff.mpr ea1, g.map_rel_iff.mpr e1, g.map_rel_iff.mpr eb1,
      g.map_rel_iff.mpr ea2, g.map_rel_iff.mpr e2, g.map_rel_iff.mpr eb2⟩
    simpa using hnd'.map g.injective
  have hTP_base : TP a0 b0 := ⟨u0, u1, u2, v0, v1, v2, hnd, eau0, euv0, evb0, eau1, euv1, evb1, eau2, euv2, evb2⟩
  have hTP_exists : ∀ a : V, ∃ b : V, TP a b := by
    intro a
    obtain ⟨g, hg⟩ := hvt a0 a
    exact ⟨g b0, hg ▸ hTP_iso g hTP_base⟩
  have hTP_uniq : ∀ {a b b' : V}, TP a b → TP a b' → b = b' := by
    rintro a b b' ⟨x0, x1, x2, y0, y1, y2, hnd1, ea0, e0, eb0, ea1, e1, eb1, ea2, e2, eb2⟩
      ⟨x0', x1', x2', y0', y1', y2', hnd2, ea0', e0', eb0', ea1', e1', eb1', ea2', e2', eb2'⟩
    exact theta_partner_unique hdeg htf hc4 hc8 hnd1 ea0 e0 eb0 ea1 e1 eb1 ea2 e2 eb2
      hnd2 ea0' e0' eb0' ea1' e1' eb1' ea2' e2' eb2'
  have hTP_adj : ∀ {a b a' b' : V}, TP a b → TP a' b' → G.Adj a a' → G.Adj b b' := by
    rintro a b a' b' ⟨x0, x1, x2, y0, y1, y2, hnd1, ea0, e0, eb0, ea1, e1, eb1, ea2, e2, eb2⟩
      ⟨z0, z1, z2, w0, w1, w2, hnd2, ez0, ezw0, ew0, ez1, ezw1, ew1, ez2, ezw2, ew2⟩ haa'
    have hnd1_s := hnd1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      ← ne_eq, not_false_eq_true, List.nodup_nil, and_true] at hnd1_s
    obtain ⟨⟨hab, hax0, hax1, hax2, hay0, hay1, hay2⟩,
      ⟨hbx0, hbx1, hbx2, hby0, hby1, hby2⟩,
      ⟨hx01, hx02, hx0y0, hx0y1, hx0y2⟩,
      ⟨hx12, hx1y0, hx1y1, hx1y2⟩,
      ⟨hx2y0, hx2y1, hx2y2⟩,
      ⟨hy01, hy02⟩, hy12⟩ := hnd1_s
    have halla := cubic_three_nbrs hdeg ea0 ea1 ea2 hx01 hx02 hx12
    rcases halla a' haa' with ha' | ha' | ha'
    · subst a'
      exact theta_partner_adj_arm hdeg htf hc4 hc8 hnd1 ea0 e0 eb0 ea1 e1 eb1 ea2 e2 eb2
        hnd2 ez0 ezw0 ew0 ez1 ezw1 ew1 ez2 ezw2 ew2
    · subst a'
      have hnd_p : ([a, b, x1, x0, x2, y1, y0, y2] : List V).Nodup := by
        simp [hab, hax1, hax0, hax2, hay1, hay0, hay2, hbx1, hbx0, hbx2, hby1, hby0, hby2,
          hx01.symm, hx12, hx1y1, hx1y0, hx1y2, hx02, hx0y1, hx0y0, hx0y2,
          hx2y1, hx2y0, hx2y2, hy01.symm, hy12, hy02]
      exact theta_partner_adj_arm hdeg htf hc4 hc8 hnd_p ea1 e1 eb1 ea0 e0 eb0 ea2 e2 eb2
        hnd2 ez0 ezw0 ew0 ez1 ezw1 ew1 ez2 ezw2 ew2
    · subst a'
      have hnd_p : ([a, b, x2, x0, x1, y2, y0, y1] : List V).Nodup := by
        simp [hab, hax2, hax0, hax1, hay2, hay0, hay1, hbx2, hbx0, hbx1, hby2, hby0, hby1,
          hx02.symm, hx12.symm, hx2y2, hx2y0, hx2y1, hx01, hx0y2, hx0y0, hx0y1,
          hx1y2, hx1y0, hx1y1, hy02.symm, hy12.symm, hy01]
      exact theta_partner_adj_arm hdeg htf hc4 hc8 hnd_p ea2 e2 eb2 ea0 e0 eb0 ea1 e1 eb1
        hnd2 ez0 ezw0 ew0 ez1 ezw1 ew1 ez2 ezw2 ew2
  let f : V → V := fun a => (hTP_exists a).choose
  have hf_spec : ∀ a : V, TP a (f a) := fun a => (hTP_exists a).choose_spec
  have hf_inv : ∀ a : V, f (f a) = a := fun a => hTP_uniq (hf_spec (f a)) (hTP_symm (hf_spec a))
  have hf_comm : ∀ (g : G ≃g G) (z : V), g (f z) = f (g z) := fun g z =>
    hTP_uniq (hTP_iso g (hf_spec z)) (hf_spec (g z))
  let σ : G ≃g G :=
    { toFun := f
      invFun := f
      left_inv := hf_inv
      right_inv := hf_inv
      map_rel_iff' := by
        intro x y
        constructor
        · intro hxy
          have := hTP_adj (hf_spec (f x)) (hf_spec (f y)) hxy
          rwa [hf_inv, hf_inv] at this
        · intro hxy
          exact hTP_adj (hf_spec x) (hf_spec y) hxy }
  have hσ_ne1 : σ ≠ 1 := by
    intro h1
    have hfx : f a0 = a0 := congrArg (fun (φ : G ≃g G) => φ a0) h1
    exact hTP_ne (hf_spec a0) hfx.symm
  exact hinv ⟨σ, hσ_ne1, hf_inv, fun x y =>
    let ⟨g, hg⟩ := hvt x y
    ⟨g, hg, hf_comm g⟩⟩

private lemma no_antipodal_spoke_chord {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hinv : ¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z)))
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c i ≠ w j) (hspoke : ∀ i, G.Adj (c i) (w i))
    (i : Fin 6) : ¬ G.Adj (w i) (w (i + 3)) := by
  intro hadj
  have hci : ∀ a b : Fin 6, a ≠ b → c a ≠ c b := fun a b h heq => h (c.injective heq)
  have hwi : w i ≠ w (i + 3) := fun h => fin6_ne_add3 i (w.injective h)
  obtain ⟨s01, s02, s03, s04, s05, s12, s13, s14, s15, s23, s24, s25, s34, s35, s45⟩ := fin6_ne_shifts i
  have hnd : ([c i, c (i + 3), c (i + 1), c (i + 5), w i, c (i + 2), c (i + 4), w (i + 3)] : List V).Nodup := by
    simp [hdisj, fun a b => (hdisj a b).symm, hwi,
      hci _ _ s03, hci _ _ s01, hci _ _ s05, hci _ _ s02, hci _ _ s04,
      hci _ _ s13.symm, hci _ _ s35, hci _ _ s23.symm, hci _ _ s34,
      hci _ _ s15, hci _ _ s12, hci _ _ s14, hci _ _ s25.symm, hci _ _ s45.symm, hci _ _ s24]
  have e01 : G.Adj (c i) (c (i + 1)) := copy6_adj c i
  have e12 : G.Adj (c (i + 1)) (c (i + 2)) := by
    have h := copy6_adj c (i + 1); rwa [fin6_add1_add1 i] at h
  have e23 : G.Adj (c (i + 2)) (c (i + 3)) := by
    have h := copy6_adj c (i + 2); rwa [fin6_add2_add1 i] at h
  have e05 : G.Adj (c i) (c (i + 5)) := copy6_adj_prev c i
  have e54 : G.Adj (c (i + 5)) (c (i + 4)) := by
    have h := (copy6_adj c (i + 4)).symm; rwa [fin6_add4_add1 i] at h
  have e43 : G.Adj (c (i + 4)) (c (i + 3)) := by
    have h := (copy6_adj c (i + 3)).symm; rwa [fin6_add3_add1 i] at h
  exact no_theta333 hdeg hvt htf hc4 hc8 hinv hnd
    e01 e12 e23 e05 e54 e43 (hspoke i) hadj (hspoke (i + 3)).symm

private lemma collar_indep {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hinv : ¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z)))
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c i ≠ w j) (hspoke : ∀ i, G.Adj (c i) (w i))
    (hant : ∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) :
    ∀ i j : Fin 6, ¬ G.Adj (w i) (w j) := by
  intro i j hadj
  have hj := hant i j hadj
  subst hj
  exact no_antipodal_spoke_chord hdeg hvt htf hc4 hc8 hinv c w hdisj hspoke i hadj

/- Theorem 2: No two distinct 6-cycles share a 2-edge path -/

private lemma no_shared_path2 {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (c1 c2 : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c1 i ≠ w j) (hspoke : ∀ i, G.Adj (c1 i) (w i))
    (hindep : ∀ i j : Fin 6, ¬ G.Adj (w i) (w j))
    (hext : ∀ u : V, (∀ i, u ≠ c1 i) → (∀ i, u ≠ w i) →
      ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3)
    (h0 : c1 0 = c2 0) (h1 : c1 1 = c2 1) (h2 : c1 2 = c2 2) :
    Set.range c1 = Set.range c2 := by
  have hnb2 := collar_nbr_cases hdeg c1 w hdisj hspoke 2 (c2 3) (h2 ▸ copy6_adj c2 2)
  have hnb0 := collar_nbr_cases hdeg c1 w hdisj hspoke 0 (c2 5) (h0 ▸ copy6_adj_prev c2 0)
  have h23_ne : c2 3 ≠ c1 1 := fun h => absurd (c2.injective (h.trans h1)) (by decide)
  have h05_ne : c2 5 ≠ c1 1 := fun h => absurd (c2.injective (h.trans h1)) (by decide)
  have h3_or : c2 3 = c1 3 ∨ c2 3 = w 2 := by
    rcases hnb2 with h | h | h
    · exact Or.inl h
    · exact absurd h (by simpa using h23_ne)
    · exact Or.inr h
  have h5_or : c2 5 = c1 5 ∨ c2 5 = w 0 := by
    rcases hnb0 with h | h | h
    · exact absurd h (by simpa using h05_ne)
    · exact Or.inl h
    · exact Or.inr h
  have h34 : G.Adj (c2 3) (c2 4) := copy6_adj c2 3
  have h45 : G.Adj (c2 4) (c2 5) := copy6_adj c2 4
  rcases h3_or with h3 | h3 <;> rcases h5_or with h5 | h5
  · have hnb3 := collar_nbr_cases hdeg c1 w hdisj hspoke 3 (c2 4) (h3 ▸ h34)
    have h4_ne2 : c2 4 ≠ c1 2 := fun h => absurd (c2.injective (h.trans h2)) (by decide)
    rcases hnb3 with h4 | h4 | h4
    · ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact ⟨0, h0.symm⟩
        · exact ⟨1, h1.symm⟩
        · exact ⟨2, h2.symm⟩
        · exact ⟨3, h3⟩
        · exact ⟨4, h4⟩
        · exact ⟨5, h5⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
        · exact ⟨2, h2⟩
        · exact ⟨3, h3.symm⟩
        · exact ⟨4, h4.symm⟩
        · exact ⟨5, h5.symm⟩
    · exact absurd h4 (by simpa using h4_ne2)
    · have hnb5 := collar_nbr_cases hdeg c1 w hdisj hspoke 5 (w 3) (h5 ▸ h4 ▸ h45.symm)
      rcases hnb5 with h | h | h
      · exact (hdisj _ _ h.symm).elim
      · exact (hdisj _ _ h.symm).elim
      · exact absurd (w.injective h) (by decide)
  · have hnb3 := collar_nbr_cases hdeg c1 w hdisj hspoke 3 (c2 4) (h3 ▸ h34)
    have h4_ne2 : c2 4 ≠ c1 2 := fun h => absurd (c2.injective (h.trans h2)) (by decide)
    rcases hnb3 with h4 | h4 | h4
    · have hnb4 := collar_nbr_cases hdeg c1 w hdisj hspoke 4 (w 0) (h4 ▸ h5 ▸ h45)
      rcases hnb4 with h | h | h
      · exact (hdisj _ _ h.symm).elim
      · exact (hdisj _ _ h.symm).elim
      · exact absurd (w.injective h) (by decide)
    · exact absurd h4 (by simpa using h4_ne2)
    · exact (hindep 3 0 (h4 ▸ h5 ▸ h45)).elim
  · have hnb5 := collar_nbr_cases hdeg c1 w hdisj hspoke 5 (c2 4) (h5 ▸ h45.symm)
    have h4_ne0 : c2 4 ≠ c1 0 := fun h => absurd (c2.injective (h.trans h0)) (by decide)
    rcases hnb5 with h4 | h4 | h4
    · exact absurd h4 (by simpa using h4_ne0)
    · have hnb4 := collar_nbr_cases hdeg c1 w hdisj hspoke 4 (w 2) (h4 ▸ h3 ▸ h34.symm)
      rcases hnb4 with h | h | h
      · exact (hdisj _ _ h.symm).elim
      · exact (hdisj _ _ h.symm).elim
      · exact absurd (w.injective h) (by decide)
    · exact (hindep 2 5 (h3 ▸ h4 ▸ h34)).elim
  · have h4_not_w : ∀ i : Fin 6, c2 4 ≠ w i := fun i hi =>
      hindep 2 i (h3 ▸ hi ▸ h34)
    have h4_not_c : ∀ i : Fin 6, c2 4 ≠ c1 i := by
      intro i hi
      have hnbi := collar_nbr_cases hdeg c1 w hdisj hspoke i (w 2) (hi ▸ h3 ▸ h34.symm)
      have hi2 : i = 2 := by
        rcases hnbi with h | h | h
        · exact (hdisj _ _ h.symm).elim
        · exact (hdisj _ _ h.symm).elim
        · exact (w.injective h).symm
      subst hi2
      exact absurd (c2.injective (hi.trans h2)) (by decide)
    exact absurd (hext (c2 4) h4_not_c h4_not_w 2 0 (h3 ▸ h34.symm) (h5 ▸ h45)) (by decide)

private lemma hex_on_spoke {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c i ≠ w j) (hspoke : ∀ i, G.Adj (c i) (w i))
    (hindep : ∀ i j : Fin 6, ¬ G.Adj (w i) (w j))
    (hext : ∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
      ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3)
    (i : Fin 6) (h : (cycleGraph 6).Copy G)
    (hh0 : h 0 = c (i + 1)) (hh1 : h 1 = c i) (hh2 : h 2 = w i) :
    h 5 = w (i + 1) ∧
    (∀ k : Fin 6, h 3 ≠ c k) ∧ (∀ k : Fin 6, h 3 ≠ w k) ∧
    (∀ k : Fin 6, h 4 ≠ c k) ∧ (∀ k : Fin 6, h 4 ≠ w k) := by
  have h5_nbr := collar_nbr_cases hdeg c w hdisj hspoke (i + 1) (h 5)
    (hh0 ▸ copy6_adj_prev h 0)
  have h5_ne_ci : h 5 ≠ c i := fun heq => absurd (h.injective (heq.trans hh1.symm)) (by decide)
  have h5_eq : h 5 = w (i + 1) := by
    rcases h5_nbr with h5 | h5 | h5
    · obtain ⟨c', hc', hrc'⟩ := copy6_rotate c i
      obtain ⟨hr, hhr, hrr⟩ := copy6_rev h
      obtain ⟨h', hh', hrh'⟩ := copy6_rotate hr 5
      have ha0 : c' 0 = h' 0 := by
        rw [hc' 0, hh' 0, hhr, fin6_zero_add i, show -((0 : Fin 6) + 5) = 1 by decide, hh1]
      have ha1 : c' 1 = h' 1 := by
        rw [hc' 1, hh' 1, hhr, fin6_one_add i, show -((1 : Fin 6) + 5) = 0 by decide, hh0]
      have ha2 : c' 2 = h' 2 := by
        rw [hc' 2, hh' 2, hhr, fin6_two_add i, show -((2 : Fin 6) + 5) = 5 by decide, h5]
      let w' : Fin 6 ↪ V := ⟨fun a => w (a + i), fun a b hab => add_right_cancel (w.injective hab)⟩
      have hw'd : ∀ a b, c' a ≠ w' b := fun a b => by
        rw [hc' a]; exact hdisj (a + i) (b + i)
      have hw's : ∀ a, G.Adj (c' a) (w' a) := fun a => by
        rw [hc' a]; exact hspoke (a + i)
      have hw'i : ∀ a b, ¬ G.Adj (w' a) (w' b) := fun a b => hindep (a + i) (b + i)
      have hw'e : ∀ u, (∀ a, u ≠ c' a) → (∀ a, u ≠ w' a) →
          ∀ a b, G.Adj u (w' a) → G.Adj u (w' b) → b = a ∨ b = a + 3 := by
        intro u huc huw a b ha hb
        have huc' : ∀ k, u ≠ c k := fun k => by
          have := huc (k - i)
          rw [hc' (k - i), fin6_sub_add k i] at this
          exact this
        have huw' : ∀ k, u ≠ w k := fun k => by
          have := huw (k - i)
          change u ≠ w (k - i + i) at this
          rwa [fin6_sub_add k i] at this
        exact fin6_add_anti a b i (hext u huc' huw' (a + i) (b + i) ha hb)
      have hrange := no_shared_path2 hdeg c' h' w' hw'd hw's hw'i hw'e ha0 ha1 ha2
      rw [hrc', hrh', hrr] at hrange
      have hwi : w i ∈ Set.range c := by rw [hrange]; exact ⟨2, hh2⟩
      obtain ⟨j, hj⟩ := hwi
      exact (hdisj j i hj).elim
    · rw [fin6_add1_add5 i] at h5
      exact absurd h5 h5_ne_ci
    · exact h5
  have h3_adj : G.Adj (w i) (h 3) := hh2 ▸ copy6_adj h 2
  have h4_adj : G.Adj (h 4) (w (i + 1)) := h5_eq ▸ copy6_adj h 4
  have h3_nw : ∀ k : Fin 6, h 3 ≠ w k := fun k hk => hindep i k (hk ▸ h3_adj)
  have h4_nw : ∀ k : Fin 6, h 4 ≠ w k := fun k hk => hindep k (i + 1) (hk ▸ h4_adj)
  have h3_nc : ∀ k : Fin 6, h 3 ≠ c k := by
    intro k hk
    have hnb := collar_nbr_cases hdeg c w hdisj hspoke k (w i) (hk ▸ h3_adj.symm)
    rcases hnb with h' | h' | h'
    · exact (hdisj _ _ h'.symm).elim
    · exact (hdisj _ _ h'.symm).elim
    · have hki : i = k := w.injective h'
      subst hki
      exact absurd (h.injective (hk.trans hh1.symm)) (by decide)
  have h4_nc : ∀ k : Fin 6, h 4 ≠ c k := by
    intro k hk
    have hnb := collar_nbr_cases hdeg c w hdisj hspoke k (w (i + 1)) (hk ▸ h4_adj)
    rcases hnb with h' | h' | h'
    · exact (hdisj _ _ h'.symm).elim
    · exact (hdisj _ _ h'.symm).elim
    · have hki : i + 1 = k := w.injective h'
      subst hki
      exact absurd (h.injective (hk.trans hh0.symm)) (by decide)
  exact ⟨h5_eq, h3_nc, h3_nw, h4_nc, h4_nw⟩

/- Theorem 3: Complete elimination of the `c = 3` honeycomb case via twin-rotation `16`-cycle -/

private lemma sixteen_cycle_or_opp_collapse {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hcollar_indep : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3))
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c i ≠ w j) (hspoke : ∀ i, G.Adj (c i) (w i))
    (hindep : ∀ i j : Fin 6, ¬ G.Adj (w i) (w j))
    (hext : ∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
      ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3)
    (h_all : ∀ v x y : V, G.Adj v x → G.Adj v y → x ≠ y →
      ∃ h : (cycleGraph 6).Copy G, h 0 = x ∧ h 1 = v ∧ h 2 = y) :
    cycleGraph 16 ⊑ G ∨
      ∃ h2 : (cycleGraph 6).Copy G,
        h2 0 = c 5 ∧ h2 1 = c 0 ∧ h2 2 = w 0 ∧ h2 5 = w 5 ∧
        G.Adj (h2 3) (w 0) ∧ G.Adj (h2 3) (w 3) ∧
        G.Adj (h2 4) (w 5) ∧ G.Adj (h2 4) (w 2) := by
  obtain ⟨h1, h10, h11, h12⟩ := h_all (c 0) (c 1) (w 0) (copy6_adj c 0) (hspoke 0) (hdisj 1 0)
  obtain ⟨h15, h13_nc, h13_nw, h14_nc, h14_nw⟩ :=
    hex_on_spoke hdeg c w hdisj hspoke hindep hext 0 h1 h10 h11 h12
  obtain ⟨h3, h30, h31, h32⟩ := h_all (c 2) (c 3) (w 2) (copy6_adj c 2) (hspoke 2) (hdisj 3 2)
  obtain ⟨h35, h33_nc, h33_nw, h34_nc, h34_nw⟩ :=
    hex_on_spoke hdeg c w hdisj hspoke hindep hext 2 h3 h30 h31 h32
  obtain ⟨cr, hcr, _⟩ := copy6_rev c
  let wr : Fin 6 ↪ V := ⟨fun i => w (-i), fun i j hij => neg_inj.mp (w.injective hij)⟩
  have hwr_d : ∀ i j, cr i ≠ wr j := fun i j => by rw [hcr]; exact hdisj (-i) (-j)
  have hwr_s : ∀ i, G.Adj (cr i) (wr i) := fun i => by rw [hcr]; exact hspoke (-i)
  have hwr_i : ∀ i j, ¬ G.Adj (wr i) (wr j) := fun i j => hindep (-i) (-j)
  have hwr_e : ∀ u, (∀ i, u ≠ cr i) → (∀ i, u ≠ wr i) →
      ∀ i j, G.Adj u (wr i) → G.Adj u (wr j) → j = i ∨ j = i + 3 := by
    intro u huc huw i j hi hj
    have huc' : ∀ k, u ≠ c k := fun k => by
      have := huc (-k); rw [hcr, fin6_neg_neg k] at this; exact this
    have huw' : ∀ k, u ≠ w k := fun k => by
      have := huw (-k); change u ≠ w (- -k) at this; rwa [fin6_neg_neg k] at this
    exact fin6_neg_anti i j (hext u huc' huw' (-i) (-j) hi hj)
  have e05 : G.Adj (c 0) (c 5) := copy6_adj_prev c 0
  obtain ⟨h2, h20, h21, h22⟩ := h_all (c 0) (c 5) (w 0) e05 (hspoke 0) (hdisj 5 0)
  have h20' : h2 0 = cr (0 + 1) := by rw [h20, hcr]; rfl
  have h21' : h2 1 = cr 0 := by rw [h21, hcr]; rfl
  have h22' : h2 2 = wr 0 := by rw [h22]; rfl
  obtain ⟨h25', h23_nc', h23_nw', h24_nc', h24_nw'⟩ :=
    hex_on_spoke hdeg cr wr hwr_d hwr_s hwr_i hwr_e 0 h2 h20' h21' h22'
  have h25 : h2 5 = w 5 := by
    change h2 5 = w (-(0 + 1)) at h25'
    rwa [show -((0 : Fin 6) + 1) = 5 by decide] at h25'
  have h23_nc : ∀ k, h2 3 ≠ c k := fun k => by
    have := h23_nc' (-k); rw [hcr, fin6_neg_neg k] at this; exact this
  have h23_nw : ∀ k, h2 3 ≠ w k := fun k => by
    have := h23_nw' (-k); change h2 3 ≠ w (- -k) at this; rwa [fin6_neg_neg k] at this
  have h24_nc : ∀ k, h2 4 ≠ c k := fun k => by
    have := h24_nc' (-k); rw [hcr, fin6_neg_neg k] at this; exact this
  have h24_nw : ∀ k, h2 4 ≠ w k := fun k => by
    have := h24_nw' (-k); change h2 4 ≠ w (- -k) at this; rwa [fin6_neg_neg k] at this
  let b1 := h1 3; let a1 := h1 4
  let b5 := h2 3; let a5 := h2 4
  let b3 := h3 3; let a3 := h3 4
  have eb1 : G.Adj (w 0) b1 := h12 ▸ copy6_adj h1 2
  have eba1 : G.Adj b1 a1 := copy6_adj h1 3
  have ea1 : G.Adj a1 (w 1) := by simpa [h15] using copy6_adj h1 4
  have eb5 : G.Adj (w 0) b5 := h22 ▸ copy6_adj h2 2
  have eba5 : G.Adj b5 a5 := copy6_adj h2 3
  have ea5 : G.Adj a5 (w 5) := h25 ▸ copy6_adj h2 4
  have eb3 : G.Adj (w 2) b3 := h32 ▸ copy6_adj h3 2
  have eba3 : G.Adj b3 a3 := copy6_adj h3 3
  have ea3 : G.Adj a3 (w 3) := by simpa [h35] using copy6_adj h3 4
  -- Pairwise distinctness of {b1, a1, b5, a5, b3, a3} without bipartiteness
  have hb3_b1 : b3 ≠ b1 := fun heq =>
    absurd (hext b3 h33_nc h33_nw 2 0 eb3.symm (heq ▸ eb1.symm)) (by decide)
  have hb3_b5 : b3 ≠ b5 := fun heq =>
    absurd (hext b3 h33_nc h33_nw 2 0 eb3.symm (heq ▸ eb5.symm)) (by decide)
  have ha3_a1 : a3 ≠ a1 := fun heq =>
    absurd (hext a3 h34_nc h34_nw 3 1 ea3 (heq ▸ ea1)) (by decide)
  have ha3_a5 : a3 ≠ a5 := fun heq =>
    absurd (hext a3 h34_nc h34_nw 3 5 ea3 (heq ▸ ea5)) (by decide)
  have ha5_a1 : a5 ≠ a1 := fun heq =>
    absurd (hext a5 h24_nc h24_nw 5 1 ea5 (heq ▸ ea1)) (by decide)
  have hb5_a1 : b5 ≠ a1 := fun heq =>
    absurd (hext b5 h23_nc h23_nw 0 1 eb5.symm (heq ▸ ea1)) (by decide)
  have hb1_a5 : b1 ≠ a5 := fun heq =>
    absurd (hext b1 h13_nc h13_nw 0 5 eb1.symm (heq ▸ ea5)) (by decide)
  have hb3_a1 : b3 ≠ a1 := fun heq =>
    absurd (hext b3 h33_nc h33_nw 2 1 eb3.symm (heq ▸ ea1)) (by decide)
  have hb1_a3 : b1 ≠ a3 := by
    intro heq
    have hw03 : w 0 ≠ w 3 := fun h => absurd (w.injective h) (by decide)
    have hallb1 := cubic_three_nbrs hdeg eb1.symm (heq ▸ ea3) eba1 hw03 (h14_nw 0).symm (h14_nw 3).symm
    rcases hallb1 b3 (heq ▸ eba3.symm) with h | h | h
    · exact h33_nw 0 h
    · exact h33_nw 3 h
    · exact hb3_a1 h
  have hb1_b5 : b1 ≠ b5 := by
    intro heq
    obtain ⟨h1', hh1', hr1'⟩ := copy6_rotate h1 1
    obtain ⟨h2', hh2', hr2'⟩ := copy6_rotate h2 1
    obtain ⟨wh1, hwh1d, hwh1s, hwh1i, hwh1e⟩ := hcollar_indep h1'
    have h0' : h1' 0 = h2' 0 := by rw [hh1' 0, hh2' 0]; exact h11.trans h21.symm
    have h1'eq : h1' 1 = h2' 1 := by rw [hh1' 1, hh2' 1]; exact h12.trans h22.symm
    have h2'eq : h1' 2 = h2' 2 := by rw [hh1' 2, hh2' 2]; exact heq
    have hr := no_shared_path2 hdeg h1' h2' wh1 hwh1d hwh1s hwh1i hwh1e h0' h1'eq h2'eq
    rw [hr1', hr2'] at hr
    have hc1_mem : c 1 ∈ Set.range h2 := by rw [← hr]; exact ⟨0, h10⟩
    obtain ⟨j, hj⟩ := hc1_mem
    fin_cases j
    · exact absurd (c.injective (hj.symm.trans h20)) (by decide)
    · exact absurd (c.injective (hj.symm.trans h21)) (by decide)
    · exact hdisj 1 0 (hj.symm.trans h22)
    · exact h23_nc 1 hj
    · exact h24_nc 1 hj
    · exact hdisj 1 5 (hj.symm.trans h25)
  by_cases hcoll : b5 = a3
  · right
    have hw03 : w 0 ≠ w 3 := fun h => absurd (w.injective h) (by decide)
    have hallb5 := cubic_three_nbrs hdeg eb5.symm (hcoll ▸ ea3) eba5 hw03 (h24_nw 0).symm (h24_nw 3).symm
    have ha5_eq_b3 : b3 = a5 := by
      rcases hallb5 b3 (hcoll ▸ eba3.symm) with h | h | h
      · exact (h33_nw 0 h).elim
      · exact (h33_nw 3 h).elim
      · exact h
    exact ⟨h2, h20, h21, h22, h25, eb5.symm,
      by change G.Adj b5 (w 3); rw [hcoll]; exact ea3,
      ea5,
      by change G.Adj a5 (w 2); rw [← ha5_eq_b3]; exact eb3.symm⟩
  · left
    have hb3_a5 : b3 ≠ a5 := by
      intro heq
      have hw25 : w 2 ≠ w 5 := fun h => absurd (w.injective h) (by decide)
      have hallb3 := cubic_three_nbrs hdeg eb3.symm (heq ▸ ea5) eba3 hw25 (h34_nw 2).symm (h34_nw 5).symm
      rcases hallb3 b5 (heq ▸ eba5.symm) with h | h | h
      · exact h23_nw 2 h
      · exact h23_nw 5 h
      · exact hcoll h
    have hci : ∀ i j : Fin 6, i ≠ j → c i ≠ c j := fun i j hij h => hij (c.injective h)
    have hwi : ∀ i j : Fin 6, i ≠ j → w i ≠ w j := fun i j hij h => hij (w.injective h)
    have hb3_nc : ∀ k, b3 ≠ c k := h33_nc
    have hb3_nw : ∀ k, b3 ≠ w k := h33_nw
    have ha3_nc : ∀ k, a3 ≠ c k := h34_nc
    have ha3_nw : ∀ k, a3 ≠ w k := h34_nw
    have ha5_nc : ∀ k, a5 ≠ c k := h24_nc
    have ha5_nw : ∀ k, a5 ≠ w k := h24_nw
    have hb5_nc : ∀ k, b5 ≠ c k := h23_nc
    have hb5_nw : ∀ k, b5 ≠ w k := h23_nw
    have hb1_nc : ∀ k, b1 ≠ c k := h13_nc
    have hb1_nw : ∀ k, b1 ≠ w k := h13_nw
    have ha1_nc : ∀ k, a1 ≠ c k := h14_nc
    have ha1_nw : ∀ k, a1 ≠ w k := h14_nw
    have hnd16 : ([c 1, c 2, w 2, b3, a3, w 3, c 3, c 4, c 5, w 5, a5, b5, w 0, b1, a1, w 1] : List V).Nodup := by
      simp [hci 1 2 (by decide), hci 1 3 (by decide), hci 1 4 (by decide), hci 1 5 (by decide),
            hci 2 3 (by decide), hci 2 4 (by decide), hci 2 5 (by decide),
            hci 3 4 (by decide), hci 3 5 (by decide), hci 4 5 (by decide),
            hwi 2 3 (by decide), hwi 2 5 (by decide), hwi 2 0 (by decide), hwi 2 1 (by decide),
            hwi 3 5 (by decide), hwi 3 0 (by decide), hwi 3 1 (by decide),
            hwi 5 0 (by decide), hwi 5 1 (by decide), hwi 0 1 (by decide),
            hdisj, fun i j => (hdisj i j).symm,
            hb3_nc, fun k => (hb3_nc k).symm, hb3_nw, fun k => (hb3_nw k).symm,
            ha3_nc, fun k => (ha3_nc k).symm, ha3_nw, fun k => (ha3_nw k).symm,
            fun k => (ha5_nc k).symm, ha5_nw, fun k => (ha5_nw k).symm,
            fun k => (hb5_nc k).symm, hb5_nw, fun k => (hb5_nw k).symm,
            fun k => (hb1_nc k).symm, hb1_nw, fun k => (hb1_nw k).symm,
            fun k => (ha1_nc k).symm, ha1_nw, fun k => (ha1_nw k).symm,
            hb3_b1, hb3_b5, hb1_b5.symm,
            ha3_a1, ha3_a5, ha5_a1,
            eba3.ne, hb3_a5, hb3_a1,
            eba5.ne.symm, hb5_a1,
            eba1.ne,
            (Ne.symm hcoll), (Ne.symm hb1_a3), (Ne.symm hb1_a5)]
    exact copy16_of_sixteen
      (c 1) (c 2) (w 2) b3 a3 (w 3) (c 3) (c 4) (c 5) (w 5) a5 b5 (w 0) b1 a1 (w 1)
      (copy6_adj c 1) (hspoke 2) eb3 eba3 ea3 (hspoke 3).symm
      (copy6_adj c 3) (copy6_adj c 4) (hspoke 5) ea5.symm eba5.symm eb5.symm
      eb1 eba1 ea1 (hspoke 1).symm hnd16

private lemma sixteen_cycle_of_all_pairs {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hpair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (hcollar_indep : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3))
    (c : (cycleGraph 6).Copy G)
    (h_all : ∀ v x y : V, G.Adj v x → G.Adj v y → x ≠ y →
      ∃ h : (cycleGraph 6).Copy G, h 0 = x ∧ h 1 = v ∧ h 2 = y) :
    cycleGraph 16 ⊑ G := by
  obtain ⟨w, hdisj, hspoke, hindep, hext⟩ := hcollar_indep c
  rcases sixteen_cycle_or_opp_collapse hdeg hcollar_indep c w hdisj hspoke hindep hext h_all with
    hc16 | ⟨h2, h20, h21, h22, h25, eh23_w0, eh23_w3, _, _⟩
  · exact hc16
  · -- Rotate c by +1; opposite collapse there shares common neighbor of w 0 and w 3, contradicting hpair!
    obtain ⟨c', hc', _⟩ := copy6_rotate c 1
    let w' : Fin 6 ↪ V := ⟨fun i => w (i + 1), fun i j hij => add_right_cancel (w.injective hij)⟩
    have hw'd : ∀ i j, c' i ≠ w' j := fun i j => by rw [hc' i]; exact hdisj (i + 1) (j + 1)
    have hw's : ∀ i, G.Adj (c' i) (w' i) := fun i => by rw [hc' i]; exact hspoke (i + 1)
    have hw'i : ∀ i j, ¬ G.Adj (w' i) (w' j) := fun i j => hindep (i + 1) (j + 1)
    have hw'e : ∀ u, (∀ i, u ≠ c' i) → (∀ i, u ≠ w' i) →
        ∀ i j, G.Adj u (w' i) → G.Adj u (w' j) → j = i ∨ j = i + 3 := by
      intro u huc huw i j hi hj
      have huc' : ∀ k, u ≠ c k := fun k => by
        have := huc (k - 1); rw [hc' (k - 1), fin6_sub_add k 1] at this; exact this
      have huw' : ∀ k, u ≠ w k := fun k => by
        have := huw (k - 1); change u ≠ w (k - 1 + 1) at this; rwa [fin6_sub_add k 1] at this
      exact fin6_add_anti i j 1 (hext u huc' huw' (i + 1) (j + 1) hi hj)
    rcases sixteen_cycle_or_opp_collapse hdeg hcollar_indep c' w' hw'd hw's hw'i hw'e h_all with
      hc16' | ⟨h2', h2'0, h2'1, _, h2'5, _, _, eh2'4_w0, eh2'4_w3⟩
    · exact hc16'
    · exfalso
      have hw03 : w 0 ≠ w 3 := fun h => absurd (w.injective h) (by decide)
      have eh2'4_w0' : G.Adj (w 0) (h2' 4) := by
        change G.Adj (h2' 4) (w ((5 : Fin 6) + 1)) at eh2'4_w0
        rw [show (5 : Fin 6) + 1 = 0 by decide] at eh2'4_w0
        exact eh2'4_w0.symm
      have eh2'4_w3' : G.Adj (w 3) (h2' 4) := by
        change G.Adj (h2' 4) (w ((2 : Fin 6) + 1)) at eh2'4_w3
        rw [show (2 : Fin 6) + 1 = 3 by decide] at eh2'4_w3
        exact eh2'4_w3.symm
      have heq_u : h2' 4 = h2 3 :=
        common_nbr_eq hpair hw03 eh2'4_w0' eh2'4_w3' eh23_w0.symm eh23_w3.symm
      have h2'0_c0 : h2' 0 = c 0 := by
        rw [h2'0, hc' 5, show (5 : Fin 6) + 1 = 0 by decide]
      have h2'1_c1 : h2' 1 = c 1 := by
        rw [h2'1, hc' 0, show (0 : Fin 6) + 1 = 1 by decide]
      have h2'5_w0 : h2' 5 = w 0 := by
        rw [h2'5]; change w ((5 : Fin 6) + 1) = w 0; rw [show (5 : Fin 6) + 1 = 0 by decide]
      obtain ⟨h2a, hh2a, hr2a⟩ := copy6_rotate h2 1
      obtain ⟨h2'r, hh2'r, hr2'r⟩ := copy6_rev h2'
      obtain ⟨wh2a, hwhd, hwhs, hwhi, hwhe⟩ := hcollar_indep h2a
      have ha0 : h2a 0 = h2'r 0 := by
        rw [hh2a 0, hh2'r 0, show (0 : Fin 6) + 1 = 1 by decide, show -(0 : Fin 6) = 0 by decide, h21, h2'0_c0]
      have ha1 : h2a 1 = h2'r 1 := by
        rw [hh2a 1, hh2'r 1, show (1 : Fin 6) + 1 = 2 by decide, show -(1 : Fin 6) = 5 by decide, h22, h2'5_w0]
      have ha2 : h2a 2 = h2'r 2 := by
        rw [hh2a 2, hh2'r 2, show (2 : Fin 6) + 1 = 3 by decide, show -(2 : Fin 6) = 4 by decide, heq_u]
      have hr := no_shared_path2 hdeg h2a h2'r wh2a hwhd hwhs hwhi hwhe ha0 ha1 ha2
      rw [hr2a, hr2'r] at hr
      have hc1_mem : c 1 ∈ Set.range h2 := by rw [hr]; exact ⟨1, h2'1_c1⟩
      obtain ⟨j, hj⟩ := hc1_mem
      have h3_nc : h2 3 ≠ c 1 := by
        intro h
        have hnb := collar_nbr_cases hdeg c w hdisj hspoke 1 (w 0) (h ▸ eh23_w0)
        rcases hnb with h' | h' | h'
        · exact hdisj _ _ h'.symm
        · exact hdisj _ _ h'.symm
        · exact absurd (w.injective h') (by decide)
      have h4_nc : h2 4 ≠ c 1 := by
        intro h
        have e54 : G.Adj (w 5) (h2 4) := h25 ▸ (copy6_adj h2 4).symm
        have hnb := collar_nbr_cases hdeg c w hdisj hspoke 1 (w 5) (h ▸ e54.symm)
        rcases hnb with h' | h' | h'
        · exact hdisj _ _ h'.symm
        · exact hdisj _ _ h'.symm
        · exact absurd (w.injective h') (by decide)
      fin_cases j
      · exact absurd (c.injective (hj.symm.trans h20)) (by decide)
      · exact absurd (c.injective (hj.symm.trans h21)) (by decide)
      · exact hdisj 1 0 (hj.symm.trans h22)
      · exact h3_nc hj
      · exact h4_nc hj
      · exact hdisj 1 5 (hj.symm.trans h25)

/- Branch 1 (`H1`, disjoint hexagons) structural lemmas -/

private lemma parallel_spokes_23_only {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc5 : ¬ cycleGraph 5 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (huniq : ∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2)
    (a1 a2 : (cycleGraph 6).Copy G) (hne : Set.range a1 ≠ Set.range a2)
    (e0 : G.Adj (a1 0) (a2 0))
    (di dj : Fin 6) (ed : G.Adj (a1 di) (a2 dj)) :
    (di = 0 ∧ dj = 0) ∨
    ((di = 2 ∨ di = 4) ∧ dj = 3) ∨
    (di = 3 ∧ (dj = 2 ∨ dj = 4)) := by
  have hdisj : ∀ x y : Fin 6, a1 x ≠ a2 y := fun x y h => hne (huniq a1 a2 ⟨x, y, h⟩)
  have hai1 : ∀ x y : Fin 6, x ≠ y → a1 x ≠ a1 y := fun x y h heq => h (a1.injective heq)
  have hai2 : ∀ x y : Fin 6, x ≠ y → a2 x ≠ a2 y := fun x y h heq => h (a2.injective heq)
  have no_mixed_c6 : ∀ (v0 v1 v2 v3 v4 v5 : V),
      G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v4 → G.Adj v4 v5 → G.Adj v5 v0 →
      ([v0, v1, v2, v3, v4, v5] : List V).Nodup →
      v0 = a1 0 → v1 = a2 0 → False := by
    intro v0 v1 v2 v3 v4 v5 e01 e12 e23 e34 e45 e50 hnd hv0 hv1
    obtain ⟨cm, hm0, hm1, _, _, _, _⟩ := copy6_of_six v0 v1 v2 v3 v4 v5 e01 e12 e23 e34 e45 e50 hnd
    have h1 := huniq a1 cm ⟨0, 0, hv0.symm.trans hm0.symm⟩
    have h2 := huniq cm a2 ⟨1, 0, hm1.trans hv1⟩
    exact hne (h1.trans h2)
  -- Unique external neighbor of a1 0 is a2 0, and of a2 0 is a1 0
  have ha1_0_ext : ∀ j : Fin 6, G.Adj (a1 0) (a2 j) → j = 0 := by
    intro j hj
    have hall := cubic_three_nbrs hdeg (copy6_adj a1 0) (copy6_adj_prev a1 0) e0
      (hai1 1 5 (by decide)) (hdisj 1 0) (hdisj 5 0)
    rcases hall (a2 j) hj with h | h | h
    · exact (hdisj _ j h.symm).elim
    · exact (hdisj _ j h.symm).elim
    · exact a2.injective h
  have ha2_0_ext : ∀ i : Fin 6, G.Adj (a1 i) (a2 0) → i = 0 := by
    intro i hi
    have hall := cubic_three_nbrs hdeg (copy6_adj a2 0) (copy6_adj_prev a2 0) e0.symm
      (hai2 1 5 (by decide)) (hdisj 0 1).symm (hdisj 0 5).symm
    rcases hall (a1 i) hi.symm with h | h | h
    · exact (hdisj i _ h).elim
    · exact (hdisj i _ h).elim
    · exact a1.injective h
  fin_cases di <;> fin_cases dj
  · exact Or.inl ⟨rfl, rfl⟩
  · exact absurd (ha1_0_ext 1 ed) (by decide)
  · exact absurd (ha1_0_ext 2 ed) (by decide)
  · exact absurd (ha1_0_ext 3 ed) (by decide)
  · exact absurd (ha1_0_ext 4 ed) (by decide)
  · exact absurd (ha1_0_ext 5 ed) (by decide)
  · exact absurd (ha2_0_ext 1 ed) (by decide)
  · exact (hc4 (copy4_of_four e0 (copy6_adj a2 0) ed.symm (copy6_adj a1 0).symm
      (hdisj 0 1) (hdisj 1 0).symm)).elim
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 1) (a2 2) (a1 1)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) ed.symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 1 (by decide), hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 1 2 (by decide)]))).elim
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 1) (a2 2) (a2 3) (a1 1)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) (copy6_adj a2 2) ed.symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 1 (by decide), hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 0 3 (by decide),
            hai2 1 2 (by decide), hai2 1 3 (by decide), hai2 2 3 (by decide)]) rfl rfl).elim
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 5) (a2 4) (a1 1)
      e0 (copy6_adj_prev a2 0) (copy6_adj_prev a2 5) ed.symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 1 (by decide), hai2 0 5 (by decide), hai2 0 4 (by decide), hai2 5 4 (by decide)]))).elim
  · exact (hc4 (copy4_of_four e0 (copy6_adj_prev a2 0) ed.symm (copy6_adj a1 0).symm
      (hdisj 0 5) (hdisj 1 0).symm)).elim
  · exact absurd (ha2_0_ext 2 ed) (by decide)
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 1) (a1 2) (a1 1)
      e0 (copy6_adj a2 0) ed.symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 2 (by decide), hai1 0 1 (by decide), hai1 2 1 (by decide), hai2 0 1 (by decide)]))).elim
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 1) (a2 2) (a1 2) (a1 1)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) ed.symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 2 (by decide), hai1 0 1 (by decide), hai1 2 1 (by decide),
            hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 1 2 (by decide)]) rfl rfl).elim
  · exact Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩)
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 5) (a2 4) (a1 2) (a1 1)
      e0 (copy6_adj_prev a2 0) (copy6_adj_prev a2 5) ed.symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 2 (by decide), hai1 0 1 (by decide), hai1 2 1 (by decide),
            hai2 0 5 (by decide), hai2 0 4 (by decide), hai2 5 4 (by decide)]) rfl rfl).elim
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 5) (a1 2) (a1 1)
      e0 (copy6_adj_prev a2 0) ed.symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 2 (by decide), hai1 0 1 (by decide), hai1 2 1 (by decide), hai2 0 5 (by decide)]))).elim
  · exact absurd (ha2_0_ext 3 ed) (by decide)
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 1) (a1 3) (a1 2) (a1 1)
      e0 (copy6_adj a2 0) ed.symm (copy6_adj a1 2).symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 3 (by decide), hai1 0 2 (by decide), hai1 0 1 (by decide),
            hai1 3 2 (by decide), hai1 3 1 (by decide), hai1 2 1 (by decide), hai2 0 1 (by decide)]) rfl rfl).elim
  · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
  · exact (hc8 (copy8_of_eight (a1 0) (a2 0) (a2 1) (a2 2) (a2 3) (a1 3) (a1 2) (a1 1)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) (copy6_adj a2 2) ed.symm
      (copy6_adj a1 2).symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 3 (by decide), hai1 0 2 (by decide), hai1 0 1 (by decide),
            hai1 3 2 (by decide), hai1 3 1 (by decide), hai1 2 1 (by decide),
            hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 0 3 (by decide),
            hai2 1 2 (by decide), hai2 1 3 (by decide), hai2 2 3 (by decide)]))).elim
  · exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 5) (a1 3) (a1 2) (a1 1)
      e0 (copy6_adj_prev a2 0) ed.symm (copy6_adj a1 2).symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 3 (by decide), hai1 0 2 (by decide), hai1 0 1 (by decide),
            hai1 3 2 (by decide), hai1 3 1 (by decide), hai1 2 1 (by decide), hai2 0 5 (by decide)]) rfl rfl).elim
  · exact absurd (ha2_0_ext 4 ed) (by decide)
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 1) (a1 4) (a1 5)
      e0 (copy6_adj a2 0) ed.symm (copy6_adj a1 4) (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 4 (by decide), hai1 0 5 (by decide), hai1 4 5 (by decide), hai2 0 1 (by decide)]))).elim
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 1) (a2 2) (a1 4) (a1 5)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) ed.symm (copy6_adj a1 4) (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 4 (by decide), hai1 0 5 (by decide), hai1 4 5 (by decide),
            hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 1 2 (by decide)]) rfl rfl).elim
  · exact Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩)
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 5) (a2 4) (a1 4) (a1 5)
      e0 (copy6_adj_prev a2 0) (copy6_adj_prev a2 5) ed.symm (copy6_adj a1 4) (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 4 (by decide), hai1 0 5 (by decide), hai1 4 5 (by decide),
            hai2 0 5 (by decide), hai2 0 4 (by decide), hai2 5 4 (by decide)]) rfl rfl).elim
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 5) (a1 4) (a1 5)
      e0 (copy6_adj_prev a2 0) ed.symm (copy6_adj a1 4) (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 4 (by decide), hai1 0 5 (by decide), hai1 4 5 (by decide), hai2 0 5 (by decide)]))).elim
  · exact absurd (ha2_0_ext 5 ed) (by decide)
  · exact (hc4 (copy4_of_four e0 (copy6_adj a2 0) ed.symm (copy6_adj a1 5)
      (hdisj 0 1) (hdisj 5 0).symm)).elim
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 1) (a2 2) (a1 5)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) ed.symm (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 5 (by decide), hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 1 2 (by decide)]))).elim
  · exact (no_mixed_c6 (a1 0) (a2 0) (a2 1) (a2 2) (a2 3) (a1 5)
      e0 (copy6_adj a2 0) (copy6_adj a2 1) (copy6_adj a2 2) ed.symm (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 5 (by decide), hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 0 3 (by decide),
            hai2 1 2 (by decide), hai2 1 3 (by decide), hai2 2 3 (by decide)]) rfl rfl).elim
  · exact (hc5 (copy5_of_five (a1 0) (a2 0) (a2 5) (a2 4) (a1 5)
      e0 (copy6_adj_prev a2 0) (copy6_adj_prev a2 5) ed.symm (copy6_adj a1 5)
      (by simp [hdisj, fun x y => (hdisj x y).symm,
            hai1 0 5 (by decide), hai2 0 5 (by decide), hai2 0 4 (by decide), hai2 5 4 (by decide)]))).elim
  · exact (hc4 (copy4_of_four e0 (copy6_adj_prev a2 0) ed.symm (copy6_adj a1 5)
      (hdisj 0 5) (hdisj 5 0).symm)).elim

private lemma disjoint_hex_at_most_two_spokes {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc5 : ¬ cycleGraph 5 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (huniq : ∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2)
    (a1 a2 : (cycleGraph 6).Copy G) (hne : Set.range a1 ≠ Set.range a2)
    (e0 : G.Adj (a1 0) (a2 0))
    (i1 j1 i2 j2 : Fin 6) (e1 : G.Adj (a1 i1) (a2 j1)) (e2 : G.Adj (a1 i2) (a2 j2))
    (hi1 : i1 ≠ 0) (hi2 : i2 ≠ 0) : i1 = i2 := by
  by_contra h12
  have h1 := parallel_spokes_23_only hdeg hc4 hc5 hc8 huniq a1 a2 hne e0 i1 j1 e1
  have h2 := parallel_spokes_23_only hdeg hc4 hc5 hc8 huniq a1 a2 hne e0 i2 j2 e2
  obtain ⟨b1, hb1, hrb1⟩ := copy6_rotate a1 i1
  obtain ⟨b2, hb2, hrb2⟩ := copy6_rotate a2 j1
  have hne' : Set.range b1 ≠ Set.range b2 := by rwa [hrb1, hrb2]
  have eb0 : G.Adj (b1 0) (b2 0) := by rw [hb1 0, hb2 0, fin6_zero_add, fin6_zero_add]; exact e1
  have ebd : G.Adj (b1 (i2 - i1)) (b2 (j2 - j1)) := by
    rw [hb1 (i2 - i1), hb2 (j2 - j1), fin6_sub_add, fin6_sub_add]; exact e2
  have hd := parallel_spokes_23_only hdeg hc4 hc5 hc8 huniq b1 b2 hne' eb0 (i2 - i1) (j2 - j1) ebd
  rcases h1 with ⟨rfl, _⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact hi1 rfl
  · rcases h2 with ⟨rfl, _⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact hi2 rfl
    · exact h12 rfl
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
  · rcases h2 with ⟨rfl, _⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact hi2 rfl
    · exact absurd hd (by decide)
    · exact h12 rfl
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
  · rcases h2 with ⟨rfl, _⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact hi2 rfl
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · exact h12 rfl
    · exact h12 rfl
  · rcases h2 with ⟨rfl, _⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact hi2 rfl
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · exact h12 rfl
    · exact h12 rfl

private lemma same_hex_dist2_index {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧ (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3))
    (c d : (cycleGraph 6).Copy G) (hr : Set.range d = Set.range c) (h0 : d 0 = c 0) :
    (d 2 = c 2 ∨ d 2 = c 4) ∧ (d 4 = c 2 ∨ d 4 = c 4) := by
  obtain ⟨w, hdisj, hspoke, _, _⟩ := hcollar c
  have hd_in : ∀ k : Fin 6, ∃ j : Fin 6, d k = c j := fun k => by
    have : d k ∈ Set.range c := by rw [← hr]; exact ⟨k, rfl⟩
    obtain ⟨j, hj⟩ := this; exact ⟨j, hj.symm⟩
  have hstep : ∀ k j : Fin 6, d k = c j → d (k + 1) = c (j + 1) ∨ d (k + 1) = c (j + 5) := by
    intro k j hkj
    have hnb := collar_nbr_cases hdeg c w hdisj hspoke j (d (k + 1)) (hkj ▸ copy6_adj d k)
    rcases hnb with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨m, hm⟩ := hd_in (k + 1)
      exact (hdisj m j (hm.symm.trans h)).elim
  have hd1 : d 1 = c 1 ∨ d 1 = c 5 := by
    simpa using hstep 0 0 h0
  have hstep_prev : ∀ k j : Fin 6, d k = c j → d (k + 5) = c (j + 1) ∨ d (k + 5) = c (j + 5) := by
    intro k j hkj
    have hnb := collar_nbr_cases hdeg c w hdisj hspoke j (d (k + 5)) (hkj ▸ copy6_adj_prev d k)
    rcases hnb with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨m, hm⟩ := hd_in (k + 5)
      exact (hdisj m j (hm.symm.trans h)).elim
  have hd5 : d 5 = c 1 ∨ d 5 = c 5 := by
    simpa using hstep_prev 0 0 h0
  constructor
  · rcases hd1 with h1 | h1
    · rcases hstep 1 1 h1 with h2 | h2
      · exact Or.inl (by simpa using h2)
      · have : d 2 = d 0 := by simpa [h0] using h2
        exact absurd (d.injective this) (by decide)
    · rcases hstep 1 5 h1 with h2 | h2
      · have : d 2 = d 0 := by simpa [h0] using h2
        exact absurd (d.injective this) (by decide)
      · exact Or.inr (by simpa using h2)
  · rcases hd5 with h5 | h5
    · rcases hstep_prev 5 1 h5 with h4 | h4
      · exact Or.inl (by simpa using h4)
      · have : d 4 = d 0 := by simpa [h0] using h4
        exact absurd (d.injective this) (by decide)
    · rcases hstep_prev 5 5 h5 with h4 | h4
      · have : d 4 = d 0 := by simpa [h0] using h4
        exact absurd (d.injective this) (by decide)
      · exact Or.inr (by simpa using h4)

private lemma disjoint_hex_no_parallel_spokes {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc5 : ¬ cycleGraph 5 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (huniq : ∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧ (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3))
    (c1 c2 : (cycleGraph 6).Copy G) (hne : Set.range c1 ≠ Set.range c2)
    (i1 i2 j1 j2 : Fin 6) (e1 : G.Adj (c1 i1) (c2 j1)) (e2 : G.Adj (c1 i2) (c2 j2)) :
    i1 = i2 ∧ j1 = j2 := by
  obtain ⟨a1, ha1, hra1⟩ := copy6_rotate c1 i1
  obtain ⟨a2, ha2, hra2⟩ := copy6_rotate c2 j1
  have hne' : Set.range a1 ≠ Set.range a2 := by rwa [hra1, hra2]
  have e0 : G.Adj (a1 0) (a2 0) := by
    rw [ha1 0, ha2 0, fin6_zero_add, fin6_zero_add]; exact e1
  have ed0 : G.Adj (a1 (i2 - i1)) (a2 (j2 - j1)) := by
    rw [ha1 (i2 - i1), ha2 (j2 - j1), fin6_sub_add, fin6_sub_add]; exact e2
  have kill_23 : ∀ (b1 b2 : (cycleGraph 6).Copy G), Set.range b1 ≠ Set.range b2 →
      G.Adj (b1 0) (b2 0) → (G.Adj (b1 2) (b2 3) ∨ G.Adj (b1 4) (b2 3)) → False := by
    intro b1 b2 hneb eb0 h23
    obtain ⟨g, hg⟩ := hvt (b1 0) (b2 0)
    let d1 : (cycleGraph 6).Copy G := g.toCopy.comp b1
    let d2 : (cycleGraph 6).Copy G := g.toCopy.comp b2
    have hd10 : d1 0 = b2 0 := hg
    have hrd1 : Set.range d1 = Set.range b2 := huniq d1 b2 ⟨0, 0, hd10⟩
    have hd2_disj : ∀ k : Fin 6, d2 0 ≠ b2 k := by
      intro k hk
      have hne_d : Set.range d1 ≠ Set.range d2 := by
        intro hr
        apply hneb
        ext x
        have hx : g x ∈ Set.range d1 ↔ g x ∈ Set.range d2 := by rw [hr]
        simp only [d1, d2, Set.mem_range] at hx ⊢
        constructor
        · rintro ⟨i, hi⟩
          obtain ⟨j, hj⟩ := hx.mp ⟨i, by simpa using congrArg g hi⟩
          exact ⟨j, g.injective (by simpa using hj)⟩
        · rintro ⟨j, hj⟩
          obtain ⟨i, hi⟩ := hx.mpr ⟨j, by simpa using congrArg g hj⟩
          exact ⟨i, g.injective (by simpa using hi)⟩
      exact hne_d (huniq d1 d2 ⟨0, 0, by
        have := huniq b2 d2 ⟨k, 0, hk.symm⟩
        rw [← hrd1] at this
        exact (hne_d this).elim⟩)
    -- Simpler: d2 0 is adjacent to d1 0 = b2 0 and outside Set.range b2, so d2 0 = b1 0!
    have ed12_0 : G.Adj (b2 0) (d2 0) := by
      rw [← hd10]; exact g.map_rel_iff.mpr eb0
    have hallb2 := cubic_three_nbrs hdeg (copy6_adj b2 0) (copy6_adj_prev b2 0) eb0.symm
      (fun h => absurd (b2.injective h) (by decide))
      (fun h => hneb (huniq b1 b2 ⟨0, 1, h.symm⟩))
      (fun h => hneb (huniq b1 b2 ⟨0, 5, h.symm⟩))
    have hd20 : d2 0 = b1 0 := by
      rcases hallb2 (d2 0) ed12_0 with h | h | h
      · exact (hd2_disj 1 h).elim
      · exact (hd2_disj 5 h).elim
      · exact h
    have hrd2 : Set.range d2 = Set.range b1 := huniq d2 b1 ⟨0, 0, hd20⟩
    have hdist2 := same_hex_dist2_index hdeg hcollar b2 d1 hrd1 hd10
    have hd23_in : ∃ l : Fin 6, d2 3 = b1 l := by
      have : d2 3 ∈ Set.range b1 := by rw [← hrd2]; exact ⟨3, rfl⟩
      obtain ⟨l, hl⟩ := this; exact ⟨l, hl.symm⟩
    obtain ⟨l, hl⟩ := hd23_in
    -- Obtain a spoke from b2 k (k ∈ {2, 4}) to b1 l
    have hsp_k : ∃ k : Fin 6, (k = 2 ∨ k = 4) ∧ G.Adj (b2 k) (b1 l) := by
      rcases h23 with e23 | e43
      · have eg : G.Adj (d1 2) (d2 3) := g.map_rel_iff.mpr e23
        rw [hl] at eg
        rcases hdist2.1 with h | h
        · exact ⟨2, Or.inl rfl, h ▸ eg⟩
        · exact ⟨4, Or.inr rfl, h ▸ eg⟩
      · have eg : G.Adj (d1 4) (d2 3) := g.map_rel_iff.mpr e43
        rw [hl] at eg
        rcases hdist2.2 with h | h
        · exact ⟨2, Or.inl rfl, h ▸ eg⟩
        · exact ⟨4, Or.inr rfl, h ▸ eg⟩
    obtain ⟨k, hk24, ek⟩ := hsp_k
    have h3_spoke : ∃ m : Fin 6, G.Adj (b2 3) (b1 m) := by
      rcases h23 with e23 | e43
      · exact ⟨2, e23.symm⟩
      · exact ⟨4, e43.symm⟩
    obtain ⟨m, em⟩ := h3_spoke
    have hkeq3 : k = 3 :=
      disjoint_hex_at_most_two_spokes hdeg hc4 hc5 hc8 huniq b2 b1 hneb.symm eb0.symm
        k l 3 m ek em (by rcases hk24 with rfl | rfl <;> decide) (by decide)
    rcases hk24 with rfl | rfl <;> exact absurd hkeq3 (by decide)
  rcases parallel_spokes_23_only hdeg hc4 hc5 hc8 huniq a1 a2 hne' e0 (i2 - i1) (j2 - j1) ed0 with
    ⟨hi, hj⟩ | ⟨h24, hj3⟩ | ⟨hi3, h24⟩
  · exact ⟨(sub_eq_zero.mp hi).symm, (sub_eq_zero.mp hj).symm⟩
  · exfalso
    apply kill_23 a1 a2 hne' e0
    rw [hj3] at ed0
    rcases h24 with h2 | h4
    · rw [h2] at ed0; exact Or.inl ed0
    · rw [h4] at ed0; exact Or.inr ed0
  · exfalso
    apply kill_23 a2 a1 hne'.symm e0.symm
    rw [hi3] at ed0
    rcases h24 with h2 | h4
    · rw [h2] at ed0; exact Or.inl ed0.symm
    · rw [h4] at ed0; exact Or.inr ed0.symm

private lemma card_dvd_six_of_unique_hex {V : Type} [Fintype V] {G : SimpleGraph V}
    (hcov6 : ∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v)
    (huniq : ∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2) :
    6 ∣ Fintype.card V := by
  let blk : V → Finset V := fun v => Finset.univ.image (hcov6 v).choose
  have hmem_self : ∀ v : V, v ∈ blk v := fun v =>
    Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, (hcov6 v).choose_spec⟩
  have hblk_card : ∀ v : V, (blk v).card = 6 := fun v => by
    dsimp only [blk]
    have hinj : Function.Injective (fun i : Fin 6 => (hcov6 v).choose i) :=
      fun a b h => (hcov6 v).choose.injective h
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hblk_eq : ∀ u v : V, u ∈ blk v → blk u = blk v := by
    intro u v huv
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp huv
    have hr := huniq (hcov6 u).choose (hcov6 v).choose ⟨0, j, (hcov6 u).choose_spec.trans hj.symm⟩
    ext x
    simp only [blk, Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.mp hr x
  let parts : Finset (Finset V) := Finset.univ.image blk
  have hdisj : (parts : Set (Finset V)).PairwiseDisjoint id := by
    intro s hs t ht hst
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
    refine Finset.disjoint_left.mpr fun x hxu hxv => hst ?_
    exact (hblk_eq x u hxu).symm.trans (hblk_eq x v hxv)
  have hbiUnion : parts.biUnion id = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨blk v, Finset.mem_image_of_mem blk (Finset.mem_univ v), hmem_self v⟩
  have hcard : Fintype.card V = 6 * parts.card := by
    calc Fintype.card V = (Finset.univ : Finset V).card := rfl
      _ = (parts.biUnion id).card := by rw [hbiUnion]
      _ = ∑ s ∈ parts, s.card := Finset.card_biUnion hdisj
      _ = ∑ _s ∈ parts, 6 := by
        refine Finset.sum_congr rfl fun s hs => ?_
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
        exact hblk_card v
      _ = 6 * parts.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨parts.card, hcard⟩

private lemma card_ge_42_of_unique_hex {V : Type} [Fintype V] {G : SimpleGraph V}
    (hc6 : cycleGraph 6 ⊑ G)
    (hcov6 : ∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v)
    (huniq : ∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧ (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3))
    (hnopar : ∀ c1 c2 : (cycleGraph 6).Copy G, Set.range c1 ≠ Set.range c2 →
      ∀ i1 i2 j1 j2 : Fin 6, G.Adj (c1 i1) (c2 j1) → G.Adj (c1 i2) (c2 j2) →
        i1 = i2 ∧ j1 = j2) :
    42 ≤ Fintype.card V := by
  obtain ⟨c0⟩ := id hc6
  obtain ⟨w, hdisj, hspoke, _, _⟩ := hcollar c0
  let hex : Option (Fin 6) → (cycleGraph 6).Copy G
    | none => c0
    | some i => (hcov6 (w i)).choose
  let sets : Option (Fin 6) → Finset V := fun t => Finset.univ.image (hex t)
  have hcard6 : ∀ t : Option (Fin 6), (sets t).card = 6 := fun t => by
    dsimp only [sets]
    have hinj : Function.Injective (fun i : Fin 6 => (hex t) i) :=
      fun a b h => (hex t).injective h
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hrange_ne : ∀ t1 t2 : Option (Fin 6), t1 ≠ t2 → Set.range (hex t1) ≠ Set.range (hex t2) := by
    intro t1 t2 hne hreq
    cases t1 with
    | none =>
      cases t2 with
      | none => exact hne rfl
      | some j =>
        have hwj : w j ∈ Set.range c0 := by
          rw [show c0 = hex none from rfl, hreq]
          exact ⟨0, (hcov6 (w j)).choose_spec⟩
        obtain ⟨k, hk⟩ := hwj
        exact hdisj k j hk
    | some i =>
      cases t2 with
      | none =>
        have hwi : w i ∈ Set.range c0 := by
          rw [show c0 = hex none from rfl, ← hreq]
          exact ⟨0, (hcov6 (w i)).choose_spec⟩
        obtain ⟨k, hk⟩ := hwi
        exact hdisj k i hk
      | some j =>
        have hij : i ≠ j := fun h => hne (congrArg some h)
        have hne_c0 : Set.range c0 ≠ Set.range (hex (some i)) := by
          intro hr
          have hwi : w i ∈ Set.range c0 := by rw [hr]; exact ⟨0, (hcov6 (w i)).choose_spec⟩
          obtain ⟨k, hk⟩ := hwi
          exact hdisj k i hk
        have hwj_mem : w j ∈ Set.range (hex (some i)) := by
          rw [hreq]; exact ⟨0, (hcov6 (w j)).choose_spec⟩
        obtain ⟨k, hk⟩ := hwj_mem
        have e_i : G.Adj (c0 i) (hex (some i) 0) := by
          change G.Adj (c0 i) ((hcov6 (w i)).choose 0)
          rw [(hcov6 (w i)).choose_spec]
          exact hspoke i
        have e_j : G.Adj (c0 j) (hex (some i) k) := by
          rw [hk]; exact hspoke j
        exact hij (hnopar c0 (hex (some i)) hne_c0 i j 0 k e_i e_j).1
  have hpw : ((Finset.univ : Finset (Option (Fin 6))) : Set (Option (Fin 6))).PairwiseDisjoint sets := by
    intro t1 _ t2 _ hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hx2
    exact hrange_ne t1 t2 hne (huniq (hex t1) (hex t2) ⟨a, b, hb.symm⟩)
  have hle : (Finset.univ.biUnion sets).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  rw [Finset.card_biUnion hpw] at hle
  have hsum : ∑ t : Option (Fin 6), (sets t).card = 42 := by
    calc ∑ t : Option (Fin 6), (sets t).card = ∑ _t : Option (Fin 6), 6 :=
          Finset.sum_congr rfl fun t _ => hcard6 t
      _ = 7 * 6 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, card_opt_fin6]
      _ = 42 := by norm_num
  omega

/- Branch 2 (`H2`, heavy-edge matching) structural lemmas -/

private lemma card_dvd_six_of_heavy_matching {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (heven : Even (Fintype.card V))
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧ (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3))
    (hnoshare : ∀ c1 c2 : (cycleGraph 6).Copy G,
      c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 → Set.range c1 = Set.range c2)
    (μ : V → V)
    (hμ_adj : ∀ v, G.Adj v (μ v))
    (hμ_inv : ∀ v, μ (μ v) = v)
    (hμ_heavy : ∀ v w : V, G.Adj v w → w ≠ μ v →
      ∃ c : (cycleGraph 6).Copy G, c 0 = μ v ∧ c 1 = v ∧ c 2 = w)
    (hμ_alt : ∀ c : (cycleGraph 6).Copy G,
      (∀ i : Fin 3, μ (c ⟨2 * i.val, by omega⟩) = c ⟨2 * i.val + 1, by omega⟩) ∨
      (∀ i : Fin 3, μ (c ⟨2 * i.val + 1, by omega⟩) = c ⟨(2 * i.val + 2) % 6, by omega⟩)) :
    6 ∣ Fintype.card V := by
  let HexSets : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V => ∃ c : (cycleGraph 6).Copy G, S = Finset.univ.image c
  have hS_card : ∀ S ∈ HexSets, S.card = 6 := by
    intro S hS
    obtain ⟨c, rfl⟩ := (Finset.mem_filter.mp hS).2
    have hinj : Function.Injective (fun i : Fin 6 => c i) := fun a b h => c.injective h
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hv_count : ∀ v : V, (HexSets.filter fun S => v ∈ S).card = 2 := by
    intro v
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hall⟩ := cubic_exists_three_nbrs hdeg v
    have hμv_cases := hall (μ v) (hμ_adj v)
    have hex_two : ∃ w1 w2 : V, G.Adj v w1 ∧ G.Adj v w2 ∧ w1 ≠ μ v ∧ w2 ≠ μ v ∧ w1 ≠ w2 ∧
        ∀ x : V, G.Adj v x → x = μ v ∨ x = w1 ∨ x = w2 := by
      rcases hμv_cases with h | h | h
      · exact ⟨b, c, hb, hc, h ▸ hab.symm, h ▸ hac.symm, hbc, fun x hx => h ▸ hall x hx⟩
      · exact ⟨a, c, ha, hc, h ▸ hab, h ▸ hbc.symm, hac, fun x hx => by
          rcases hall x hx with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr rfl)⟩
      · exact ⟨a, b, ha, hb, h ▸ hac, h ▸ hbc, hab, fun x hx => by
          rcases hall x hx with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl h.symm⟩
    obtain ⟨w1, w2, hw1, hw2, hw1μ, hw2μ, hw12, hallv⟩ := hex_two
    obtain ⟨c1, hc10, hc11, hc12⟩ := hμ_heavy v w1 hw1 hw1μ
    obtain ⟨c2, hc20, hc21, hc22⟩ := hμ_heavy v w2 hw2 hw2μ
    let S1 : Finset V := Finset.univ.image c1
    let S2 : Finset V := Finset.univ.image c2
    have hS1_ne_S2 : S1 ≠ S2 := by
      intro hEq
      obtain ⟨wc2, hwc2d, hwc2s, _, _⟩ := hcollar c2
      have hnb := collar_nbr_cases hdeg c2 wc2 hwc2d hwc2s 1 w1 (hc21 ▸ hw1)
      have hw1_eq : w1 = wc2 1 := by
        rcases hnb with h | h | h
        · exact absurd (h.trans hc22) hw12
        · have h15 : (1 : Fin 6) + 5 = 0 := by decide
          rw [h15, hc20] at h
          exact absurd h hw1μ
        · exact h
      have hw1_in : w1 ∈ S2 := by
        rw [← hEq]; exact Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, hc12⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hw1_in
      exact hwc2d j 1 (hj.trans hw1_eq)
    have hset_eq : (HexSets.filter fun S => v ∈ S) = {S1, S2} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, HexSets]
      constructor
      · rintro ⟨⟨h, rfl⟩, hvS⟩
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hvS
        have hμ_in : h (k + 5) = μ v ∨ h (k + 1) = μ v := by
          rcases hμ_alt h with h_even | h_odd
          · fin_cases k
            · right; rw [← hk]; exact (h_even 0).symm
            · left; rw [← hk]; have := congrArg μ (h_even 0); rw [hμ_inv] at this; exact this
            · right; rw [← hk]; exact (h_even 1).symm
            · left; rw [← hk]; have := congrArg μ (h_even 1); rw [hμ_inv] at this; exact this
            · right; rw [← hk]; exact (h_even 2).symm
            · left; rw [← hk]; have := congrArg μ (h_even 2); rw [hμ_inv] at this; exact this
          · fin_cases k
            · left; rw [← hk]; have := congrArg μ (h_odd 2); rw [hμ_inv] at this; exact this
            · right; rw [← hk]; exact (h_odd 0).symm
            · left; rw [← hk]; have := congrArg μ (h_odd 0); rw [hμ_inv] at this; exact this
            · right; rw [← hk]; exact (h_odd 1).symm
            · left; rw [← hk]; have := congrArg μ (h_odd 1); rw [hμ_inv] at this; exact this
            · right; rw [← hk]; exact (h_odd 2).symm
        have hk_ne : h (k + 5) ≠ h (k + 1) := fun heq => fin6_ne_add5_add1 k (h.injective heq)
        have halign : ∃ y : V, y ≠ μ v ∧ G.Adj v y ∧
            ∃ h' : (cycleGraph 6).Copy G, h' 0 = μ v ∧ h' 1 = v ∧ h' 2 = y ∧
              Set.range h' = Set.range h := by
          rcases hμ_in with hm | hm
          · obtain ⟨h', h'0, h'1, h'2, h'r⟩ :=
              copy6_align_at h (i := k) (x := μ v) (y := h (k + 1)) (Or.inl hm.symm) (Or.inr rfl)
                (hm ▸ hk_ne)
            exact ⟨h (k + 1), fun heq => hk_ne (hm.trans heq.symm), hk ▸ copy6_adj h k,
              h', h'0, h'1.trans hk, h'2, h'r⟩
          · obtain ⟨h', h'0, h'1, h'2, h'r⟩ :=
              copy6_align_at h (i := k) (x := μ v) (y := h (k + 5)) (Or.inr hm.symm) (Or.inl rfl)
                (hm ▸ hk_ne.symm)
            exact ⟨h (k + 5), fun heq => hk_ne (heq.trans hm.symm), hk ▸ copy6_adj_prev h k,
              h', h'0, h'1.trans hk, h'2, h'r⟩
        obtain ⟨y, hyμ, hvy, h', h'0, h'1, h'2, h'r⟩ := halign
        have hy_cases := hallv y hvy
        rcases hy_cases with rfl | rfl | rfl
        · exact absurd rfl hyμ
        · left
          have hreq := hnoshare h' c1 (h'0.trans hc10.symm) (h'1.trans hc11.symm) (h'2.trans hc12.symm)
          rw [h'r] at hreq
          ext z
          simp only [S1, Finset.mem_image, Finset.mem_univ, true_and]
          exact Set.ext_iff.mp hreq z
        · right
          have hreq := hnoshare h' c2 (h'0.trans hc20.symm) (h'1.trans hc21.symm) (h'2.trans hc22.symm)
          rw [h'r] at hreq
          ext z
          simp only [S2, Finset.mem_image, Finset.mem_univ, true_and]
          exact Set.ext_iff.mp hreq z
      · rintro (rfl | rfl)
        · exact ⟨⟨c1, rfl⟩, Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, hc11⟩⟩
        · exact ⟨⟨c2, rfl⟩, Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, hc21⟩⟩
    rw [hset_eq, Finset.card_pair hS1_ne_S2]
  have hdouble : ∑ S ∈ HexSets, S.card = ∑ v : V, (HexSets.filter fun S => v ∈ S).card := by
    calc ∑ S ∈ HexSets, S.card
        = ∑ S ∈ HexSets, ∑ v : V, if v ∈ S then 1 else 0 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          simp
      _ = ∑ v : V, ∑ S ∈ HexSets, if v ∈ S then 1 else 0 := Finset.sum_comm
      _ = ∑ v : V, (HexSets.filter fun S => v ∈ S).card := by
          refine Finset.sum_congr rfl fun v _ => ?_
          simp [Finset.sum_boole]
  have hlhs : ∑ S ∈ HexSets, S.card = 6 * HexSets.card := by
    calc ∑ S ∈ HexSets, S.card = ∑ _S ∈ HexSets, 6 := Finset.sum_congr rfl hS_card
      _ = 6 * HexSets.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hrhs : ∑ v : V, (HexSets.filter fun S => v ∈ S).card = 2 * Fintype.card V := by
    calc ∑ v : V, (HexSets.filter fun S => v ∈ S).card = ∑ _v : V, 2 :=
          Finset.sum_congr rfl fun v _ => hv_count v
      _ = 2 * Fintype.card V := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, mul_comm]
  have h3dvd : 3 ∣ Fintype.card V := ⟨HexSets.card, by omega⟩
  obtain ⟨m, hm⟩ := heven
  have h2dvd : 2 ∣ Fintype.card V := ⟨m, by omega⟩
  obtain ⟨a, ha⟩ := h3dvd
  obtain ⟨b, hb⟩ := h2dvd
  exact ⟨b - a, by omega⟩

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1.H2 := by
  intro h1 h2 V G _ _ hconn hnobr hdeg hvt hnbip htf hpair hc4 hc5 hc6 hc8 _hext8 hcov6 hcollar
    heven hge18 hpow h2p hinv
  by_cases hc16 : cycleGraph 16 ⊑ G
  · exact ⟨4, by norm_num, by simpa using hc16⟩
  have hcollar_indep : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3) := by
    intro c
    obtain ⟨w, hdisj, hspoke, hant, _, hext⟩ := hcollar c
    exact ⟨w, hdisj, hspoke, collar_indep hdeg hvt htf hc4 hc8 hinv c w hdisj hspoke hant, hext⟩
  have hnoshare : ∀ c1 c2 : (cycleGraph 6).Copy G,
      c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 → Set.range c1 = Set.range c2 := by
    intro c1 c2 h0 h1 h2
    obtain ⟨w, hd, hs, hi, he⟩ := hcollar_indep c1
    exact no_shared_path2 hdeg c1 c2 w hd hs hi he h0 h1 h2
  let HasHex (x v y : V) : Prop :=
    ∃ c : (cycleGraph 6).Copy G, c 0 = x ∧ c 1 = v ∧ c 2 = y
  have hHex_symm : ∀ {x v y : V}, HasHex x v y → HasHex y v x := by
    rintro x v y ⟨c, h0, h1, h2⟩
    obtain ⟨cr, hcr, _⟩ := copy6_rev c
    obtain ⟨c', hc', _⟩ := copy6_rotate cr 4
    refine ⟨c', ?_, ?_, ?_⟩
    · rw [hc' 0, hcr, show -((0 : Fin 6) + 4) = 2 by decide]; exact h2
    · rw [hc' 1, hcr, show -((1 : Fin 6) + 4) = 1 by decide]; exact h1
    · rw [hc' 2, hcr, show -((2 : Fin 6) + 4) = 0 by decide]; exact h0
  have hHex_iso : ∀ (g : G ≃g G) {x v y : V}, HasHex x v y → HasHex (g x) (g v) (g y) := by
    rintro g x v y ⟨c, h0, h1, h2⟩
    exact ⟨g.toCopy.comp c, by simp [h0], by simp [h1], by simp [h2]⟩
  obtain ⟨c_base⟩ := id hc6
  by_cases hall3 : ∀ v x y : V, G.Adj v x → G.Adj v y → x ≠ y → HasHex x v y
  · exact (hc16 (sixteen_cycle_of_all_pairs hdeg hpair hcollar_indep c_base hall3)).elim
  · by_cases htwo : ∃ v u w1 w2 : V,
        G.Adj v u ∧ G.Adj v w1 ∧ G.Adj v w2 ∧ u ≠ w1 ∧ u ≠ w2 ∧ w1 ≠ w2 ∧
        HasHex u v w1 ∧ HasHex u v w2
    · have h_not_all_at : ∀ v : V, ¬ (∀ x y : V, G.Adj v x → G.Adj v y → x ≠ y → HasHex x v y) := by
        intro v hv
        apply hall3
        intro u x y hux huy hxy
        obtain ⟨g, hgv⟩ := hvt v u
        have hgu : g.symm u = v := by rw [← hgv, g.symm_apply_apply]
        have h1 : G.Adj v (g.symm x) := by rw [← hgu]; exact g.symm.map_rel_iff.mpr hux
        have h2 : G.Adj v (g.symm y) := by rw [← hgu]; exact g.symm.map_rel_iff.mpr huy
        have hne : g.symm x ≠ g.symm y := fun h => hxy (g.symm.injective h)
        have hh := hHex_iso g (hv _ _ h1 h2 hne)
        simpa [hgv] using hh
      have hex_heavy : ∀ v : V, ∃! u : V,
          G.Adj v u ∧ ∀ w : V, G.Adj v w → w ≠ u → HasHex u v w := by
        intro v
        obtain ⟨v', u', w1', w2', hu', hw1', hw2', huw1', huw2', hw12', hH1', hH2'⟩ := htwo
        obtain ⟨g, hgv'⟩ := hvt v' v
        let u := g u'; let w1 := g w1'; let w2 := g w2'
        have hu : G.Adj v u := by simpa [hgv', u] using g.map_rel_iff.mpr hu'
        have hw1 : G.Adj v w1 := by simpa [hgv', w1] using g.map_rel_iff.mpr hw1'
        have hw2 : G.Adj v w2 := by simpa [hgv', w2] using g.map_rel_iff.mpr hw2'
        have huw1 : u ≠ w1 := fun h => huw1' (g.injective h)
        have huw2 : u ≠ w2 := fun h => huw2' (g.injective h)
        have hw12 : w1 ≠ w2 := fun h => hw12' (g.injective h)
        have hH1 : HasHex u v w1 := by simpa [hgv', u, w1] using hHex_iso g hH1'
        have hH2 : HasHex u v w2 := by simpa [hgv', u, w2] using hHex_iso g hH2'
        have hallv := cubic_three_nbrs hdeg hu hw1 hw2 huw1 huw2 hw12
        have hno12 : ¬ HasHex w1 v w2 := by
          intro hH12
          apply h_not_all_at v
          intro x y hx hy hxy
          rcases hallv x hx with rfl | rfl | rfl <;> rcases hallv y hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact hH1
          · exact hH2
          · exact hHex_symm hH1
          · exact absurd rfl hxy
          · exact hH12
          · exact hHex_symm hH2
          · exact hHex_symm hH12
          · exact absurd rfl hxy
        refine ⟨u, ⟨hu, fun w hw hwu => ?_⟩, ?_⟩
        · rcases hallv w hw with rfl | rfl | rfl
          · exact absurd rfl hwu
          · exact hH1
          · exact hH2
        · rintro u2 ⟨hu2, hfor⟩
          rcases hallv u2 hu2 with rfl | rfl | rfl
          · rfl
          · exact (hno12 (hfor w2 hw2 hw12.symm)).elim
          · exact (hno12 (hHex_symm (hfor w1 hw1 hw12))).elim
      let μ : V → V := fun v => (hex_heavy v).choose
      have hμ_spec : ∀ v : V, G.Adj v (μ v) ∧ ∀ w : V, G.Adj v w → w ≠ μ v → HasHex (μ v) v w :=
        fun v => (hex_heavy v).choose_spec.1
      have hμ_uniq : ∀ v u : V, (G.Adj v u ∧ ∀ w : V, G.Adj v w → w ≠ u → HasHex u v w) → u = μ v :=
        fun v u hu => (hex_heavy v).choose_spec.2 u hu
      have hμ_adj : ∀ v : V, G.Adj v (μ v) := fun v => (hμ_spec v).1
      have hμ_inv : ∀ v : V, μ (μ v) = v := by
        intro v
        have hspec := hμ_spec v
        obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hallv⟩ := cubic_exists_three_nbrs hdeg v
        have htwo_v : ∃ w1 w2 : V, G.Adj v w1 ∧ G.Adj v w2 ∧ w1 ≠ μ v ∧ w2 ≠ μ v ∧ w1 ≠ w2 := by
          rcases hallv (μ v) hspec.1 with h | h | h
          · exact ⟨b, c, hb, hc, h ▸ hab.symm, h ▸ hac.symm, hbc⟩
          · exact ⟨a, c, ha, hc, h ▸ hab, h ▸ hbc.symm, hac⟩
          · exact ⟨a, b, ha, hb, h ▸ hac, h ▸ hbc, hab⟩
        obtain ⟨w1, w2, hw1, hw2, hw1μ, hw2μ, hw12⟩ := htwo_v
        obtain ⟨c1, hc10, hc11, hc12⟩ := hspec.2 w1 hw1 hw1μ
        obtain ⟨c2, hc20, hc21, hc22⟩ := hspec.2 w2 hw2 hw2μ
        let z1 := c1 5; let z2 := c2 5
        have ez1 : G.Adj (μ v) z1 := hc10 ▸ copy6_adj_prev c1 0
        have ez2 : G.Adj (μ v) z2 := hc20 ▸ copy6_adj_prev c2 0
        have hz1v : z1 ≠ v := fun h => absurd (c1.injective (h.trans hc11.symm)) (by decide)
        have hz2v : z2 ≠ v := fun h => absurd (c2.injective (h.trans hc21.symm)) (by decide)
        have hz12 : z1 ≠ z2 := by
          intro heq
          obtain ⟨c1', hc10', hc11', hc12', hr1'⟩ := copy6_align_at c1 (i := 0) (x := z1) (y := v)
            (Or.inl rfl) (Or.inr hc11.symm) hz1v
          obtain ⟨c2', hc20', hc21', hc22', hr2'⟩ := copy6_align_at c2 (i := 0) (x := z1) (y := v)
            (Or.inl heq) (Or.inr hc21.symm) hz1v
          have hreq := hnoshare c1' c2' (hc10'.trans hc20'.symm)
            (by rw [hc11', hc21', hc10, hc20]) (hc12'.trans hc22'.symm)
          rw [hr1', hr2'] at hreq
          obtain ⟨wc2, hwc2d, hwc2s, _, _⟩ := hcollar_indep c2
          have hnb := collar_nbr_cases hdeg c2 wc2 hwc2d hwc2s 1 w1 (hc21 ▸ hw1)
          have hw1_eq : w1 = wc2 1 := by
            rcases hnb with h | h | h
            · exact absurd (h.trans hc22) hw12
            · have h15 : (1 : Fin 6) + 5 = 0 := by decide
              rw [h15, hc20] at h; exact absurd h hw1μ
            · exact h
          have hw1_in : w1 ∈ Set.range c2 := by rw [← hreq]; exact ⟨2, hc12⟩
          obtain ⟨j, hj⟩ := hw1_in
          exact hwc2d j 1 (hj.trans hw1_eq)
        have hallu := cubic_three_nbrs hdeg hspec.1.symm ez1 ez2 hz1v.symm hz2v.symm hz12
        have hH1u : HasHex v (μ v) z1 := by
          obtain ⟨c1', h0, h1, h2, _⟩ := copy6_align_at c1 (i := 0) (x := v) (y := z1)
            (Or.inr hc11.symm) (Or.inl rfl) hz1v.symm
          exact ⟨c1', h0, h1.trans hc10, h2⟩
        have hH2u : HasHex v (μ v) z2 := by
          obtain ⟨c2', h0, h1, h2, _⟩ := copy6_align_at c2 (i := 0) (x := v) (y := z2)
            (Or.inr hc21.symm) (Or.inl rfl) hz2v.symm
          exact ⟨c2', h0, h1.trans hc20, h2⟩
        have hv_heavy : G.Adj (μ v) v ∧ ∀ w : V, G.Adj (μ v) w → w ≠ v → HasHex v (μ v) w := by
          refine ⟨hspec.1.symm, fun w hw hwv => ?_⟩
          rcases hallu w hw with rfl | rfl | rfl
          · exact absurd rfl hwv
          · exact hH1u
          · exact hH2u
        exact (hμ_uniq (μ v) v hv_heavy).symm
      have hμ_eqv : ∀ g : G ≃g G, ∀ v : V, g (μ v) = μ (g v) := by
        intro g v
        apply hμ_uniq (g v) (g (μ v))
        refine ⟨g.map_rel_iff.mpr (hμ_adj v), fun w hw hne => ?_⟩
        have hpre : G.Adj v (g.symm w) := by simpa using g.symm.map_rel_iff.mpr hw
        have hne' : g.symm w ≠ μ v := fun h => hne (by simpa [h] using (g.apply_symm_apply w).symm)
        have hh := hHex_iso g ((hμ_spec v).2 (g.symm w) hpre hne')
        simpa using hh
      have hμ_on_hex : ∀ (c : (cycleGraph 6).Copy G) (i : Fin 6),
          μ (c i) = c (i + 5) ∨ μ (c i) = c (i + 1) := by
        intro c i
        by_contra hneither
        push Not at hneither
        obtain ⟨h5, h1⟩ := hneither
        have h15 : c (i + 1) ≠ c (i + 5) := fun h => fin6_ne_add1_add5 i (c.injective h)
        have halli := cubic_three_nbrs hdeg (hμ_adj (c i)) (copy6_adj c i) (copy6_adj_prev c i)
          h1 h5 h15
        have hH15 : HasHex (c (i + 1)) (c i) (c (i + 5)) := by
          obtain ⟨c', h0, h1', h2, _⟩ := copy6_align_at c (i := i) (x := c (i + 1)) (y := c (i + 5))
            (Or.inr rfl) (Or.inl rfl) h15
          exact ⟨c', h0, h1', h2⟩
        have hHμ1 := (hμ_spec (c i)).2 (c (i + 1)) (copy6_adj c i) (Ne.symm h1)
        have hHμ5 := (hμ_spec (c i)).2 (c (i + 5)) (copy6_adj_prev c i) (Ne.symm h5)
        apply h_not_all_at (c i)
        intro x y hx hy hxy
        rcases halli x hx with rfl | rfl | rfl <;> rcases halli y hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hHμ1
        · exact hHμ5
        · exact hHex_symm hHμ1
        · exact absurd rfl hxy
        · exact hH15
        · exact hHex_symm hHμ5
        · exact hHex_symm hH15
        · exact absurd rfl hxy
      have hμ_alt : ∀ c : (cycleGraph 6).Copy G,
          (∀ i : Fin 3, μ (c ⟨2 * i.val, by omega⟩) = c ⟨2 * i.val + 1, by omega⟩) ∨
          (∀ i : Fin 3, μ (c ⟨2 * i.val + 1, by omega⟩) = c ⟨(2 * i.val + 2) % 6, by omega⟩) := by
        intro c
        have hci : ∀ a b : Fin 6, a ≠ b → c a ≠ c b := fun a b h heq => h (c.injective heq)
        rcases hμ_on_hex c 0 with h05 | h01
        · right
          have h05' : μ (c 0) = c 5 := by simpa using h05
          have h50 : μ (c 5) = c 0 := by rw [← h05', hμ_inv]
          have h12 : μ (c 1) = c 2 := by
            rcases hμ_on_hex c 1 with h10 | h12
            · have h10' : μ (c 1) = c 0 := by simpa using h10
              have := congrArg μ (h10'.trans h50.symm)
              rw [hμ_inv, hμ_inv] at this
              exact (hci 1 5 (by decide) this).elim
            · simpa using h12
          have h34 : μ (c 3) = c 4 := by
            rcases hμ_on_hex c 3 with h32 | h34
            · have h32' : μ (c 3) = c 2 := by simpa using h32
              have := congrArg μ (h32'.trans h12.symm)
              rw [hμ_inv, hμ_inv] at this
              exact (hci 3 1 (by decide) this).elim
            · simpa using h34
          intro i; fin_cases i
          · exact h12
          · exact h34
          · exact h50
        · left
          have h01' : μ (c 0) = c 1 := by simpa using h01
          have h23 : μ (c 2) = c 3 := by
            rcases hμ_on_hex c 2 with h21 | h23
            · have h21' : μ (c 2) = c 1 := by simpa using h21
              have := congrArg μ (h21'.trans h01'.symm)
              rw [hμ_inv, hμ_inv] at this
              exact (hci 2 0 (by decide) this).elim
            · simpa using h23
          have h45 : μ (c 4) = c 5 := by
            rcases hμ_on_hex c 4 with h43 | h45
            · have h43' : μ (c 4) = c 3 := by simpa using h43
              have := congrArg μ (h43'.trans h23.symm)
              rw [hμ_inv, hμ_inv] at this
              exact (hci 4 2 (by decide) this).elim
            · simpa using h45
          intro i; fin_cases i
          · exact h01'
          · exact h23
          · exact h45
      have h6dvd : 6 ∣ Fintype.card V :=
        card_dvd_six_of_heavy_matching hdeg heven hcollar_indep hnoshare μ hμ_adj hμ_inv
          (fun v w hw hne => (hμ_spec v).2 w hw hne) hμ_alt
      exact h2 V G hconn hnobr hdeg hvt hnbip htf hpair hc4 hc5 hc6 hc8 hc16 hcov6 hnoshare
        hcollar_indep ⟨μ, hμ_adj, hμ_inv, hμ_eqv, hμ_alt⟩ h6dvd hge18 hpow h2p hinv
    · have huniq : ∀ c1 c2 : (cycleGraph 6).Copy G,
          (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2 := by
        rintro c1 c2 ⟨i, j, hij⟩
        let v := c1 i
        have hi1 : G.Adj v (c1 (i + 1)) := copy6_adj c1 i
        have hi5 : G.Adj v (c1 (i + 5)) := copy6_adj_prev c1 i
        have hi15 : c1 (i + 1) ≠ c1 (i + 5) := fun h => fin6_ne_add1_add5 i (c1.injective h)
        have hj1 : G.Adj v (c2 (j + 1)) := by dsimp [v]; rw [hij]; exact copy6_adj c2 j
        have hj5 : G.Adj v (c2 (j + 5)) := by dsimp [v]; rw [hij]; exact copy6_adj_prev c2 j
        have hj15 : c2 (j + 1) ≠ c2 (j + 5) := fun h => fin6_ne_add1_add5 j (c2.injective h)
        obtain ⟨z, ez, hz1, hz5, hallv⟩ := cubic_third_nbr hdeg hi1 hi5 hi15
        have hHi : HasHex (c1 (i + 1)) v (c1 (i + 5)) := by
          obtain ⟨c1', h0, h1', h2, _⟩ := copy6_align_at c1 (i := i) (x := c1 (i + 1)) (y := c1 (i + 5))
            (Or.inr rfl) (Or.inl rfl) hi15
          exact ⟨c1', h0, h1', h2⟩
        have hHj : HasHex (c2 (j + 1)) v (c2 (j + 5)) := by
          obtain ⟨c2', h0, h1', h2, _⟩ := copy6_align_at c2 (i := j) (x := c2 (j + 1)) (y := c2 (j + 5))
            (Or.inr rfl) (Or.inl rfl) hj15
          exact ⟨c2', h0, h1'.trans hij.symm, h2⟩
        have hz_no1 : ¬ HasHex (c1 (i + 1)) v z := fun h =>
          htwo ⟨v, c1 (i + 1), c1 (i + 5), z, hi1, hi5, ez, hi15, hz1.symm, hz5.symm, hHi, h⟩
        have hz_no5 : ¬ HasHex (c1 (i + 5)) v z := fun h =>
          htwo ⟨v, c1 (i + 5), c1 (i + 1), z, hi5, hi1, ez, hi15.symm, hz5.symm, hz1.symm,
            hHex_symm hHi, h⟩
        have hj1_or : c2 (j + 1) = c1 (i + 1) ∨ c2 (j + 1) = c1 (i + 5) := by
          rcases hallv (c2 (j + 1)) hj1 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · rcases hallv (c2 (j + 5)) hj5 with h' | h' | h'
            · exact (hz_no1 (hHex_symm (h ▸ h' ▸ hHj))).elim
            · exact (hz_no5 (hHex_symm (h ▸ h' ▸ hHj))).elim
            · exact (hj15 (h.trans h'.symm)).elim
        have hj5_or : c2 (j + 5) = c1 (i + 1) ∨ c2 (j + 5) = c1 (i + 5) := by
          rcases hallv (c2 (j + 5)) hj5 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · rcases hj1_or with h' | h'
            · exact (hz_no1 (h' ▸ h ▸ hHj)).elim
            · exact (hz_no5 (h' ▸ h ▸ hHj)).elim
        obtain ⟨c1', hc10', hc11', hc12', hr1'⟩ := copy6_align_at c1 (i := i)
          (x := c2 (j + 1)) (y := c2 (j + 5))
          hj1_or.symm hj5_or.symm hj15
        obtain ⟨c2', hc20', hc21', hc22', hr2'⟩ := copy6_align_at c2 (i := j)
          (x := c2 (j + 1)) (y := c2 (j + 5)) (Or.inr rfl) (Or.inl rfl) hj15
        have hreq := hnoshare c1' c2' (hc10'.trans hc20'.symm)
          (hc11'.trans (hij.trans hc21'.symm)) (hc12'.trans hc22'.symm)
        rwa [hr1', hr2'] at hreq
      have hnopar : ∀ c1 c2 : (cycleGraph 6).Copy G, Set.range c1 ≠ Set.range c2 →
          ∀ i1 i2 j1 j2 : Fin 6, G.Adj (c1 i1) (c2 j1) → G.Adj (c1 i2) (c2 j2) →
            i1 = i2 ∧ j1 = j2 :=
        fun c1 c2 hne i1 i2 j1 j2 e1 e2 =>
          disjoint_hex_no_parallel_spokes hdeg hvt hc4 hc5 hc8 huniq hcollar_indep c1 c2 hne i1 i2 j1 j2 e1 e2
      have h6dvd : 6 ∣ Fintype.card V := card_dvd_six_of_unique_hex hcov6 huniq
      have hge42 : 42 ≤ Fintype.card V :=
        card_ge_42_of_unique_hex hc6 hcov6 huniq hcollar_indep hnopar
      exact h1 V G hconn hnobr hdeg hvt hnbip htf hpair hc4 hc5 hc6 hc8 hc16 hcov6 huniq
        hcollar_indep hnopar h6dvd hge42 hpow h2p hinv

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H2_R1
