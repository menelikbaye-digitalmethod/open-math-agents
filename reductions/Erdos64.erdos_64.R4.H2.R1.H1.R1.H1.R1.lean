import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1
import Mathlib

/-!
# Hexagon-intersection dichotomy and honeycomb elimination (Erdős #64, girth-6 bipartite VT branch)

Reduction `Erdos64.erdos_64.R4.H2.R1.H1.R1.H1.R1` of step `H1` of
`Erdos64.erdos_64.R4.H2.R1.H1.R1` (connected bridgeless cubic vertex-transitive bipartite
girth-6 `{C4, C8}`-free graphs of even order `|V| ≥ 24`).

This reduction proves four unconditional structural theorems in Lean 4:
1. **No antipodal spoke chord / no `Theta(3,3,3)` (`no_antipodal_spoke_chord`)**:
   vertex-transitivity combined with `{C4, C8}`-freeness and bipartiteness forbids any `6`-cycle
   from having an antipodal spoke edge `G.Adj (w i) (w (i + 3))`. Hence every `6`-cycle collar
   `w : Fin 6 ↪ V` is an independent set (`∀ i j, ¬ G.Adj (w i) (w j)`).
2. **Unique `6`-cycle per `2`-edge path (`no_shared_path2`)**:
   no two distinct `6`-cycles share a `2`-edge path `x - v - y`. Consequently, at every vertex `v`,
   at most `3` pairs of incident edges lie on `6`-cycles.
3. **Complete elimination of the `c = 3` honeycomb case (`sixteen_cycle_of_all_pairs`)**:
   if every pair of distinct edges at a vertex lies on a `6`-cycle, then `G` contains an explicit
   simple `16`-cycle formed by a `4`-hexagon cluster around a base `6`-cycle.
4. **Dichotomy into disjoint hexagons (`H1`, `c = 1`) and heavy-edge matching (`H2`, `c = 2`)**:
   - In `H1`, `6`-cycles are pairwise vertex-disjoint, no two distinct `6`-cycles are joined by
     more than one spoke edge, `6 ∣ |V|`, and `42 ≤ |V|`.
   - In `H2`, the edges lying in two distinct `6`-cycles form a canonical `Aut(G)`-invariant
     perfect matching `μ`, every `6`-cycle alternates heavy and light edges, and `6 ∣ |V|`.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H1_R1

open SimpleGraph Finset Function

/-- Disjoint-hexagon branch (`c = 1`): connected bridgeless cubic vertex-transitive bipartite
`{C4, C8}`-free graphs covered by pairwise vertex-disjoint `6`-cycles, with independent `6`-spoke
collars, no parallel spoke edges between distinct `6`-cycles, `6 ∣ |V|`, and `42 ≤ |V|`. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    G.IsBipartite →
    (∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
    (¬ cycleGraph 4 ⊑ G) →
    cycleGraph 6 ⊑ G →
    (¬ cycleGraph 8 ⊑ G) →
    (∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v) →
    (∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2) →
    (∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j)) →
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

/-- Heavy-matching branch (`c = 2`): connected bridgeless cubic vertex-transitive bipartite
`{C4, C8}`-free graphs where every vertex lies on exactly two `6`-cycles sharing a unique heavy
edge, forming a canonical `Aut(G)`-invariant perfect matching `μ` with alternating `6`-cycles,
independent `6`-spoke collars, no shared `2`-edge paths between distinct `6`-cycles, and
`6 ∣ |V|`. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    G.IsBipartite →
    (∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
    (¬ cycleGraph 4 ⊑ G) →
    cycleGraph 6 ⊑ G →
    (¬ cycleGraph 8 ⊑ G) →
    (∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v) →
    (∀ c1 c2 : (cycleGraph 6).Copy G,
      c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 → Set.range c1 = Set.range c2) →
    (∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j)) →
    (∃ μ : V → V,
      (∀ v, G.Adj v (μ v)) ∧
      (∀ v, μ (μ v) = v) ∧
      (∀ g : G ≃g G, ∀ v, g (μ v) = μ (g v)) ∧
      (∀ c : (cycleGraph 6).Copy G,
        (∀ i : Fin 3, μ (c ⟨2 * i.val, by omega⟩) = c ⟨2 * i.val + 1, by omega⟩) ∨
        (∀ i : Fin 3, μ (c ⟨2 * i.val + 1, by omega⟩) = c ⟨(2 * i.val + 2) % 6, by omega⟩))) →
    6 ∣ Fintype.card V →
    24 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

section DecidableHelpers

private lemma fin2_bool_ne : ∀ x y : Fin 2, x ≠ y → decide (x = 1) ≠ decide (y = 1) := by decide
private lemma bool_ne_iff_not : ∀ x y : Bool, x ≠ y ↔ x = !y := by decide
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
private lemma card_opt_fin6 : Fintype.card (Option (Fin 6)) = 7 := by decide

end DecidableHelpers

open scoped Classical

section Helpers

private lemma exists_bool_coloring {V : Type} {G : SimpleGraph V} (hbip : G.IsBipartite) :
    ∃ col : V → Bool, ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b := by
  obtain ⟨c⟩ := hbip
  exact ⟨fun v => decide (c v = 1), fun _ _ hab => fin2_bool_ne _ _ (c.valid hab)⟩

private lemma col_eq_not {V : Type} {G : SimpleGraph V} {col : V → Bool}
    (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b) {a b : V} (hab : G.Adj a b) :
    col a = !(col b) :=
  (bool_ne_iff_not (col a) (col b)).mp (hcol hab)

private lemma col_eq_of_adj2 {V : Type} {G : SimpleGraph V} {col : V → Bool}
    (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) : col a = col c := by
  rw [col_eq_not hcol hab, col_eq_not hcol hbc, Bool.not_not]

private lemma ne_of_col_ne {V : Type} (col : V → Bool) {a b : V} (h : col a ≠ col b) : a ≠ b :=
  fun hab => h (congrArg col hab)

private lemma copy4_of_four {V : Type} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G :=
  OMA.R_Erdos64_erdos_64_R4.square_of_four ab bc cd da ac bd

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
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha',
        card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨c, hcS⟩ := Finset.card_eq_one.mp hcard
  have hcm : c ∈ S := by rw [hcS]; simp
  have hc1 := Finset.mem_erase.mp hcm
  have hc2 := Finset.mem_erase.mp hc1.2
  have hadj : G.Adj v c := (G.mem_neighborFinset v c).mp hc2.2
  exact ⟨c, hadj, hc2.1, hc1.1, cubic_three_nbrs hdeg ha hb hadj hab hc2.1.symm hc1.1.symm⟩

private lemma cubic_exists_three_nbrs {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) (v : V) :
    ∃ a b c : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ x : V, G.Adj v x → x = a ∨ x = b ∨ x = c := by
  have hcard : (G.neighborFinset v).card = 3 := by rw [card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
  have hcard1 : ((G.neighborFinset v).erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ha, hcard]
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset v).erase a).card)
  have hb1 := Finset.mem_erase.mp hb
  have hadj_a : G.Adj v a := (G.mem_neighborFinset v a).mp ha
  have hadj_b : G.Adj v b := (G.mem_neighborFinset v b).mp hb1.2
  obtain ⟨c, hc, hca, hcb, hall⟩ := cubic_third_nbr hdeg hadj_a hadj_b hb1.1.symm
  exact ⟨a, b, c, hadj_a, hadj_b, hc, hb1.1.symm, hca.symm, hcb.symm, hall⟩

private lemma collar_nbr_cases {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c i ≠ w j) (hspoke : ∀ i, G.Adj (c i) (w i)) (i : Fin 6) :
    ∀ x : V, G.Adj (c i) x → x = c (i + 1) ∨ x = c (i + 5) ∨ x = w i := by
  have h1 : G.Adj (c i) (c (i + 1)) := copy6_adj c i
  have h5 : G.Adj (c i) (c (i + 5)) := copy6_adj_prev c i
  have h15 : c (i + 1) ≠ c (i + 5) := fun h => fin6_ne_add1_add5 i (c.injective h)
  exact cubic_three_nbrs hdeg h1 h5 (hspoke i) h15 (hdisj _ _) (hdisj _ _)

/- Theorem 1: No `Theta(3,3,3)` and no antipodal spoke chord -/

private lemma theta_arm_contra {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (col : V → Bool) (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    {v u x1 y1 x2 y2 x3 y3 z1 z2 u' py pz : V}
    (hnd : ([v, u, x1, y1, x2, y2, x3, y3] : List V).Nodup)
    (ev1 : G.Adj v x1) (e11 : G.Adj x1 y1) (e1u : G.Adj y1 u)
    (ev2 : G.Adj v x2) (e22 : G.Adj x2 y2) (e2u : G.Adj y2 u)
    (ev3 : G.Adj v x3) (e33 : G.Adj x3 y3) (e3u : G.Adj y3 u)
    (ez1 : G.Adj x1 z1) (hz1v : z1 ≠ v) (hz1y : z1 ≠ y1)
    (ez2 : G.Adj x2 z2) (hz2v : z2 ≠ v) (hz2y : z2 ≠ y2)
    (hu'x2 : G.Adj x2 u') (hu'v : u' ≠ v)
    (epy1 : G.Adj y1 py) (epy2 : G.Adj py u') (_hpy_x1 : py ≠ x1) (hpy_x2 : py ≠ x2)
    (epz1 : G.Adj z1 pz) (epz2 : G.Adj pz u') (hpz_x1 : pz ≠ x1) (_hpz_x2 : pz ≠ x2) :
    False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hvu, hvx1, hvy1, hvx2, hvy2, hvx3, hvy3⟩,
          ⟨hux1, huy1, hux2, huy2, hux3, huy3⟩,
          ⟨hx1y1, hx1x2, hx1y2, hx1x3, hx1y3⟩,
          ⟨hy1x2, hy1y2, hy1x3, hy1y3⟩,
          ⟨hx2y2, hx2x3, hx2y3⟩,
          ⟨hy2x3, hy2y3⟩, ⟨hx3y3, _⟩⟩ := hnd
  have cy1 : col y1 = col v := col_eq_of_adj2 hcol e11.symm ev1.symm
  have cy2 : col y2 = col v := col_eq_of_adj2 hcol e22.symm ev2.symm
  have cy3 : col y3 = col v := col_eq_of_adj2 hcol e33.symm ev3.symm
  have cz1 : col z1 = col v := col_eq_of_adj2 hcol ez1.symm ev1.symm
  have cz2 : col z2 = col v := col_eq_of_adj2 hcol ez2.symm ev2.symm
  have cx1 : col x1 ≠ col v := hcol ev1.symm
  have cx2 : col x2 ≠ col v := hcol ev2.symm
  have cx3 : col x3 ≠ col v := hcol ev3.symm
  have cu : col u ≠ col v := by rw [← cy1]; exact hcol e1u.symm
  have hz1_y2 : z1 ≠ y2 := fun h => hc4 (copy4_of_four ev1 (h ▸ ez1) e22.symm ev2.symm hvy2 hx1x2)
  have hz1_y3 : z1 ≠ y3 := fun h => hc4 (copy4_of_four ev1 (h ▸ ez1) e33.symm ev3.symm hvy3 hx1x3)
  have hz1_u : z1 ≠ u := ne_of_col_ne col (by rw [cz1]; exact Ne.symm cu)
  have hz1_x1 : z1 ≠ x1 := ne_of_col_ne col (by rw [cz1]; exact Ne.symm cx1)
  have hz1_x2 : z1 ≠ x2 := ne_of_col_ne col (by rw [cz1]; exact Ne.symm cx2)
  have hz1_x3 : z1 ≠ x3 := ne_of_col_ne col (by rw [cz1]; exact Ne.symm cx3)
  have hz2_y1 : z2 ≠ y1 := fun h => hc4 (copy4_of_four ev2 (h ▸ ez2) e11.symm ev1.symm hvy1 (fun h' => hx1x2 h'.symm))
  have hz2_y3 : z2 ≠ y3 := fun h => hc4 (copy4_of_four ev2 (h ▸ ez2) e33.symm ev3.symm hvy3 hx2x3)
  have hz2_u : z2 ≠ u := ne_of_col_ne col (by rw [cz2]; exact Ne.symm cu)
  have hz2_x1 : z2 ≠ x1 := ne_of_col_ne col (by rw [cz2]; exact Ne.symm cx1)
  have hz2_x2 : z2 ≠ x2 := ne_of_col_ne col (by rw [cz2]; exact Ne.symm cx2)
  have hz2_x3 : z2 ≠ x3 := ne_of_col_ne col (by rw [cz2]; exact Ne.symm cx3)
  have hu'_cases := cubic_three_nbrs hdeg ev2.symm e22 ez2 hvy2 hz2v.symm hz2y.symm u' hu'x2
  rcases hu'_cases with hu' | hu' | hu'
  · exact hu'v hu'
  · subst u'
    have cpz : col pz ≠ col v := by rw [← cz1]; exact hcol epz1.symm
    have hpz_v : pz ≠ v := ne_of_col_ne col cpz
    have hpz_z1 : pz ≠ z1 := ne_of_col_ne col (by rw [cz1]; exact cpz)
    have hpz_y2 : pz ≠ y2 := ne_of_col_ne col (by rw [cy2]; exact cpz)
    have hpz_y3 : pz ≠ y3 := ne_of_col_ne col (by rw [cy3]; exact cpz)
    have hpz_u : pz ≠ u := by
      intro h; subst h
      have := cubic_three_nbrs hdeg e1u.symm e2u.symm e3u.symm hy1y2 hy1y3 hy2y3 z1 epz1.symm
      rcases this with rfl | rfl | rfl
      · exact hz1y rfl
      · exact hz1_y2 rfl
      · exact hz1_y3 rfl
    have hpz_x3 : pz ≠ x3 := by
      intro h; subst h
      exact hc4 (copy4_of_four e33 e3u e2u.symm epz2.symm (fun h' => hux3 h'.symm) (fun h' => hy2y3 h'.symm))
    exact hc8 (copy8_of_eight v x1 z1 pz y2 u y3 x3
      ev1 ez1 epz1 epz2 e2u e3u.symm e33.symm ev3.symm
      (by simp [hvx1, hz1v.symm, hpz_v.symm, hvy2, hvu, hvy3, hvx3,
                hz1_x1.symm, hpz_x1.symm, hx1y2, Ne.symm hux1, hx1y3, hx1x3,
                hpz_z1.symm, hz1_y2, hz1_u, hz1_y3, hz1_x3,
                hpz_y2, hpz_u, hpz_y3, hpz_x3,
                Ne.symm huy2, hy2y3, hy2x3, huy3, hux3, Ne.symm hx3y3]))
  · subst u'
    have cpy : col py ≠ col v := by rw [← cy1]; exact hcol epy1.symm
    have hpy_v : py ≠ v := ne_of_col_ne col cpy
    have hpy_y1 : py ≠ y1 := ne_of_col_ne col (by rw [cy1]; exact cpy)
    have hpy_z2 : py ≠ z2 := ne_of_col_ne col (by rw [cz2]; exact cpy)
    have hpy_y3 : py ≠ y3 := ne_of_col_ne col (by rw [cy3]; exact cpy)
    have hpy_u : py ≠ u := by
      intro h; subst h
      have := cubic_three_nbrs hdeg e1u.symm e2u.symm e3u.symm hy1y2 hy1y3 hy2y3 z2 epy2
      rcases this with rfl | rfl | rfl
      · exact hz2_y1 rfl
      · exact hz2y rfl
      · exact hz2_y3 rfl
    have hpy_x3 : py ≠ x3 := by
      intro h; subst h
      exact hc4 (copy4_of_four e33 e3u e1u.symm epy1 (fun h' => hux3 h'.symm) (fun h' => hy1y3 h'.symm))
    exact hc8 (copy8_of_eight u y1 py z2 x2 v x3 y3
      e1u.symm epy1 epy2 ez2.symm ev2.symm ev3 e33 e3u
      (by simp [huy1, hpy_u.symm, hz2_u.symm, hux2, Ne.symm hvu, hux3, huy3,
                hpy_y1.symm, hz2_y1.symm, hy1x2, Ne.symm hvy1, hy1x3, hy1y3,
                hpy_z2, hpy_x2, hpy_v, hpy_x3, hpy_y3,
                hz2_x2, hz2v, hz2_x3, hz2_y3,
                Ne.symm hvx2, hx2x3, hx2y3, hvx3, hvy3, hx3y3]))

private lemma no_theta333 {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (col : V → Bool) (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    {v u x1 y1 x2 y2 x3 y3 : V}
    (hnd : ([v, u, x1, y1, x2, y2, x3, y3] : List V).Nodup)
    (ev1 : G.Adj v x1) (e11 : G.Adj x1 y1) (e1u : G.Adj y1 u)
    (ev2 : G.Adj v x2) (e22 : G.Adj x2 y2) (e2u : G.Adj y2 u)
    (ev3 : G.Adj v x3) (e33 : G.Adj x3 y3) (e3u : G.Adj y3 u) :
    False := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
  obtain ⟨⟨hvu, hvx1, hvy1, hvx2, hvy2, hvx3, hvy3⟩,
          ⟨hux1, huy1, hux2, huy2, hux3, huy3⟩,
          ⟨hx1y1, hx1x2, hx1y2, hx1x3, hx1y3⟩,
          ⟨hy1x2, hy1y2, hy1x3, hy1y3⟩,
          ⟨hx2y2, hx2x3, hx2y3⟩,
          ⟨hy2x3, hy2y3⟩, ⟨hx3y3, _⟩⟩ := hnd'
  obtain ⟨z1, ez1, hz1v, hz1y, _⟩ := cubic_third_nbr hdeg ev1.symm e11 hvy1
  obtain ⟨z2, ez2, hz2v, hz2y, _⟩ := cubic_third_nbr hdeg ev2.symm e22 hvy2
  obtain ⟨z3, ez3, hz3v, hz3y, _⟩ := cubic_third_nbr hdeg ev3.symm e33 hvy3
  obtain ⟨g, hgv⟩ := hvt v x1
  have ha1 : G.Adj x1 (g x1) := by simpa [hgv] using g.map_rel_iff.mpr ev1
  have ha2 : G.Adj x1 (g x2) := by simpa [hgv] using g.map_rel_iff.mpr ev2
  have ha3 : G.Adj x1 (g x3) := by simpa [hgv] using g.map_rel_iff.mpr ev3
  have h12 : g x1 ≠ g x2 := fun h => hx1x2 (g.injective h)
  have h13 : g x1 ≠ g x3 := fun h => hx1x3 (g.injective h)
  have h23 : g x2 ≠ g x3 := fun h => hx2x3 (g.injective h)
  have hg_all := cubic_three_nbrs hdeg ha1 ha2 ha3 h12 h13 h23
  have find_mid : ∀ w : V, G.Adj x1 w →
      ∃ p : V, G.Adj w p ∧ G.Adj p (g u) ∧ p ≠ x1 ∧
        ∀ i : Fin 3, (if i = 0 then w = g x1 else if i = 1 then w = g x2 else w = g x3) →
          p = (if i = 0 then g y1 else if i = 1 then g y2 else g y3) := by
    intro w hw
    rcases hg_all w hw with rfl | rfl | rfl
    · refine ⟨g y1, g.map_rel_iff.mpr e11, g.map_rel_iff.mpr e1u,
        fun h => hvy1 (g.injective (hgv.trans h.symm)), ?_⟩
      intro i hi; fin_cases i
      · rfl
      · exact absurd hi h12
      · exact absurd hi h13
    · refine ⟨g y2, g.map_rel_iff.mpr e22, g.map_rel_iff.mpr e2u,
        fun h => hvy2 (g.injective (hgv.trans h.symm)), ?_⟩
      intro i hi; fin_cases i
      · exact absurd hi (Ne.symm h12)
      · rfl
      · exact absurd hi h23
    · refine ⟨g y3, g.map_rel_iff.mpr e33, g.map_rel_iff.mpr e3u,
        fun h => hvy3 (g.injective (hgv.trans h.symm)), ?_⟩
      intro i hi; fin_cases i
      · exact absurd hi (Ne.symm h13)
      · exact absurd hi (Ne.symm h23)
      · rfl
  have gv_mem : v = g x1 ∨ v = g x2 ∨ v = g x3 := hg_all v ev1.symm
  have gy_mem : y1 = g x1 ∨ y1 = g x2 ∨ y1 = g x3 := hg_all y1 e11
  have gz_mem : z1 = g x1 ∨ z1 = g x2 ∨ z1 = g x3 := hg_all z1 ez1
  obtain ⟨pv, epv1, epv2, hpv_x1, hpv_id⟩ := find_mid v ev1.symm
  obtain ⟨py, epy1, epy2, hpy_x1, hpy_id⟩ := find_mid y1 e11
  obtain ⟨pz, epz1, epz2, hpz_x1, hpz_id⟩ := find_mid z1 ez1
  have hpy_pv : py ≠ pv := by
    rcases gv_mem with hv | hv | hv <;> rcases gy_mem with hy | hy | hy
    · exact absurd (hv.trans hy.symm) hvy1
    · rw [hpv_id 0 hv, hpy_id 1 hy]; exact fun h => hy1y2 (g.injective h.symm)
    · rw [hpv_id 0 hv, hpy_id 2 hy]; exact fun h => hy1y3 (g.injective h.symm)
    · rw [hpv_id 1 hv, hpy_id 0 hy]; exact fun h => hy1y2 (g.injective h)
    · exact absurd (hv.trans hy.symm) hvy1
    · rw [hpv_id 1 hv, hpy_id 2 hy]; exact fun h => hy2y3 (g.injective h.symm)
    · rw [hpv_id 2 hv, hpy_id 0 hy]; exact fun h => hy1y3 (g.injective h)
    · rw [hpv_id 2 hv, hpy_id 1 hy]; exact fun h => hy2y3 (g.injective h)
    · exact absurd (hv.trans hy.symm) hvy1
  have hpz_pv : pz ≠ pv := by
    rcases gv_mem with hv | hv | hv <;> rcases gz_mem with hz | hz | hz
    · exact absurd (hv.trans hz.symm) hz1v.symm
    · rw [hpv_id 0 hv, hpz_id 1 hz]; exact fun h => hy1y2 (g.injective h.symm)
    · rw [hpv_id 0 hv, hpz_id 2 hz]; exact fun h => hy1y3 (g.injective h.symm)
    · rw [hpv_id 1 hv, hpz_id 0 hz]; exact fun h => hy1y2 (g.injective h)
    · exact absurd (hv.trans hz.symm) hz1v.symm
    · rw [hpv_id 1 hv, hpz_id 2 hz]; exact fun h => hy2y3 (g.injective h.symm)
    · rw [hpv_id 2 hv, hpz_id 0 hz]; exact fun h => hy1y3 (g.injective h)
    · rw [hpv_id 2 hv, hpz_id 1 hz]; exact fun h => hy2y3 (g.injective h)
    · exact absurd (hv.trans hz.symm) hz1v.symm
  have hu'v : g u ≠ v := by
    rcases gv_mem with hv | hv | hv
    · rw [hv]; exact fun h => hux1 (g.injective h)
    · rw [hv]; exact fun h => hux2 (g.injective h)
    · rw [hv]; exact fun h => hux3 (g.injective h)
  have hpv_cases := cubic_three_nbrs hdeg ev1 ev2 ev3 hx1x2 hx1x3 hx2x3 pv epv1
  rcases hpv_cases with hpv | hpv | hpv
  · exact hpv_x1 hpv
  · rw [hpv] at epv2 hpy_pv hpz_pv
    exact theta_arm_contra hdeg col hcol hc4 hc8 hnd
      ev1 e11 e1u ev2 e22 e2u ev3 e33 e3u ez1 hz1v hz1y ez2 hz2v hz2y
      epv2 hu'v epy1 epy2 hpy_x1 hpy_pv epz1 epz2 hpz_x1 hpz_pv
  · rw [hpv] at epv2 hpy_pv hpz_pv
    have hnd_swap : ([v, u, x1, y1, x3, y3, x2, y2] : List V).Nodup := by
      simp [hvu, hvx1, hvy1, hvx2, hvy2, hvx3, hvy3,
            hux1, huy1, hux2, huy2, hux3, huy3,
            hx1y1, hx1x2, hx1y2, hx1x3, hx1y3,
            hy1x2, hy1y2, hy1x3, hy1y3,
            hx2y2, Ne.symm hx2x3, Ne.symm hx2y3, Ne.symm hy2x3, Ne.symm hy2y3, hx3y3]
    exact theta_arm_contra hdeg col hcol hc4 hc8 hnd_swap
      ev1 e11 e1u ev3 e33 e3u ev2 e22 e2u ez1 hz1v hz1y ez3 hz3v hz3y
      epv2 hu'v epy1 epy2 hpy_x1 hpy_pv epz1 epz2 hpz_x1 hpz_pv

private lemma no_antipodal_spoke_chord {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (col : V → Bool) (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c i ≠ w j) (hspoke : ∀ i, G.Adj (c i) (w i))
    (i : Fin 6) : ¬ G.Adj (w i) (w (i + 3)) := by
  intro hadj
  have hci : ∀ a b : Fin 6, a ≠ b → c a ≠ c b := fun a b h heq => h (c.injective heq)
  have hwi : w i ≠ w (i + 3) := fun h => fin6_ne_add3 i (w.injective h)
  obtain ⟨s01, s02, s03, s04, s05, s12, s13, s14, s15, s23, s24, s25, s34, s35, s45⟩ := fin6_ne_shifts i
  have hnd : ([c i, c (i + 3), c (i + 1), c (i + 2), c (i + 5), c (i + 4), w i, w (i + 3)] : List V).Nodup := by
    simp [hdisj, hwi,
      hci _ _ s03, hci _ _ s01, hci _ _ s02, hci _ _ s05, hci _ _ s04,
      hci _ _ s13.symm, hci _ _ s23.symm, hci _ _ s35, hci _ _ s34,
      hci _ _ s12, hci _ _ s15, hci _ _ s14, hci _ _ s25, hci _ _ s24, hci _ _ s45.symm]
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
  exact no_theta333 hdeg hvt col hcol hc4 hc8 hnd
    e01 e12 e23 e05 e54 e43 (hspoke i) hadj (hspoke (i + 3)).symm

private lemma collar_indep {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (col : V → Bool) (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c i ≠ w j) (hspoke : ∀ i, G.Adj (c i) (w i))
    (hant : ∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) :
    ∀ i j : Fin 6, ¬ G.Adj (w i) (w j) := by
  intro i j hadj
  have hj := hant i j hadj
  subst hj
  exact no_antipodal_spoke_chord hdeg hvt col hcol hc4 hc8 c w hdisj hspoke i hadj

/- Theorem 2: No two distinct 6-cycles share a 2-edge path -/

private lemma no_shared_path2 {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (c1 c2 : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hdisj : ∀ i j, c1 i ≠ w j) (hspoke : ∀ i, G.Adj (c1 i) (w i))
    (hindep : ∀ i j : Fin 6, ¬ G.Adj (w i) (w j))
    (hext : ∀ u : V, (∀ i, u ≠ c1 i) → (∀ i, u ≠ w i) →
      ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j)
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
      ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j)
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
          ∀ a b, G.Adj u (w' a) → G.Adj u (w' b) → a = b := by
        intro u huc huw a b ha hb
        have huc' : ∀ k, u ≠ c k := fun k => by
          have := huc (k - i)
          rw [hc' (k - i), fin6_sub_add k i] at this
          exact this
        have huw' : ∀ k, u ≠ w k := fun k => by
          have := huw (k - i)
          change u ≠ w (k - i + i) at this
          rwa [fin6_sub_add k i] at this
        exact add_right_cancel (hext u huc' huw' (a + i) (b + i) ha hb)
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

/- Theorem 3: Complete elimination of the `c = 3` honeycomb case via an explicit 16-cycle -/

private lemma sixteen_cycle_of_all_pairs {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (col : V → Bool) (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (hcollar_indep : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j))
    (c : (cycleGraph 6).Copy G)
    (h_all : ∀ v x y : V, G.Adj v x → G.Adj v y → x ≠ y →
      ∃ h : (cycleGraph 6).Copy G, h 0 = x ∧ h 1 = v ∧ h 2 = y) :
    cycleGraph 16 ⊑ G := by
  obtain ⟨w, hdisj, hspoke, hindep, hext⟩ := hcollar_indep c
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
      ∀ i j, G.Adj u (wr i) → G.Adj u (wr j) → i = j := by
    intro u huc huw i j hi hj
    have huc' : ∀ k, u ≠ c k := fun k => by
      have := huc (-k); rw [hcr, fin6_neg_neg k] at this; exact this
    have huw' : ∀ k, u ≠ w k := fun k => by
      have := huw (-k); change u ≠ w (- -k) at this; rwa [fin6_neg_neg k] at this
    exact neg_inj.mp (hext u huc' huw' (-i) (-j) hi hj)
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
  have col_c2 : col (c 2) = col (c 0) := col_eq_of_adj2 hcol (copy6_adj c 1).symm (copy6_adj c 0).symm
  have col_b1 : col b1 = col (c 0) := col_eq_of_adj2 hcol eb1.symm (hspoke 0).symm
  have col_b5 : col b5 = col (c 0) := col_eq_of_adj2 hcol eb5.symm (hspoke 0).symm
  have col_b3 : col b3 = col (c 0) := (col_eq_of_adj2 hcol eb3.symm (hspoke 2).symm).trans col_c2
  have col_a1 : col a1 ≠ col (c 0) := by rw [← col_b1]; exact hcol eba1.symm
  have col_a5 : col a5 ≠ col (c 0) := by rw [← col_b5]; exact hcol eba5.symm
  have col_a3 : col a3 ≠ col (c 0) := by rw [← col_b3]; exact hcol eba3.symm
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
  have hba : ∀ x y : V, col x = col (c 0) → col y ≠ col (c 0) → x ≠ y :=
    fun x y hx hy => ne_of_col_ne col (by rw [hx]; exact Ne.symm hy)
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
          hba b3 a3 col_b3 col_a3, hba b3 a5 col_b3 col_a5, hba b3 a1 col_b3 col_a1,
          (hba b5 a5 col_b5 col_a5).symm,
          hba b5 a1 col_b5 col_a1, (hba b5 a3 col_b5 col_a3).symm,
          hba b1 a1 col_b1 col_a1, (hba b1 a3 col_b1 col_a3).symm,
          (hba b1 a5 col_b1 col_a5).symm]
  exact copy16_of_sixteen
    (c 1) (c 2) (w 2) b3 a3 (w 3) (c 3) (c 4) (c 5) (w 5) a5 b5 (w 0) b1 a1 (w 1)
    (copy6_adj c 1) (hspoke 2) eb3 eba3 ea3 (hspoke 3).symm
    (copy6_adj c 3) (copy6_adj c 4) (hspoke 5) ea5.symm eba5.symm eb5.symm
    eb1 eba1 ea1 (hspoke 1).symm hnd16

/- Branch 1 (`H1`, disjoint hexagons) structural lemmas -/

private lemma disjoint_hex_no_parallel_spokes {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (col : V → Bool) (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (huniq : ∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2)
    (c1 c2 : (cycleGraph 6).Copy G) (hne : Set.range c1 ≠ Set.range c2)
    (i1 i2 j1 j2 : Fin 6) (e1 : G.Adj (c1 i1) (c2 j1)) (e2 : G.Adj (c1 i2) (c2 j2)) :
    i1 = i2 ∧ j1 = j2 := by
  obtain ⟨a1, ha1, hra1⟩ := copy6_rotate c1 i1
  obtain ⟨a2, ha2, hra2⟩ := copy6_rotate c2 j1
  have hne' : Set.range a1 ≠ Set.range a2 := by rwa [hra1, hra2]
  have hdisj' : ∀ x y : Fin 6, a1 x ≠ a2 y := fun x y h => hne' (huniq a1 a2 ⟨x, y, h⟩)
  have e0 : G.Adj (a1 0) (a2 0) := by
    rw [ha1 0, ha2 0, fin6_zero_add, fin6_zero_add]; exact e1
  have ed0 : G.Adj (a1 (i2 - i1)) (a2 (j2 - j1)) := by
    rw [ha1 (i2 - i1), ha2 (j2 - j1), fin6_sub_add, fin6_sub_add]; exact e2
  have col_a1 : ∀ k : Fin 6, col (a1 k) = if k.val % 2 = 0 then col (a1 0) else !(col (a1 0)) := by
    intro k
    have s1 : col (a1 1) = !(col (a1 0)) := col_eq_not hcol (copy6_adj a1 0).symm
    have s2 : col (a1 2) = col (a1 0) := col_eq_of_adj2 hcol (copy6_adj a1 1).symm (copy6_adj a1 0).symm
    have s3 : col (a1 3) = !(col (a1 0)) := by rw [← s2]; exact col_eq_not hcol (copy6_adj a1 2).symm
    have s4 : col (a1 4) = col (a1 0) := (col_eq_of_adj2 hcol (copy6_adj a1 3).symm (copy6_adj a1 2).symm).trans s2
    have s5 : col (a1 5) = !(col (a1 0)) := by rw [← s4]; exact col_eq_not hcol (copy6_adj a1 4).symm
    fin_cases k
    · rfl
    · exact s1
    · exact s2
    · exact s3
    · exact s4
    · exact s5
  have col_a2 : ∀ k : Fin 6, col (a2 k) = if k.val % 2 = 0 then !(col (a1 0)) else col (a1 0) := by
    intro k
    have s0 : col (a2 0) = !(col (a1 0)) := col_eq_not hcol e0.symm
    have s1 : col (a2 1) = col (a1 0) := by
      have := col_eq_not hcol (copy6_adj a2 0).symm; rw [s0, Bool.not_not] at this; exact this
    have s2 : col (a2 2) = !(col (a1 0)) := (col_eq_of_adj2 hcol (copy6_adj a2 1).symm (copy6_adj a2 0).symm).trans s0
    have s3 : col (a2 3) = col (a1 0) := by
      have := col_eq_not hcol (copy6_adj a2 2).symm; rw [s2, Bool.not_not] at this; exact this
    have s4 : col (a2 4) = !(col (a1 0)) := (col_eq_of_adj2 hcol (copy6_adj a2 3).symm (copy6_adj a2 2).symm).trans s2
    have s5 : col (a2 5) = col (a1 0) := by
      have := col_eq_not hcol (copy6_adj a2 4).symm; rw [s4, Bool.not_not] at this; exact this
    fin_cases k
    · exact s0
    · exact s1
    · exact s2
    · exact s3
    · exact s4
    · exact s5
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
    exact hne' (h1.trans h2)
  have hdi_dj : ∀ di dj : Fin 6, G.Adj (a1 di) (a2 dj) → di = 0 ∧ dj = 0 := by
    intro di dj ed
    have hced := hcol ed
    rw [col_a1 di, col_a2 dj] at hced
    fin_cases di <;> fin_cases dj
    · exact ⟨rfl, rfl⟩
    · simp at hced
    · exfalso
      exact hc4 (copy4_of_four e0 (copy6_adj a2 0) (copy6_adj a2 1) ed.symm
        (hdisj' 0 1) (hai2 0 2 (by decide)))
    · simp at hced
    · exfalso
      exact hc4 (copy4_of_four e0 (copy6_adj_prev a2 0) (copy6_adj_prev a2 5) ed.symm
        (hdisj' 0 5) (hai2 0 4 (by decide)))
    · simp at hced
    · simp at hced
    · exfalso
      exact hc4 (copy4_of_four e0 (copy6_adj a2 0) ed.symm (copy6_adj a1 0).symm
        (hdisj' 0 1) (hdisj' 1 0).symm)
    · simp at hced
    · exfalso
      exact no_mixed_c6 (a1 0) (a2 0) (a2 1) (a2 2) (a2 3) (a1 1)
        e0 (copy6_adj a2 0) (copy6_adj a2 1) (copy6_adj a2 2) ed.symm (copy6_adj a1 0).symm
        (by simp [hdisj', fun x y => (hdisj' x y).symm,
                  hai1 0 1 (by decide), hai2 0 1 (by decide), hai2 0 2 (by decide),
                  hai2 0 3 (by decide), hai2 1 2 (by decide), hai2 1 3 (by decide), hai2 2 3 (by decide)])
        rfl rfl
    · simp at hced
    · exfalso
      exact hc4 (copy4_of_four e0 (copy6_adj_prev a2 0) ed.symm (copy6_adj a1 0).symm
        (hdisj' 0 5) (hdisj' 1 0).symm)
    · exfalso
      exact hc4 (copy4_of_four (copy6_adj a1 0) (copy6_adj a1 1) ed e0.symm
        (hai1 0 2 (by decide)) (hdisj' 1 0))
    · simp at hced
    · exfalso
      exact no_mixed_c6 (a1 0) (a2 0) (a2 1) (a2 2) (a1 2) (a1 1)
        e0 (copy6_adj a2 0) (copy6_adj a2 1) ed.symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
        (by simp [hdisj', fun x y => (hdisj' x y).symm,
                  hai1 0 1 (by decide), hai1 0 2 (by decide), hai1 2 1 (by decide),
                  hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 1 2 (by decide)])
        rfl rfl
    · simp at hced
    · exfalso
      exact no_mixed_c6 (a1 0) (a2 0) (a2 5) (a2 4) (a1 2) (a1 1)
        e0 (copy6_adj_prev a2 0) (copy6_adj_prev a2 5) ed.symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
        (by simp [hdisj', fun x y => (hdisj' x y).symm,
                  hai1 0 1 (by decide), hai1 0 2 (by decide), hai1 2 1 (by decide),
                  hai2 0 5 (by decide), hai2 0 4 (by decide), hai2 5 4 (by decide)])
        rfl rfl
    · simp at hced
    · simp at hced
    · exfalso
      exact no_mixed_c6 (a1 0) (a2 0) (a2 1) (a1 3) (a1 2) (a1 1)
        e0 (copy6_adj a2 0) ed.symm (copy6_adj a1 2).symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
        (by simp [hdisj', fun x y => (hdisj' x y).symm,
                  hai1 0 1 (by decide), hai1 0 2 (by decide), hai1 0 3 (by decide),
                  hai1 3 2 (by decide), hai1 3 1 (by decide), hai1 2 1 (by decide),
                  hai2 0 1 (by decide)])
        rfl rfl
    · simp at hced
    · exfalso
      exact hc8 (copy8_of_eight (a1 0) (a2 0) (a2 1) (a2 2) (a2 3) (a1 3) (a1 2) (a1 1)
        e0 (copy6_adj a2 0) (copy6_adj a2 1) (copy6_adj a2 2) ed.symm
        (copy6_adj a1 2).symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
        (by simp [hdisj', fun x y => (hdisj' x y).symm,
                  hai1 0 1 (by decide), hai1 0 2 (by decide), hai1 0 3 (by decide),
                  hai1 3 2 (by decide), hai1 3 1 (by decide), hai1 2 1 (by decide),
                  hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 0 3 (by decide),
                  hai2 1 2 (by decide), hai2 1 3 (by decide), hai2 2 3 (by decide)]))
    · simp at hced
    · exfalso
      exact no_mixed_c6 (a1 0) (a2 0) (a2 5) (a1 3) (a1 2) (a1 1)
        e0 (copy6_adj_prev a2 0) ed.symm (copy6_adj a1 2).symm (copy6_adj a1 1).symm (copy6_adj a1 0).symm
        (by simp [hdisj', fun x y => (hdisj' x y).symm,
                  hai1 0 1 (by decide), hai1 0 2 (by decide), hai1 0 3 (by decide),
                  hai1 3 2 (by decide), hai1 3 1 (by decide), hai1 2 1 (by decide),
                  hai2 0 5 (by decide)])
        rfl rfl
    · exfalso
      exact hc4 (copy4_of_four (copy6_adj_prev a1 0) (copy6_adj_prev a1 5) ed e0.symm
        (hai1 0 4 (by decide)) (hdisj' 5 0))
    · simp at hced
    · exfalso
      exact no_mixed_c6 (a1 0) (a2 0) (a2 1) (a2 2) (a1 4) (a1 5)
        e0 (copy6_adj a2 0) (copy6_adj a2 1) ed.symm (copy6_adj a1 4) (copy6_adj_prev a1 0).symm
        (by simp [hdisj', fun x y => (hdisj' x y).symm,
                  hai1 0 4 (by decide), hai1 0 5 (by decide), hai1 4 5 (by decide),
                  hai2 0 1 (by decide), hai2 0 2 (by decide), hai2 1 2 (by decide)])
        rfl rfl
    · simp at hced
    · exfalso
      exact no_mixed_c6 (a1 0) (a2 0) (a2 5) (a2 4) (a1 4) (a1 5)
        e0 (copy6_adj_prev a2 0) (copy6_adj_prev a2 5) ed.symm (copy6_adj a1 4) (copy6_adj_prev a1 0).symm
        (by simp [hdisj', fun x y => (hdisj' x y).symm,
                  hai1 0 4 (by decide), hai1 0 5 (by decide), hai1 4 5 (by decide),
                  hai2 0 5 (by decide), hai2 0 4 (by decide), hai2 5 4 (by decide)])
        rfl rfl
    · simp at hced
    · simp at hced
    · exfalso
      exact hc4 (copy4_of_four e0 (copy6_adj a2 0) ed.symm (copy6_adj_prev a1 0).symm
        (hdisj' 0 1) (hdisj' 5 0).symm)
    · simp at hced
    · exfalso
      exact no_mixed_c6 (a1 0) (a2 0) (a2 1) (a2 2) (a2 3) (a1 5)
        e0 (copy6_adj a2 0) (copy6_adj a2 1) (copy6_adj a2 2) ed.symm (copy6_adj_prev a1 0).symm
        (by simp [hdisj', fun x y => (hdisj' x y).symm,
                  hai1 0 5 (by decide), hai2 0 1 (by decide), hai2 0 2 (by decide),
                  hai2 0 3 (by decide), hai2 1 2 (by decide), hai2 1 3 (by decide), hai2 2 3 (by decide)])
        rfl rfl
    · simp at hced
    · exfalso
      exact hc4 (copy4_of_four e0 (copy6_adj_prev a2 0) ed.symm (copy6_adj_prev a1 0).symm
        (hdisj' 0 5) (hdisj' 5 0).symm)
  obtain ⟨h1, h2⟩ := hdi_dj (i2 - i1) (j2 - j1) ed0
  exact ⟨(sub_eq_zero.mp h1).symm, (sub_eq_zero.mp h2).symm⟩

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
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j))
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
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j))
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

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1.H1 := by
  intro h1 h2 V G _ _ hconn hnobr hdeg hvt hbip hnoodd hc4 hc6 hc8 hcov6 hcollar heven hge24 hpow h2p hinv
  obtain ⟨col, hcol⟩ := exists_bool_coloring hbip
  have hcollar_indep : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j) := by
    intro c
    obtain ⟨w, hdisj, hspoke, hant, _, hext⟩ := hcollar c
    exact ⟨w, hdisj, hspoke, collar_indep hdeg hvt col hcol hc4 hc8 c w hdisj hspoke hant, hext⟩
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
  · exact ⟨4, by norm_num, by
      simpa using sixteen_cycle_of_all_pairs hdeg col hcol hcollar_indep c_base hall3⟩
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
      exact h2 V G hconn hnobr hdeg hvt hbip hnoodd hc4 hc6 hc8 hcov6 hnoshare hcollar_indep
        ⟨μ, hμ_adj, hμ_inv, hμ_eqv, hμ_alt⟩ h6dvd hge24 hpow h2p hinv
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
          disjoint_hex_no_parallel_spokes col hcol hc4 hc8 huniq c1 c2 hne i1 i2 j1 j2 e1 e2
      have h6dvd : 6 ∣ Fintype.card V := card_dvd_six_of_unique_hex hcov6 huniq
      have hge42 : 42 ≤ Fintype.card V :=
        card_ge_42_of_unique_hex hc6 hcov6 huniq hcollar_indep hnopar
      exact h1 V G hconn hnobr hdeg hvt hbip hnoodd hc4 hc6 hc8 hcov6 huniq hcollar_indep
        hnopar h6dvd hge42 hpow h2p hinv

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H1_R1
