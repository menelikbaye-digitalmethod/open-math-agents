import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1
import Mathlib

/-!
# Girth-stratified collar and Moore reduction of bipartite vertex-transitive cubic graphs (Erdős #64)

Step `H1` of `Erdos64.erdos_64.R4.H2.R1` concerns connected bridgeless cubic vertex-transitive
bipartite `{C4, C8}`-free graphs `G` of even order `|V| ≥ 18` with `|V| ≠ 2^k`, `|V| ≠ 2p`
(`p` prime), and no transitive-commuting involution.

This reduction proves three unconditional structural theorems in Lean 4 and splits the branch
along the presence of a `6`-cycle (`H1`: bipartite girth `6`, `H2`: bipartite girth `≥ 10`):

1. **Balanced `2`-coloring and odd-cycle exclusion (`bipartite_cubic_partition`,
   `no_odd_cycle_of_bipartite`)**: every `2`-coloring `col : V → Bool` of a cubic graph has
   equinumerous color classes `|A| = |B|` (`|V| = 2|A|`) by edge double-counting between `A` and
   `B`, and forbids `cycleGraph (2m + 1) ⊑ G` for all `m ≥ 1`.
2. **Universal hexagon-collar structure and order bound `24 ≤ |V|` (`hexagon_collar`,
   `hexagon_order_ge_24`)**: when `cycleGraph 6 ⊑ G`, vertex-transitivity places every vertex on
   a `6`-cycle (`∀ v, ∃ c : (cycleGraph 6).Copy G, c 0 = v`), and around every `6`-cycle `c` the
   third neighbors form an injective `6`-spoke collar `w : Fin 6 ↪ V` disjoint from `c` such that:
   - every internal spoke edge is antipodal (`G.Adj (w i) (w j) → j = i + 3`),
   - at most one antipodal spoke chord exists (`G.Adj (w i) (w (i + 3))` and
     `G.Adj (w j) (w (j + 3))` force `j = i ∨ j = i + 3`, else an explicit `8`-cycle arises),
   - every external vertex `u ∉ range c ∪ range w` has at most one spoke neighbor
     (`G.Adj u (w i) → G.Adj u (w j) → i = j`, else parity forces `j = i ± 2` and an explicit
     `8`-cycle arises).
   Double-counting edges between `range w` and `V \ (range c ∪ range w)` yields `|V| ≥ 22`;
   excluding `22 = 2 · 11` (`11` prime) with `Even |V|` upgrades the lower bound to `24 ≤ |V|`.
3. **Bipartite girth-`≥ 10` monochromatic depth-`4` Moore bound `66 ≤ |V|`
   (`girth10_order_ge_66`)**: when `¬ cycleGraph 6 ⊑ G`, `G` avoids all odd cycles together with
   `C4`, `C6`, `C8` (girth `≥ 10`). Expanding non-backtracking walks of lengths `0`, `2`, `4` from
   a root `x ∈ A` constructs an explicit injection
   `Unit ⊕ (Fin 3 × Bool) ⊕ (Fin 3 × Bool × Bool × Bool) → V` into `A` (any collision creates a
   `4`-, `6`-, or `8`-cycle), proving `31 = 1 + 6 + 24 ≤ |A|` and `62 ≤ 2|A| = |V|`. Excluding
   `62 = 2 · 31` (`31` prime) and `64 = 2^6` with `Even |V|` upgrades the lower bound to
   `66 ≤ |V|`.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1

open SimpleGraph Finset Function

/-- Hexagon branch (`girth = 6`): connected bridgeless cubic vertex-transitive bipartite graphs
of even order `|V| ≥ 24` (not `2^k` or `2p`, with no transitive-commuting involution) avoiding all
odd cycles, `C4`, and `C8`, where every vertex lies on a `6`-cycle and every `6`-cycle admits a
canonical `6`-spoke collar with at most one antipodal chord and external spoke degree at most `1`. -/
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
    (∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j)) →
    Even (Fintype.card V) →
    24 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- High-girth branch (`girth ≥ 10`): connected bridgeless cubic vertex-transitive bipartite graphs
of even order `|V| ≥ 66` (not `2^k` or `2p`, with no transitive-commuting involution) avoiding all
odd cycles together with `C4`, `C6`, and `C8`. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    G.IsBipartite →
    (∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    Even (Fintype.card V) →
    66 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

section DecidableHelpers

private lemma fin2_bool_ne : ∀ x y : Fin 2, x ≠ y → decide (x = 1) ≠ decide (y = 1) := by decide

private lemma bool_ne_iff_not : ∀ x y : Bool, x ≠ y ↔ x = !y := by decide

private lemma bool_ne_not_self : ∀ b : Bool, b ≠ !b := by decide

private lemma fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private lemma fin6_cycle_step : ∀ i : Fin 6, (cycleGraph 6).Adj i (i + 1) := by decide

private lemma fin6_cases_diff :
    ∀ i j : Fin 6, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 ∨ j = i + 5 := by
  decide

private lemma fin6_step_ne : ∀ i : Fin 6, i + 1 ≠ i + 5 := by decide

private lemma fin6_add_one_add_one : ∀ i : Fin 6, i + 1 + 1 = i + 2 := by decide

private lemma fin6_add_two_add_one : ∀ i : Fin 6, i + 2 + 1 = i + 3 := by decide

private lemma fin6_add_three_add_one : ∀ i : Fin 6, i + 3 + 1 = i + 4 := by decide

private lemma fin6_add_five_add_one : ∀ i : Fin 6, i + 5 + 1 = i := by decide

private lemma fin6_add_five_add_four : ∀ i : Fin 6, i + 5 + 4 = i + 3 := by decide

private lemma fin6_add_four_add_two : ∀ i : Fin 6, i + 4 + 2 = i := by decide

private lemma fin6_add_three_add_three : ∀ i : Fin 6, i + 3 + 3 = i := by decide

private lemma fin6_add_one_add_three : ∀ i : Fin 6, i + 1 + 3 = i + 4 := by decide

private lemma fin6_add_two_add_three : ∀ i : Fin 6, i + 2 + 3 = i + 5 := by decide

private lemma fin6_add_four_add_three : ∀ i : Fin 6, i + 4 + 3 = i + 1 := by decide

private lemma fin6_add_five_add_three : ∀ i : Fin 6, i + 5 + 3 = i + 2 := by decide

private lemma fin6_ne_add_two : ∀ k : Fin 6, k ≠ k + 2 := by decide

private lemma fin6_ne_add_three : ∀ k : Fin 6, k ≠ k + 3 := by decide

private lemma fin6_antipodal_distinct :
    ∀ k : Fin 6,
      k ≠ k + 3 ∧ k ≠ k + 4 ∧ k ≠ k + 1 ∧ k + 3 ≠ k + 4 ∧ k + 3 ≠ k + 1 ∧ k + 4 ≠ k + 1 := by
  decide

private lemma fin6_arc5_distinct :
    ∀ k : Fin 6,
      k ≠ k + 5 ∧ k ≠ k + 4 ∧ k ≠ k + 3 ∧ k ≠ k + 2 ∧
      k + 5 ≠ k + 4 ∧ k + 5 ≠ k + 3 ∧ k + 5 ≠ k + 2 ∧
      k + 4 ≠ k + 3 ∧ k + 4 ≠ k + 2 ∧ k + 3 ≠ k + 2 := by
  decide

private lemma card_tree31 :
    Fintype.card (Unit ⊕ (Fin 3 × Bool) ⊕ (Fin 3 × Bool × Bool × Bool)) = 31 := by
  decide

private lemma prime_11 : Nat.Prime 11 := by decide

private lemma prime_31 : Nat.Prime 31 := by decide

end DecidableHelpers

open scoped Classical

section StructuralProofs

/- ### Part 1: Balanced 2-coloring, odd-cycle exclusion, and bipartite cycle constructors -/

private lemma exists_bool_coloring {V : Type} {G : SimpleGraph V} (hbip : G.IsBipartite) :
    ∃ col : V → Bool, ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b := by
  obtain ⟨c⟩ := hbip
  exact ⟨fun v => decide (c v = 1), fun _ _ hab => fin2_bool_ne _ _ (c.valid hab)⟩

private lemma col_eq_not_of_adj {V : Type} {G : SimpleGraph V} {col : V → Bool}
    (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b) {a b : V} (hab : G.Adj a b) :
    col a = !(col b) :=
  (bool_ne_iff_not (col a) (col b)).mp (hcol hab)

private lemma col_eq_of_adj2 {V : Type} {G : SimpleGraph V} {col : V → Bool}
    (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) : col a = col c := by
  rw [col_eq_not_of_adj hcol hab, col_eq_not_of_adj hcol hbc, Bool.not_not]

private lemma bipartite_cubic_balanced {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ x, G.degree x = 3)
    (col : V → Bool) (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b) :
    Fintype.card V = 2 * (Finset.univ.filter (fun v : V => col v = false)).card := by
  let A : Finset V := Finset.univ.filter (fun v : V => col v = false)
  let B : Finset V := Finset.univ.filter (fun v : V => col v = true)
  have hdisj : Disjoint A B := by
    refine Finset.disjoint_left.mpr (fun v hvA hvB => ?_)
    have h1 : col v = false := (Finset.mem_filter.mp hvA).2
    have h2 : col v = true := (Finset.mem_filter.mp hvB).2
    rw [h1] at h2
    exact Bool.false_ne_true h2
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
    cases col v
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcard_union : Fintype.card V = A.card + B.card := by
    calc Fintype.card V = (Finset.univ : Finset V).card := rfl
      _ = (A ∪ B).card := by rw [← hunion]
      _ = A.card + B.card := Finset.card_union_of_disjoint hdisj
  have hA_nb : ∀ a ∈ A, B.filter (fun b => G.Adj a b) = G.neighborFinset a := by
    intro a ha
    have ha_col : col a = false := (Finset.mem_filter.mp ha).2
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset, B]
    constructor
    · exact fun h => h.2
    · intro hab
      refine ⟨?_, hab⟩
      have hne := col_eq_not_of_adj hcol hab.symm
      rw [ha_col] at hne
      exact hne
  have hB_nb : ∀ b ∈ B, A.filter (fun a => G.Adj a b) = G.neighborFinset b := by
    intro b hb
    have hb_col : col b = true := (Finset.mem_filter.mp hb).2
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset, A]
    constructor
    · exact fun h => h.2.symm
    · intro hba
      refine ⟨?_, hba.symm⟩
      have hne := col_eq_not_of_adj hcol hba.symm
      rw [hb_col] at hne
      exact hne
  have hsumA : ∑ a ∈ A, ∑ b ∈ B, (if G.Adj a b then (1 : ℕ) else 0) = 3 * A.card := by
    calc ∑ a ∈ A, ∑ b ∈ B, (if G.Adj a b then (1 : ℕ) else 0)
        = ∑ a ∈ A, (B.filter (fun b => G.Adj a b)).card :=
          Finset.sum_congr rfl (fun a _ => (Finset.card_filter _ _).symm)
      _ = ∑ a ∈ A, (G.neighborFinset a).card :=
          Finset.sum_congr rfl (fun a ha => congrArg Finset.card (hA_nb a ha))
      _ = ∑ _a ∈ A, 3 :=
          Finset.sum_congr rfl (fun a _ => by rw [card_neighborFinset_eq_degree, hdeg a])
      _ = 3 * A.card := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hsumB : ∑ b ∈ B, ∑ a ∈ A, (if G.Adj a b then (1 : ℕ) else 0) = 3 * B.card := by
    calc ∑ b ∈ B, ∑ a ∈ A, (if G.Adj a b then (1 : ℕ) else 0)
        = ∑ b ∈ B, (A.filter (fun a => G.Adj a b)).card :=
          Finset.sum_congr rfl (fun b _ => (Finset.card_filter _ _).symm)
      _ = ∑ b ∈ B, (G.neighborFinset b).card :=
          Finset.sum_congr rfl (fun b hb => congrArg Finset.card (hB_nb b hb))
      _ = ∑ _b ∈ B, 3 :=
          Finset.sum_congr rfl (fun b _ => by rw [card_neighborFinset_eq_degree, hdeg b])
      _ = 3 * B.card := by rw [Finset.sum_const, smul_eq_mul]; ring
  have heq3 : 3 * A.card = 3 * B.card := by
    rw [← hsumA, ← hsumB, Finset.sum_comm]
  change Fintype.card V = 2 * A.card
  omega

private lemma no_odd_cycle_of_bipartite {V : Type} {G : SimpleGraph V}
    (col : V → Bool) (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (m : ℕ) (hm : 1 ≤ m) : ¬ cycleGraph (2 * m + 1) ⊑ G := by
  rintro ⟨c⟩
  obtain ⟨N, hN_eq, hN3⟩ : ∃ N : ℕ, N = 2 * m + 1 ∧ 3 ≤ N := ⟨2 * m + 1, rfl, by omega⟩
  rw [← hN_eq] at c
  let : NeZero N := ⟨by omega⟩
  have hstep : ∀ i : Fin N, G.Adj (c i) (c (i + 1)) := by
    intro i
    apply c.toHom.map_rel'
    apply cycleGraph_adj'.mpr
    right
    simp [Nat.mod_eq_of_lt (show 1 < N by omega)]
  have hpar : ∀ (k : ℕ) (hk : k < N),
      col (c ⟨k, hk⟩) = if k % 2 = 0 then col (c ⟨0, by omega⟩) else !(col (c ⟨0, by omega⟩)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk1
      have hk : k < N := by omega
      have hsucc : (⟨k, hk⟩ : Fin N) + 1 = ⟨k + 1, hk1⟩ := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < N by omega),
          Nat.mod_eq_of_lt hk1]
      have hadj : G.Adj (c ⟨k, hk⟩) (c ⟨k + 1, hk1⟩) := by
        rw [← hsucc]
        exact hstep ⟨k, hk⟩
      rw [col_eq_not_of_adj hcol hadj.symm, ih hk]
      by_cases he : k % 2 = 0
      · have ho : (k + 1) % 2 ≠ 0 := by omega
        simp [he, ho]
      · have he1 : (k + 1) % 2 = 0 := by omega
        simp [he, he1]
  have hlast_col : col (c ⟨2 * m, by omega⟩) = col (c ⟨0, by omega⟩) := by
    have h := hpar (2 * m) (by omega)
    simpa [Nat.mul_mod_right] using h
  have hclose_idx : (⟨2 * m, by omega⟩ : Fin N) + 1 = ⟨0, by omega⟩ := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < N by omega),
      show 2 * m + 1 = N from hN_eq.symm, Nat.mod_self]
  have hclose_adj : G.Adj (c ⟨2 * m, by omega⟩) (c ⟨0, by omega⟩) := by
    rw [← hclose_idx]
    exact hstep ⟨2 * m, by omega⟩
  exact hcol hclose_adj hlast_col

private lemma copy_six_bipartite {V : Type} {G : SimpleGraph V}
    {col : V → Bool} (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    {v0 v1 v2 v3 v4 v5 : V}
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5) (e50 : G.Adj v5 v0)
    (h02 : v0 ≠ v2) (h04 : v0 ≠ v4) (h24 : v2 ≠ v4)
    (h13 : v1 ≠ v3) (h15 : v1 ≠ v5) (h35 : v3 ≠ v5) :
    cycleGraph 6 ⊑ G := by
  have hc02 : col v0 = col v2 := col_eq_of_adj2 hcol e01 e12
  have hc24 : col v2 = col v4 := col_eq_of_adj2 hcol e23 e34
  have hc04 : col v0 = col v4 := hc02.trans hc24
  have hc13 : col v1 = col v3 := col_eq_of_adj2 hcol e12 e23
  have hc35 : col v3 = col v5 := col_eq_of_adj2 hcol e34 e45
  have hc15 : col v1 = col v5 := hc13.trans hc35
  have hdiff : ∀ {a b : V}, col a = col v0 → col b = col v1 → a ≠ b := by
    intro a b ha hb hab
    apply hcol e01
    rw [← ha, hab, hb]
  have h01 : v0 ≠ v1 := hdiff rfl rfl
  have h03 : v0 ≠ v3 := hdiff rfl hc13.symm
  have h05 : v0 ≠ v5 := hdiff rfl hc15.symm
  have h21 : v2 ≠ v1 := hdiff hc02.symm rfl
  have h23 : v2 ≠ v3 := hdiff hc02.symm hc13.symm
  have h25 : v2 ≠ v5 := hdiff hc02.symm hc15.symm
  have h41 : v4 ≠ v1 := hdiff hc04.symm rfl
  have h43 : v4 ≠ v3 := hdiff hc04.symm hc13.symm
  have h45 : v4 ≠ v5 := hdiff hc04.symm hc15.symm
  have hnd : ([v0, v1, v2, v3, v4, v5] : List V).Nodup := by
    simp [h01, h02, h03, h04, h05, h21.symm, h13, h41.symm, h15,
      h23, h24, h25, h43.symm, h35, h45]
  have hring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G [v0, v1, v2, v3, v4, v5]
    (by simp) hnd (by simp [e01, e12, e23, e34, e45]) (by simpa using e50)
  simpa using hring

private lemma copy_eight_bipartite {V : Type} {G : SimpleGraph V}
    {col : V → Bool} (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e67 : G.Adj v6 v7) (e70 : G.Adj v7 v0)
    (h02 : v0 ≠ v2) (h04 : v0 ≠ v4) (h06 : v0 ≠ v6)
    (h24 : v2 ≠ v4) (h26 : v2 ≠ v6) (h46 : v4 ≠ v6)
    (h13 : v1 ≠ v3) (h15 : v1 ≠ v5) (h17 : v1 ≠ v7)
    (h35 : v3 ≠ v5) (h37 : v3 ≠ v7) (h57 : v5 ≠ v7) :
    cycleGraph 8 ⊑ G := by
  have hc02 : col v0 = col v2 := col_eq_of_adj2 hcol e01 e12
  have hc24 : col v2 = col v4 := col_eq_of_adj2 hcol e23 e34
  have hc46 : col v4 = col v6 := col_eq_of_adj2 hcol e45 e56
  have hc04 : col v0 = col v4 := hc02.trans hc24
  have hc06 : col v0 = col v6 := hc04.trans hc46
  have hc13 : col v1 = col v3 := col_eq_of_adj2 hcol e12 e23
  have hc35 : col v3 = col v5 := col_eq_of_adj2 hcol e34 e45
  have hc57 : col v5 = col v7 := col_eq_of_adj2 hcol e56 e67
  have hc15 : col v1 = col v5 := hc13.trans hc35
  have hc17 : col v1 = col v7 := hc15.trans hc57
  have hdiff : ∀ {a b : V}, col a = col v0 → col b = col v1 → a ≠ b := by
    intro a b ha hb hab
    apply hcol e01
    rw [← ha, hab, hb]
  have h01 : v0 ≠ v1 := hdiff rfl rfl
  have h03 : v0 ≠ v3 := hdiff rfl hc13.symm
  have h05 : v0 ≠ v5 := hdiff rfl hc15.symm
  have h07 : v0 ≠ v7 := hdiff rfl hc17.symm
  have h21 : v2 ≠ v1 := hdiff hc02.symm rfl
  have h23 : v2 ≠ v3 := hdiff hc02.symm hc13.symm
  have h25 : v2 ≠ v5 := hdiff hc02.symm hc15.symm
  have h27 : v2 ≠ v7 := hdiff hc02.symm hc17.symm
  have h41 : v4 ≠ v1 := hdiff hc04.symm rfl
  have h43 : v4 ≠ v3 := hdiff hc04.symm hc13.symm
  have h45 : v4 ≠ v5 := hdiff hc04.symm hc15.symm
  have h47 : v4 ≠ v7 := hdiff hc04.symm hc17.symm
  have h61 : v6 ≠ v1 := hdiff hc06.symm rfl
  have h63 : v6 ≠ v3 := hdiff hc06.symm hc13.symm
  have h65 : v6 ≠ v5 := hdiff hc06.symm hc15.symm
  have h67 : v6 ≠ v7 := hdiff hc06.symm hc17.symm
  have hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List V).Nodup := by
    simp [h01, h02, h03, h04, h05, h06, h07,
      h21.symm, h13, h41.symm, h15, h61.symm, h17,
      h23, h24, h25, h26, h27,
      h43.symm, h35, h63.symm, h37,
      h45, h46, h47,
      h65.symm, h57,
      h67]
  have hring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G [v0, v1, v2, v3, v4, v5, v6, v7]
    (by simp) hnd (by simp [e01, e12, e23, e34, e45, e56, e67]) (by simpa using e70)
  simpa using hring

/- ### Part 2: Universal hexagon-collar theorem and order bound 24 ≤ |V| -/

private lemma vt_every_vertex_on_c6 {V : Type} {G : SimpleGraph V}
    (hvt : ∀ x y : V, ∃ g : G ≃g G, g x = y) (hc6 : cycleGraph 6 ⊑ G) :
    ∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v := by
  obtain ⟨c0⟩ := hc6
  intro v
  obtain ⟨g, hgv⟩ := hvt (c0 0) v
  exact ⟨g.toCopy.comp c0, hgv⟩

private lemma hexagon_collar {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (col : V → Bool) (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (c : (cycleGraph 6).Copy G) :
    ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j) := by
  have hc_step : ∀ i : Fin 6, G.Adj (c i) (c (i + 1)) :=
    fun i => c.toHom.map_rel' (fin6_cycle_step i)
  have hc_prev : ∀ i : Fin 6, G.Adj (c i) (c (i + 5)) := by
    intro i
    have h := (hc_step (i + 5)).symm
    rwa [fin6_add_five_add_one i] at h
  -- Color parity along the 6-cycle
  have hcol_c1 : ∀ i : Fin 6, col (c (i + 1)) = !(col (c i)) :=
    fun i => col_eq_not_of_adj hcol (hc_step i).symm
  have hcol_c2 : ∀ i : Fin 6, col (c (i + 2)) = col (c i) := by
    intro i
    have h1 := hcol_c1 (i + 1)
    rw [fin6_add_one_add_one i, hcol_c1 i, Bool.not_not] at h1
    exact h1
  have hcol_c3 : ∀ i : Fin 6, col (c (i + 3)) = !(col (c i)) := by
    intro i
    have h1 := hcol_c1 (i + 2)
    rw [fin6_add_two_add_one i, hcol_c2 i] at h1
    exact h1
  have hcol_c4 : ∀ i : Fin 6, col (c (i + 4)) = col (c i) := by
    intro i
    have h1 := hcol_c1 (i + 3)
    rw [fin6_add_three_add_one i, hcol_c3 i, Bool.not_not] at h1
    exact h1
  have hcol_c5 : ∀ i : Fin 6, col (c (i + 5)) = !(col (c i)) :=
    fun i => col_eq_not_of_adj hcol (hc_prev i).symm
  -- c is an induced 6-cycle in G
  have hc_induced : ∀ i j : Fin 6, G.Adj (c i) (c j) → j = i + 1 ∨ j = i + 5 := by
    intro i j hadj
    rcases fin6_cases_diff i j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hadj (G.loopless.irrefl _)
    · exact Or.inl rfl
    · exact absurd (hcol_c2 i).symm (hcol hadj)
    · exfalso
      apply hc4
      refine OMA.R_Erdos64_erdos_64_R4.square_of_four (hc_step i)
        (by simpa [add_assoc] using hc_step (i + 1))
        (by simpa [add_assoc] using hc_step (i + 2))
        hadj.symm
        (fun h => fin6_ne_add_two i (c.injective h))
        (fun h => fin6_ne_add_two (i + 1) (by simpa [add_assoc] using c.injective h))
    · exact absurd (hcol_c4 i).symm (hcol hadj)
    · exact Or.inr rfl
  -- Unique spoke neighbor w_fn i for each i : Fin 6
  have hw_exists : ∀ i : Fin 6,
      ∃ w_i : V, G.Adj (c i) w_i ∧ w_i ≠ c (i + 1) ∧ w_i ≠ c (i + 5) ∧
        G.neighborFinset (c i) = {c (i + 1), c (i + 5), w_i} := by
    intro i
    have hsub : ({c (i + 1), c (i + 5)} : Finset V) ⊆ G.neighborFinset (c i) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr (hc_step i)
      · exact (G.mem_neighborFinset _ _).mpr (hc_prev i)
    have hne15 : c (i + 1) ≠ c (i + 5) := fun h => fin6_step_ne i (c.injective h)
    have hcard1 : (G.neighborFinset (c i) \ {c (i + 1), c (i + 5)}).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree,
        hdeg (c i), Finset.card_pair hne15]
    obtain ⟨w_i, hw_eq⟩ := Finset.card_eq_one.mp hcard1
    have hw_mem : w_i ∈ G.neighborFinset (c i) \ {c (i + 1), c (i + 5)} := by
      rw [hw_eq]; simp
    have ⟨hwN, hw_not⟩ := Finset.mem_sdiff.mp hw_mem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
    refine ⟨w_i, (G.mem_neighborFinset _ _).mp hwN, hw_not.1, hw_not.2, ?_⟩
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      by_cases hz15 : z ∈ ({c (i + 1), c (i + 5)} : Finset V)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz15
        rcases hz15 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have hz_sdiff : z ∈ G.neighborFinset (c i) \ {c (i + 1), c (i + 5)} :=
          Finset.mem_sdiff.mpr ⟨hz, hz15⟩
        rw [hw_eq, Finset.mem_singleton] at hz_sdiff
        exact Or.inr (Or.inr hz_sdiff)
    · rintro (rfl | rfl | rfl)
      · exact (G.mem_neighborFinset _ _).mpr (hc_step i)
      · exact (G.mem_neighborFinset _ _).mpr (hc_prev i)
      · exact hwN
  let w_fn : Fin 6 → V := fun i => Classical.choose (hw_exists i)
  have hw_adj : ∀ i : Fin 6, G.Adj (c i) (w_fn i) :=
    fun i => (Classical.choose_spec (hw_exists i)).1
  have hw_ne1 : ∀ i : Fin 6, w_fn i ≠ c (i + 1) :=
    fun i => (Classical.choose_spec (hw_exists i)).2.1
  have hw_ne5 : ∀ i : Fin 6, w_fn i ≠ c (i + 5) :=
    fun i => (Classical.choose_spec (hw_exists i)).2.2.1
  -- Disjointness of range c and range w_fn
  have hcw_ne : ∀ i j : Fin 6, c i ≠ w_fn j := by
    intro i j heq
    have hadj : G.Adj (c j) (c i) := heq ▸ hw_adj j
    rcases hc_induced j i hadj with rfl | rfl
    · exact hw_ne1 j heq.symm
    · exact hw_ne5 j heq.symm
  -- Injectivity of w_fn
  have hw_inj : Injective w_fn := by
    intro i j hij
    have hadj_i : G.Adj (c i) (w_fn i) := hw_adj i
    have hadj_j : G.Adj (c j) (w_fn i) := hij ▸ hw_adj j
    have hcol_eq : col (c i) = col (c j) := col_eq_of_adj2 hcol hadj_i hadj_j.symm
    rcases fin6_cases_diff i j with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso; rw [hcol_c1 i] at hcol_eq; exact bool_ne_not_self (col (c i)) hcol_eq
    · exfalso
      apply hc4
      exact OMA.R_Erdos64_erdos_64_R4.square_of_four (hc_step i)
        (by simpa [add_assoc] using hc_step (i + 1)) hadj_j hadj_i.symm
        (fun h => fin6_ne_add_two i (c.injective h))
        (hcw_ne (i + 1) i)
    · exfalso; rw [hcol_c3 i] at hcol_eq; exact bool_ne_not_self (col (c i)) hcol_eq
    · exfalso
      apply hc4
      have hstep4 : G.Adj (c (i + 4)) (c (i + 5)) := by simpa [add_assoc] using hc_step (i + 4)
      have hstep5 : G.Adj (c (i + 5)) (c i) := by
        simpa [fin6_add_five_add_one i] using hc_step (i + 5)
      exact OMA.R_Erdos64_erdos_64_R4.square_of_four hstep4 hstep5 hadj_i hadj_j.symm
        (fun h => fin6_ne_add_two (i + 4) (by simpa [fin6_add_four_add_two i] using c.injective h))
        (hcw_ne (i + 5) i)
    · exfalso; rw [hcol_c5 i] at hcol_eq; exact bool_ne_not_self (col (c i)) hcol_eq
  let w : Fin 6 ↪ V := ⟨w_fn, hw_inj⟩
  -- Color of w i is !(col (c i))
  have hcol_w : ∀ i : Fin 6, col (w i) = !(col (c i)) :=
    fun i => col_eq_not_of_adj hcol (hw_adj i).symm
  -- Every spoke-to-spoke edge is antipodal: j = i + 3
  have hw_chord : ∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3 := by
    intro i j hadj
    rcases fin6_cases_diff i j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hadj (G.loopless.irrefl _)
    · exfalso
      apply hc4
      exact OMA.R_Erdos64_erdos_64_R4.square_of_four (hc_step i) (hw_adj (i + 1))
        hadj.symm (hw_adj i).symm (hcw_ne i (i + 1)) (hcw_ne (i + 1) i)
    · exfalso
      apply hcol hadj
      rw [hcol_w i, hcol_w (i + 2), hcol_c2 i]
    · rfl
    · exfalso
      apply hcol hadj
      rw [hcol_w i, hcol_w (i + 4), hcol_c4 i]
    · exfalso
      apply hc4
      exact OMA.R_Erdos64_erdos_64_R4.square_of_four (hc_prev i) (hw_adj (i + 5))
        hadj.symm (hw_adj i).symm (hcw_ne i (i + 5)) (hcw_ne (i + 5) i)
  -- Helper: adjacent antipodal chords (k, k + 3) and (k + 1, k + 4) create an 8-cycle
  have hno_adj_antipodal : ∀ k : Fin 6,
      G.Adj (w k) (w (k + 3)) → G.Adj (w (k + 1)) (w (k + 4)) → False := by
    intro k hk1 hk2
    obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := fin6_antipodal_distinct k
    apply hc8
    -- 8-cycle: [c k, w k, w (k + 3), c (k + 3), c (k + 4), w (k + 4), w (k + 1), c (k + 1)]
    exact copy_eight_bipartite hcol
      (hw_adj k)
      hk1
      (hw_adj (k + 3)).symm
      (by simpa [add_assoc] using hc_step (k + 3))
      (hw_adj (k + 4))
      hk2.symm
      (hw_adj (k + 1)).symm
      (hc_step k).symm
      -- even positions: c k, w (k + 3), c (k + 4), w (k + 1)
      (hcw_ne k (k + 3))
      (fun h => hd2 (c.injective h))
      (hcw_ne k (k + 1))
      (hcw_ne (k + 4) (k + 3)).symm
      (fun h => hd5 (w.injective h))
      (hcw_ne (k + 4) (k + 1))
      -- odd positions: w k, c (k + 3), w (k + 4), c (k + 1)
      (hcw_ne (k + 3) k).symm
      (fun h => hd2 (w.injective h))
      (hcw_ne (k + 1) k).symm
      (hcw_ne (k + 3) (k + 4))
      (fun h => hd5 (c.injective h))
      (hcw_ne (k + 1) (k + 4)).symm
  -- At most one antipodal chord exists
  have hw_antipodal_uniq : ∀ i j : Fin 6,
      G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3 := by
    intro i j hi hj
    rcases fin6_cases_diff i j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso
      rw [fin6_add_one_add_three i] at hj
      exact hno_adj_antipodal i hi hj
    · exfalso
      rw [fin6_add_two_add_three i] at hj
      have hj' : G.Adj (w (i + 5)) (w (i + 5 + 3)) := by
        rw [fin6_add_five_add_three i]
        exact hj.symm
      have hi' : G.Adj (w (i + 5 + 1)) (w (i + 5 + 4)) := by
        rw [fin6_add_five_add_one i, fin6_add_five_add_four i]
        exact hi
      exact hno_adj_antipodal (i + 5) hj' hi'
    · exact Or.inr rfl
    · exfalso
      rw [fin6_add_four_add_three i] at hj
      exact hno_adj_antipodal i hi hj.symm
    · exfalso
      have hi' : G.Adj (w (i + 5 + 1)) (w (i + 5 + 4)) := by
        rw [fin6_add_five_add_one i, fin6_add_five_add_four i]
        exact hi
      exact hno_adj_antipodal (i + 5) hj hi'
  -- Helper: external vertex u adjacent to w k and w (k + 2) creates an 8-cycle
  have hno_ext_add2 : ∀ (u : V) (hu_c : ∀ l, u ≠ c l) (hu_w : ∀ l, u ≠ w l) (k : Fin 6),
      G.Adj u (w k) → G.Adj u (w (k + 2)) → False := by
    intro u hu_c hu_w k huk huk2
    obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10⟩ := fin6_arc5_distinct k
    apply hc8
    -- 8-cycle: [u, w k, c k, c (k + 5), c (k + 4), c (k + 3), c (k + 2), w (k + 2)]
    exact copy_eight_bipartite hcol
      huk
      (hw_adj k).symm
      (hc_prev k)
      (by simpa [add_assoc] using (hc_step (k + 4)).symm)
      (by simpa [add_assoc] using (hc_step (k + 3)).symm)
      (by simpa [add_assoc] using (hc_step (k + 2)).symm)
      (hw_adj (k + 2))
      huk2.symm
      -- even positions: u, c k, c (k + 4), c (k + 2)
      (hu_c k)
      (hu_c (k + 4))
      (hu_c (k + 2))
      (fun h => ha2 (c.injective h))
      (fun h => ha4 (c.injective h))
      (fun h => ha9 (c.injective h))
      -- odd positions: w k, c (k + 5), c (k + 3), w (k + 2)
      (hcw_ne (k + 5) k).symm
      (hcw_ne (k + 3) k).symm
      (fun h => ha4 (w.injective h))
      (fun h => ha6 (c.injective h))
      (hcw_ne (k + 5) (k + 2))
      (hcw_ne (k + 3) (k + 2))
  -- Every external vertex has at most 1 spoke neighbor
  have hu_spoke_uniq : ∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
      ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j := by
    intro u hu_c hu_w i j hui huj
    have hcol_eq : col (w i) = col (w j) := col_eq_of_adj2 hcol hui.symm huj
    have hcol_c_eq : col (c i) = col (c j) := by
      have h1 := hcol_w i
      have h2 := hcol_w j
      rw [h1, h2] at hcol_eq
      exact Bool.not_inj hcol_eq
    rcases fin6_cases_diff i j with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso; rw [hcol_c1 i] at hcol_c_eq; exact bool_ne_not_self (col (c i)) hcol_c_eq
    · exfalso; exact hno_ext_add2 u hu_c hu_w i hui huj
    · exfalso; rw [hcol_c3 i] at hcol_c_eq; exact bool_ne_not_self (col (c i)) hcol_c_eq
    · exfalso
      have hui' : G.Adj u (w (i + 4 + 2)) := by
        rw [fin6_add_four_add_two i]
        exact hui
      exact hno_ext_add2 u hu_c hu_w (i + 4) huj hui'
    · exfalso; rw [hcol_c5 i] at hcol_c_eq; exact bool_ne_not_self (col (c i)) hcol_c_eq
  exact ⟨w, hcw_ne, hw_adj, hw_chord, hw_antipodal_uniq, hu_spoke_uniq⟩

private lemma hexagon_order_ge_24 {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (heven : Even (Fintype.card V))
    (h2p : ∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p)
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hcw_ne : ∀ i j, c i ≠ w j)
    (hw_adj : ∀ i, G.Adj (c i) (w i))
    (hw_chord : ∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3)
    (hw_antipodal_uniq : ∀ i j : Fin 6,
      G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3)
    (hu_spoke_uniq : ∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
      ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j) :
    24 ≤ Fintype.card V := by
  have hc_step : ∀ i : Fin 6, G.Adj (c i) (c (i + 1)) :=
    fun i => c.toHom.map_rel' (fin6_cycle_step i)
  have hc_prev : ∀ i : Fin 6, G.Adj (c i) (c (i + 5)) := by
    intro i
    have h := (hc_step (i + 5)).symm
    rwa [fin6_add_five_add_one i] at h
  -- Exact neighborhood of c j is {c (j + 1), c (j + 5), w j}
  have hc_nb_eq : ∀ j : Fin 6, G.neighborFinset (c j) = {c (j + 1), c (j + 5), w j} := by
    intro j
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr (hc_step j)
      · exact (G.mem_neighborFinset _ _).mpr (hc_prev j)
      · exact (G.mem_neighborFinset _ _).mpr (hw_adj j)
    · have hne15 : c (j + 1) ≠ c (j + 5) := fun h => fin6_step_ne j (c.injective h)
      rw [card_neighborFinset_eq_degree, hdeg (c j),
        Finset.card_insert_of_notMem (by simp [hne15, hcw_ne (j + 1) j]),
        Finset.card_pair (hcw_ne (j + 5) j)]
  -- Only c i in range c is adjacent to w i
  have hw_c_uniq : ∀ i j : Fin 6, G.Adj (w i) (c j) → j = i := by
    intro i j hadj
    have hmem : w i ∈ G.neighborFinset (c j) := (G.mem_neighborFinset _ _).mpr hadj.symm
    rw [hc_nb_eq j] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact absurd h.symm (hcw_ne (j + 1) i)
    · exact absurd h.symm (hcw_ne (j + 5) i)
    · exact (w.injective h).symm
  let C : Finset V := Finset.univ.image c
  let W : Finset V := Finset.univ.image w
  let U : Finset V := Finset.univ \ (C ∪ W)
  have hC_card : C.card = 6 := by
    have hcinj : Injective (fun i : Fin 6 => c i) := fun _ _ h => c.injective h
    change (Finset.univ.image (fun i : Fin 6 => c i)).card = 6
    rw [Finset.card_image_of_injective _ hcinj, Finset.card_univ, Fintype.card_fin]
  have hW_card : W.card = 6 := by
    have hwinj : Injective (fun i : Fin 6 => w i) := fun _ _ h => w.injective h
    change (Finset.univ.image (fun i : Fin 6 => w i)).card = 6
    rw [Finset.card_image_of_injective _ hwinj, Finset.card_univ, Fintype.card_fin]
  have hCW_disj : Disjoint C W := by
    refine Finset.disjoint_left.mpr (fun v hvC hvW => ?_)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvC
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hvW
    exact hcw_ne i j heq.symm
  have hCW_card : (C ∪ W).card = 12 := by
    rw [Finset.card_union_of_disjoint hCW_disj, hC_card, hW_card]
  have hV_split : Fintype.card V = 12 + U.card := by
    have hs : (C ∪ W) ∪ U = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hd : Disjoint (C ∪ W) U := disjoint_sdiff_self_right
    calc Fintype.card V = (Finset.univ : Finset V).card := rfl
      _ = ((C ∪ W) ∪ U).card := by rw [← hs]
      _ = (C ∪ W).card + U.card := Finset.card_union_of_disjoint hd
      _ = 12 + U.card := by rw [hCW_card]
  -- Every neighbor of w i other than c i and w (i + 3) lies in U
  have hw_rem_sub : ∀ i : Fin 6,
      ((G.neighborFinset (w i)).erase (c i)).erase (w (i + 3)) ⊆
        U.filter (fun u => G.Adj (w i) u) := by
    intro i z hz
    have ⟨hz_ne_w3, hz1⟩ := Finset.mem_erase.mp hz
    have ⟨hz_ne_ci, hzN⟩ := Finset.mem_erase.mp hz1
    have hadj : G.Adj (w i) z := (G.mem_neighborFinset _ _).mp hzN
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hadj⟩
    rw [Finset.mem_union]
    rintro (hzC | hzW)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzC
      exact hz_ne_ci (congrArg c (hw_c_uniq i j hadj))
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzW
      exact hz_ne_w3 (congrArg w (hw_chord i j hadj))
  have hw_erase_ci_card : ∀ i : Fin 6, ((G.neighborFinset (w i)).erase (c i)).card = 2 := by
    intro i
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (hw_adj i).symm),
      card_neighborFinset_eq_degree, hdeg (w i)]
  have hw_degU_ge1 : ∀ i : Fin 6, 1 ≤ (U.filter (fun u => G.Adj (w i) u)).card := by
    intro i
    have hle := Finset.card_le_card (hw_rem_sub i)
    have herase : 1 ≤ (((G.neighborFinset (w i)).erase (c i)).erase (w (i + 3))).card := by
      have hsub := Finset.card_erase_le (s := (G.neighborFinset (w i)).erase (c i)) (a := w (i + 3))
      by_cases hm : w (i + 3) ∈ (G.neighborFinset (w i)).erase (c i)
      · rw [Finset.card_erase_of_mem hm, hw_erase_ci_card i]
      · rw [Finset.erase_eq_of_notMem hm, hw_erase_ci_card i]
        omega
    omega
  have hw_degU_ge2 : ∀ i : Fin 6, ¬ G.Adj (w i) (w (i + 3)) →
      2 ≤ (U.filter (fun u => G.Adj (w i) u)).card := by
    intro i hnadj
    have hle := Finset.card_le_card (hw_rem_sub i)
    have hnot : w (i + 3) ∉ (G.neighborFinset (w i)).erase (c i) := by
      intro hm
      exact hnadj ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hm).2)
    rw [Finset.erase_eq_of_notMem hnot, hw_erase_ci_card i] at hle
    exact hle
  -- Lower bound 10 on total W-to-U edges
  have hlow10 : 10 ≤ ∑ i : Fin 6, (U.filter (fun u => G.Adj (w i) u)).card := by
    by_cases hex : ∃ i0 : Fin 6, G.Adj (w i0) (w (i0 + 3))
    · obtain ⟨i0, hi0⟩ := hex
      let P : Finset (Fin 6) := {i0, i0 + 3}
      let Q : Finset (Fin 6) := Finset.univ \ P
      have hP_card : P.card = 2 := Finset.card_pair (fin6_ne_add_three i0)
      have hPQ_disj : Disjoint P Q := disjoint_sdiff_self_right
      have hPQ_union : P ∪ Q = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hQ_card : Q.card = 4 := by
        have h6 : (P ∪ Q).card = 6 := by rw [hPQ_union, Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_union_of_disjoint hPQ_disj, hP_card] at h6
        omega
      have hsumP : 2 ≤ ∑ i ∈ P, (U.filter (fun u => G.Adj (w i) u)).card := by
        calc 2 = ∑ _i ∈ P, 1 := by rw [Finset.sum_const, smul_eq_mul, hP_card]
          _ ≤ ∑ i ∈ P, (U.filter (fun u => G.Adj (w i) u)).card :=
            Finset.sum_le_sum (fun i _ => hw_degU_ge1 i)
      have hsumQ : 8 ≤ ∑ i ∈ Q, (U.filter (fun u => G.Adj (w i) u)).card := by
        calc 8 = ∑ _i ∈ Q, 2 := by rw [Finset.sum_const, smul_eq_mul, hQ_card]
          _ ≤ ∑ i ∈ Q, (U.filter (fun u => G.Adj (w i) u)).card := by
            refine Finset.sum_le_sum (fun i hiQ => hw_degU_ge2 i (fun hadj => ?_))
            have hnotP : i ∉ P := (Finset.mem_sdiff.mp hiQ).2
            rcases hw_antipodal_uniq i0 i hi0 hadj with rfl | rfl
            · exact hnotP (by simp [P])
            · exact hnotP (by simp [P])
      have htot : ∑ i : Fin 6, (U.filter (fun u => G.Adj (w i) u)).card =
          (∑ i ∈ P, (U.filter (fun u => G.Adj (w i) u)).card) +
          (∑ i ∈ Q, (U.filter (fun u => G.Adj (w i) u)).card) := by
        rw [← hPQ_union, Finset.sum_union hPQ_disj]
      omega
    · push Not at hex
      have h12 : 12 ≤ ∑ i : Fin 6, (U.filter (fun u => G.Adj (w i) u)).card := by
        calc 12 = ∑ _i : Fin 6, 2 := by simp
          _ ≤ ∑ i : Fin 6, (U.filter (fun u => G.Adj (w i) u)).card :=
            Finset.sum_le_sum (fun i _ => hw_degU_ge2 i (hex i))
      omega
  -- Upper bound U.card on total W-to-U edges via external spoke degree ≤ 1
  have huppU : ∑ i : Fin 6, (U.filter (fun u => G.Adj (w i) u)).card ≤ U.card := by
    have hswap : ∑ i : Fin 6, (U.filter (fun u => G.Adj (w i) u)).card =
        ∑ u ∈ U, (Finset.univ.filter (fun i : Fin 6 => G.Adj u (w i))).card := by
      calc ∑ i : Fin 6, (U.filter (fun u => G.Adj (w i) u)).card
          = ∑ i : Fin 6, ∑ u ∈ U, (if G.Adj (w i) u then 1 else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
        _ = ∑ u ∈ U, ∑ i : Fin 6, (if G.Adj (w i) u then 1 else 0) := Finset.sum_comm
        _ = ∑ u ∈ U, ∑ i : Fin 6, (if G.Adj u (w i) then 1 else 0) :=
            Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun i _ => by
              simp only [G.adj_comm]))
        _ = ∑ u ∈ U, (Finset.univ.filter (fun i : Fin 6 => G.Adj u (w i))).card :=
            Finset.sum_congr rfl (fun _ _ => (Finset.card_filter _ _).symm)
    rw [hswap]
    calc ∑ u ∈ U, (Finset.univ.filter (fun i : Fin 6 => G.Adj u (w i))).card
        ≤ ∑ _u ∈ U, 1 := by
          refine Finset.sum_le_sum (fun u huU => Finset.card_le_one.mpr ?_)
          have hnotCW : u ∉ C ∪ W := (Finset.mem_sdiff.mp huU).2
          have hu_c : ∀ i : Fin 6, u ≠ c i := fun i h =>
            hnotCW (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩))
          have hu_w : ∀ i : Fin 6, u ≠ w i := fun i h =>
            hnotCW (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩))
          intro i hi j hj
          exact hu_spoke_uniq u hu_c hu_w i j (Finset.mem_filter.mp hi).2
            (Finset.mem_filter.mp hj).2
      _ = U.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hge22 : 22 ≤ Fintype.card V := by omega
  have hne22 : Fintype.card V ≠ 22 := h2p 11 prime_11
  obtain ⟨m, hm⟩ := heven
  omega

/- ### Part 3: Depth-4 monochromatic Moore bound 66 ≤ |V| for bipartite girth-≥-10 graphs -/

private lemma two_other_neighbors {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ z, G.degree z = 3) {p v : V} (hpv : G.Adj p v) :
    ∃ f : Bool → V, (∀ bit, G.Adj v (f bit)) ∧ (∀ bit, f bit ≠ p) ∧ f false ≠ f true := by
  have hcard : ((G.neighborFinset v).erase p).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v p).mpr hpv.symm),
      card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard
  have ha : a ≠ p ∧ a ∈ G.neighborFinset v := Finset.mem_erase.mp (by rw [heq]; simp)
  have hb : b ≠ p ∧ b ∈ G.neighborFinset v := Finset.mem_erase.mp (by rw [heq]; simp)
  refine ⟨fun bit => if bit then b else a, ?_, ?_, hab⟩
  · intro bit
    cases bit
    · exact (G.mem_neighborFinset v a).mp ha.2
    · exact (G.mem_neighborFinset v b).mp hb.2
  · intro bit
    cases bit
    · exact ha.1
    · exact hb.1

private lemma girth10_order_ge_66 {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ z, G.degree z = 3)
    (col : V → Bool) (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc6 : ¬ cycleGraph 6 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (heven : Even (Fintype.card V))
    (hpow : ∀ k : ℕ, Fintype.card V ≠ 2 ^ k)
    (h2p : ∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) :
    66 ≤ Fintype.card V := by
  let A : Finset V := Finset.univ.filter (fun v : V => col v = false)
  have hbal : Fintype.card V = 2 * A.card := bipartite_cubic_balanced hdeg col hcol
  -- Pick a root x ∈ A (since |V| ≥ 2 and |V| = 2 * A.card, A is nonempty)
  have hA_pos : 0 < A.card := by
    obtain ⟨v0⟩ := hconn.nonempty
    have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v0⟩
    omega
  obtain ⟨x, hxA⟩ := Finset.card_pos.mp hA_pos
  have hx_col : col x = false := (Finset.mem_filter.mp hxA).2
  -- Layer 1: 3 neighbors u : Fin 3 → V of x
  have hcard_nx : (G.neighborFinset x).card = 3 := by
    rw [card_neighborFinset_eq_degree, hdeg x]
  obtain ⟨u0, u1, u2, hu01, hu02, hu12, hNx⟩ := Finset.card_eq_three.mp hcard_nx
  let u : Fin 3 → V := fun i => if i = 0 then u0 else if i = 1 then u1 else u2
  have hu_adj : ∀ i : Fin 3, G.Adj x (u i) := by
    intro i
    have hm : u i ∈ G.neighborFinset x := by
      rw [hNx]
      rcases fin3_cases i with rfl | rfl | rfl <;> simp [u]
    exact (G.mem_neighborFinset x (u i)).mp hm
  have hu_inj : Injective u := by
    intro i j hij
    rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [u, ↓reduceIte] at hij ⊢
    · exact absurd hij hu01
    · exact absurd hij hu02
    · exact absurd hij.symm hu01
    · exact absurd hij hu12
    · exact absurd hij.symm hu02
    · exact absurd hij.symm hu12
  -- Layer 2: s : Fin 3 → Bool → V
  let s : Fin 3 → Bool → V := fun i => Classical.choose (two_other_neighbors hdeg (hu_adj i))
  have hs_adj : ∀ i bit1, G.Adj (u i) (s i bit1) :=
    fun i => (Classical.choose_spec (two_other_neighbors hdeg (hu_adj i))).1
  have hs_ne_x : ∀ i bit1, s i bit1 ≠ x :=
    fun i => (Classical.choose_spec (two_other_neighbors hdeg (hu_adj i))).2.1
  have hs_sib_ne : ∀ i, s i false ≠ s i true :=
    fun i => (Classical.choose_spec (two_other_neighbors hdeg (hu_adj i))).2.2
  -- Layer 3: b : Fin 3 → Bool → Bool → V
  let b : Fin 3 → Bool → Bool → V :=
    fun i bit1 => Classical.choose (two_other_neighbors hdeg (hs_adj i bit1))
  have hb_adj : ∀ i bit1 bit2, G.Adj (s i bit1) (b i bit1 bit2) :=
    fun i bit1 => (Classical.choose_spec (two_other_neighbors hdeg (hs_adj i bit1))).1
  have hb_ne_u : ∀ i bit1 bit2, b i bit1 bit2 ≠ u i :=
    fun i bit1 => (Classical.choose_spec (two_other_neighbors hdeg (hs_adj i bit1))).2.1
  have hb_sib_ne : ∀ i bit1, b i bit1 false ≠ b i bit1 true :=
    fun i bit1 => (Classical.choose_spec (two_other_neighbors hdeg (hs_adj i bit1))).2.2
  -- Layer 4: a : Fin 3 → Bool → Bool → Bool → V
  let a : Fin 3 → Bool → Bool → Bool → V :=
    fun i bit1 bit2 => Classical.choose (two_other_neighbors hdeg (hb_adj i bit1 bit2))
  have ha_adj : ∀ i bit1 bit2 bit3, G.Adj (b i bit1 bit2) (a i bit1 bit2 bit3) :=
    fun i bit1 bit2 => (Classical.choose_spec (two_other_neighbors hdeg (hb_adj i bit1 bit2))).1
  have ha_ne_s : ∀ i bit1 bit2 bit3, a i bit1 bit2 bit3 ≠ s i bit1 :=
    fun i bit1 bit2 => (Classical.choose_spec (two_other_neighbors hdeg (hb_adj i bit1 bit2))).2.1
  have ha_sib_ne : ∀ i bit1 bit2, a i bit1 bit2 false ≠ a i bit1 bit2 true :=
    fun i bit1 bit2 => (Classical.choose_spec (two_other_neighbors hdeg (hb_adj i bit1 bit2))).2.2
  -- Helper for Bool distinctness
  have hbool_ne : ∀ {f : Bool → V}, f false ≠ f true → ∀ bit bit', bit ≠ bit' → f bit ≠ f bit' := by
    intro f hft bit bit' hne
    cases bit <;> cases bit'
    · exact absurd rfl hne
    · exact hft
    · exact hft.symm
    · exact absurd rfl hne
  -- Color of s and a is false (they lie in A)
  have hs_col : ∀ i bit1, col (s i bit1) = false := by
    intro i bit1
    rw [← col_eq_of_adj2 hcol (hu_adj i) (hs_adj i bit1), hx_col]
  have ha_col : ∀ i bit1 bit2 bit3, col (a i bit1 bit2 bit3) = false := by
    intro i bit1 bit2 bit3
    rw [← col_eq_of_adj2 hcol (hb_adj i bit1 bit2) (ha_adj i bit1 bit2 bit3), hs_col i bit1]
  -- 1. Injectivity of Layer 2: s i bit1 = s j bit1' → i = j ∧ bit1 = bit1'
  have hs_inj : ∀ i bit1 j bit1', s i bit1 = s j bit1' → i = j ∧ bit1 = bit1' := by
    intro i bit1 j bit1' heq
    by_cases hij : i = j
    · subst hij
      refine ⟨rfl, ?_⟩
      by_contra hne
      exact hbool_ne (hs_sib_ne i) bit1 bit1' hne heq
    · exfalso
      apply hc4
      exact OMA.R_Erdos64_erdos_64_R4.square_of_four (hu_adj i) (hs_adj i bit1)
        (heq ▸ (hs_adj j bit1').symm) (hu_adj j).symm
        (hs_ne_x i bit1).symm (fun h => hij (hu_inj h))
  -- 2. Layer 3 avoids all of Layer 1: b i bit1 bit2 ≠ u j
  have hb_ne_all_u : ∀ i bit1 bit2 j, b i bit1 bit2 ≠ u j := by
    intro i bit1 bit2 j heq
    by_cases hij : i = j
    · subst hij
      exact hb_ne_u i bit1 bit2 heq
    · apply hc4
      exact OMA.R_Erdos64_erdos_64_R4.square_of_four (hu_adj i) (hs_adj i bit1)
        (heq ▸ hb_adj i bit1 bit2) (hu_adj j).symm
        (hs_ne_x i bit1).symm (fun h => hij (hu_inj h))
  -- 3. Injectivity of Layer 3: b i bit1 bit2 = b j bit1' bit2' → i = j ∧ bit1 = bit1' ∧ bit2 = bit2'
  have hb_inj : ∀ i bit1 bit2 j bit1' bit2',
      b i bit1 bit2 = b j bit1' bit2' → i = j ∧ bit1 = bit1' ∧ bit2 = bit2' := by
    intro i bit1 bit2 j bit1' bit2' heq
    by_cases hij : i = j
    · subst hij
      by_cases hb1 : bit1 = bit1'
      · subst hb1
        refine ⟨rfl, rfl, ?_⟩
        by_contra hb2
        exact hbool_ne (hb_sib_ne i bit1) bit2 bit2' hb2 heq
      · exfalso
        apply hc4
        exact OMA.R_Erdos64_erdos_64_R4.square_of_four (hs_adj i bit1) (hb_adj i bit1 bit2)
          (heq ▸ (hb_adj i bit1' bit2').symm) (hs_adj i bit1').symm
          (hb_ne_u i bit1 bit2).symm (hbool_ne (hs_sib_ne i) bit1 bit1' hb1)
    · exfalso
      apply hc6
      -- 6-cycle: [x, u i, s i bit1, b i bit1 bit2, s j bit1', u j]
      exact copy_six_bipartite hcol
        (hu_adj i)
        (hs_adj i bit1)
        (hb_adj i bit1 bit2)
        (heq ▸ (hb_adj j bit1' bit2').symm)
        (hs_adj j bit1').symm
        (hu_adj j).symm
        (hs_ne_x i bit1).symm
        (hs_ne_x j bit1').symm
        (fun h => hij (hs_inj i bit1 j bit1' h).1)
        (hb_ne_u i bit1 bit2).symm
        (fun h => hij (hu_inj h))
        (heq ▸ hb_ne_u j bit1' bit2')
  -- 4. Layer 4 avoids x
  have ha_ne_x : ∀ i bit1 bit2 bit3, a i bit1 bit2 bit3 ≠ x := by
    intro i bit1 bit2 bit3 heq
    apply hc4
    exact OMA.R_Erdos64_erdos_64_R4.square_of_four (hu_adj i) (hs_adj i bit1)
      (hb_adj i bit1 bit2) (heq ▸ ha_adj i bit1 bit2 bit3)
      (hs_ne_x i bit1).symm (hb_ne_u i bit1 bit2).symm
  -- 5. Layer 4 avoids all of Layer 2: a i bit1 bit2 bit3 ≠ s j bit0
  have ha_ne_all_s : ∀ i bit1 bit2 bit3 j bit0, a i bit1 bit2 bit3 ≠ s j bit0 := by
    intro i bit1 bit2 bit3 j bit0 heq
    by_cases hij : i = j
    · subst hij
      by_cases hb0 : bit1 = bit0
      · subst hb0
        exact ha_ne_s i bit1 bit2 bit3 heq
      · apply hc4
        exact OMA.R_Erdos64_erdos_64_R4.square_of_four (hs_adj i bit1) (hb_adj i bit1 bit2)
          (heq ▸ ha_adj i bit1 bit2 bit3) (hs_adj i bit0).symm
          (hb_ne_u i bit1 bit2).symm (hbool_ne (hs_sib_ne i) bit1 bit0 hb0)
    · apply hc6
      -- 6-cycle: [x, u i, s i bit1, b i bit1 bit2, s j bit0, u j]
      exact copy_six_bipartite hcol
        (hu_adj i)
        (hs_adj i bit1)
        (hb_adj i bit1 bit2)
        (heq ▸ ha_adj i bit1 bit2 bit3)
        (hs_adj j bit0).symm
        (hu_adj j).symm
        (hs_ne_x i bit1).symm
        (hs_ne_x j bit0).symm
        (fun h => hij (hs_inj i bit1 j bit0 h).1)
        (hb_ne_u i bit1 bit2).symm
        (fun h => hij (hu_inj h))
        (hb_ne_all_u i bit1 bit2 j)
  -- 6. Injectivity of Layer 4: a i bit1 bit2 bit3 = a j bit1' bit2' bit3'
  have ha_inj : ∀ i bit1 bit2 bit3 j bit1' bit2' bit3',
      a i bit1 bit2 bit3 = a j bit1' bit2' bit3' →
        i = j ∧ bit1 = bit1' ∧ bit2 = bit2' ∧ bit3 = bit3' := by
    intro i bit1 bit2 bit3 j bit1' bit2' bit3' heq
    by_cases hij : i = j
    · subst hij
      by_cases hb1 : bit1 = bit1'
      · subst hb1
        by_cases hb2 : bit2 = bit2'
        · subst hb2
          refine ⟨rfl, rfl, rfl, ?_⟩
          by_contra hb3
          exact hbool_ne (ha_sib_ne i bit1 bit2) bit3 bit3' hb3 heq
        · exfalso
          apply hc4
          exact OMA.R_Erdos64_erdos_64_R4.square_of_four (hb_adj i bit1 bit2)
            (ha_adj i bit1 bit2 bit3) (heq ▸ (ha_adj i bit1 bit2' bit3').symm)
            (hb_adj i bit1 bit2').symm
            (ha_ne_s i bit1 bit2 bit3).symm
            (hbool_ne (hb_sib_ne i bit1) bit2 bit2' hb2)
      · exfalso
        apply hc6
        -- 6-cycle: [u i, s i bit1, b i bit1 bit2, a i bit1 bit2 bit3, b i bit1' bit2', s i bit1']
        exact copy_six_bipartite hcol
          (hs_adj i bit1)
          (hb_adj i bit1 bit2)
          (ha_adj i bit1 bit2 bit3)
          (heq ▸ (ha_adj i bit1' bit2' bit3').symm)
          (hb_adj i bit1' bit2').symm
          (hs_adj i bit1').symm
          (hb_ne_u i bit1 bit2).symm
          (hb_ne_u i bit1' bit2').symm
          (fun h => hb1 (hb_inj i bit1 bit2 i bit1' bit2' h).2.1)
          (ha_ne_s i bit1 bit2 bit3).symm
          (hbool_ne (hs_sib_ne i) bit1 bit1' hb1)
          (heq ▸ ha_ne_s i bit1' bit2' bit3')
    · exfalso
      apply hc8
      -- 8-cycle: [x, u i, s i bit1, b i bit1 bit2, a i bit1 bit2 bit3,
      --           b j bit1' bit2', s j bit1', u j]
      exact copy_eight_bipartite hcol
        (hu_adj i)
        (hs_adj i bit1)
        (hb_adj i bit1 bit2)
        (ha_adj i bit1 bit2 bit3)
        (heq ▸ (ha_adj j bit1' bit2' bit3').symm)
        (hb_adj j bit1' bit2').symm
        (hs_adj j bit1').symm
        (hu_adj j).symm
        -- even positions: x, s i bit1, a i bit1 bit2 bit3, s j bit1'
        (hs_ne_x i bit1).symm
        (ha_ne_x i bit1 bit2 bit3).symm
        (hs_ne_x j bit1').symm
        (ha_ne_s i bit1 bit2 bit3).symm
        (fun h => hij (hs_inj i bit1 j bit1' h).1)
        (heq ▸ ha_ne_s j bit1' bit2' bit3')
        -- odd positions: u i, b i bit1 bit2, b j bit1' bit2', u j
        (hb_ne_u i bit1 bit2).symm
        (hb_ne_all_u j bit1' bit2' i).symm
        (fun h => hij (hu_inj h))
        (fun h => hij (hb_inj i bit1 bit2 j bit1' bit2' h).1)
        (hb_ne_all_u i bit1 bit2 j)
        (hb_ne_u j bit1' bit2')
  -- Combine all 31 monochromatic vertices into an injection into A
  let treeMap : Unit ⊕ (Fin 3 × Bool) ⊕ (Fin 3 × Bool × Bool × Bool) → V := fun t =>
    match t with
    | Sum.inl _ => x
    | Sum.inr (Sum.inl p) => s p.1 p.2
    | Sum.inr (Sum.inr q) => a q.1 q.2.1 q.2.2.1 q.2.2.2
  have htree_mem : ∀ t, treeMap t ∈ A := by
    rintro (⟨⟩ | ⟨i, bit1⟩ | ⟨i, bit1, bit2, bit3⟩)
    · exact hxA
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_col i bit1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_col i bit1 bit2 bit3⟩
  have htree_inj : Injective treeMap := by
    rintro (⟨⟩ | ⟨i, bit1⟩ | ⟨i, bit1, bit2, bit3⟩)
      (⟨⟩ | ⟨j, bit1'⟩ | ⟨j, bit1', bit2', bit3'⟩) heq
    · rfl
    · exact absurd heq.symm (hs_ne_x j bit1')
    · exact absurd heq.symm (ha_ne_x j bit1' bit2' bit3')
    · exact absurd heq (hs_ne_x i bit1)
    · obtain ⟨rfl, rfl⟩ := hs_inj i bit1 j bit1' heq
      rfl
    · exact absurd heq.symm (ha_ne_all_s j bit1' bit2' bit3' i bit1)
    · exact absurd heq (ha_ne_x i bit1 bit2 bit3)
    · exact absurd heq (ha_ne_all_s i bit1 bit2 bit3 j bit1')
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := ha_inj i bit1 bit2 bit3 j bit1' bit2' bit3' heq
      rfl
  have hA_ge31 : 31 ≤ A.card := by
    have hsub : Finset.univ.image treeMap ⊆ A := by
      intro z hz
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
      exact htree_mem t
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ htree_inj, Finset.card_univ, card_tree31] at hle
    exact hle
  have hge62 : 62 ≤ Fintype.card V := by omega
  have hne62 : Fintype.card V ≠ 62 := h2p 31 prime_31
  have hne64 : Fintype.card V ≠ 64 := hpow 6
  obtain ⟨m, hm⟩ := heven
  omega

end StructuralProofs

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H2_R1.H1 := by
  intro h1 h2 V G _ _ hconn hnobr hdeg hvt hbip hc4 hc8 heven hge18 hpow h2p hinv
  obtain ⟨col, hcol⟩ := exists_bool_coloring hbip
  have hnoodd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G :=
    fun m hm => no_odd_cycle_of_bipartite col hcol m hm
  by_cases hc6 : cycleGraph 6 ⊑ G
  · have hvt_c6 : ∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v :=
      vt_every_vertex_on_c6 hvt hc6
    have hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
        (∀ i j, c i ≠ w j) ∧
        (∀ i, G.Adj (c i) (w i)) ∧
        (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
        (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
        (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
          ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j) :=
      fun c => hexagon_collar hdeg col hcol hc4 hc8 c
    obtain ⟨c0⟩ := id hc6
    obtain ⟨w0, hcw0, hwadj0, hwch0, hwant0, husp0⟩ := hcollar c0
    have hge24 : 24 ≤ Fintype.card V :=
      hexagon_order_ge_24 hdeg heven h2p c0 w0 hcw0 hwadj0 hwch0 hwant0 husp0
    exact h1 V G hconn hnobr hdeg hvt hbip hnoodd hc4 hc6 hc8 hvt_c6 hcollar heven hge24 hpow h2p hinv
  · have hge66 : 66 ≤ Fintype.card V :=
      girth10_order_ge_66 hconn hdeg col hcol hc4 hc6 hc8 heven hpow h2p
    exact h2 V G hconn hnobr hdeg hvt hbip hnoodd hc4 hc6 hc8 heven hge66 hpow h2p hinv

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1
