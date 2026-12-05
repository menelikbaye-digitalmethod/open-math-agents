import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1
import Mathlib

/-!
# Girth-stratified extremal reduction of the cubic girth-at-least-5 branch of Erdős Problem 64

Step `H1` of `Erdos64.erdos_64.R2.H1.R1` concerns connected cubic graphs `G` on `Fin n` of
even order `n ≥ 14`, girth at least `5` (triangle-free and at-most-one common neighbor), no
`8`-cycle (`¬ cycleGraph 8 ⊑ G`), and radius at least `3`.

This reduction proves four unconditional extremal theorems in Lean 4 and decomposes the
branch into three sharp girth regimes (`H1`: girth `5`, `H2`: girth `6`, `H3`: girth `≥ 7`):

1. **Pentagon-collar structure theorem (`pentagon_collar`)**: every `5`-cycle `c` in a cubic
   girth-`≥ 5` `C8`-free graph admits a canonical `5`-vertex spoke collar `w : Fin 5 ↪ Fin n`
   disjoint from `c`, with no consecutive spoke edges (`¬ G.Adj (w i) (w (i + 1))`), at most
   one internal spoke chord (`G.Adj (w i) (w (i + 2))` determines `i` uniquely), and at most
   two spoke neighbors (`|N(u) ∩ range w| ≤ 2`) for every external vertex `u`.
2. **Complete elimination of order `n = 14` (`16 ≤ n`)**:
   - When `cycleGraph 5 ⊑ G`, double-counting between the `5`-spoke collar `W` and the
     `4`-vertex exterior `U` at `n = 14` forces `|N(u) ∩ W| = 2` and `deg_U(u) = 1` for every
     `u ∈ U`; across any edge `u₁ ~ u₂` in `U`, their disjoint non-consecutive spoke pairs in
     `Fin 5` contain an index `i` and `i + 3`, tracing an explicit `8`-cycle (`pentagon_fourteen_has_c8`).
   - When `¬ cycleGraph 5 ⊑ G`, the `6`-vertex second sphere `S₂(x)` is independent and sends
     `12` edges to the `4`-vertex exterior `R`, forcing `deg_R(y) = 0` on `R`; any two distinct
     vertices of `R` then trace an explicit `8`-cycle (`girth6_fourteen_has_c8`).
   Combined with `Even n`, this upgrades `14 ≤ n` to `16 ≤ n` across all branches.
3. **Hexagon-free (`girth ≥ 7`) Moore bound (`22 ≤ n`)**: when `¬ cycleGraph 5 ⊑ G` and
   `¬ cycleGraph 6 ⊑ G`, `S₂(x)` is independent (`12` outgoing edges) and every `y ∈ R(x)` has
   at most `1` neighbor in `S₂(x)`, forcing `12 ≤ |R(x)| = n - 10`, hence `22 ≤ n`.
4. **Elimination of the `22`-vertex Moore equality case (`24 ≤ n` for `girth ≥ 7`)**: at
   `n = 22`, equality forces `G[R(x)]` to be `2`-regular on `12` vertices; since every cycle in
   `G[R(x)]` has length at least `7` and `7 + 7 > 12`, `G[R(x)]` is a single `12`-cycle, on
   which the chord-distance constraints excluding `C3, C4, C5, C6, C8` across a sibling pair
   `{a₁, b₁} = N(u₁) \ {x}` are unsatisfiable (`cubic_moore22_has_c8`), forcing `24 ≤ n`.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1

open SimpleGraph Finset

/-- Pentagon branch (`girth = 5`): connected cubic graphs of even order `n ≥ 16` containing a
`5`-cycle, with girth `5`, no `8`-cycle, radius at least `3`, and the pentagon-collar invariant
at every `5`-cycle. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    cycleGraph 5 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    (∀ c : (cycleGraph 5).Copy G, ∃ w : Fin 5 ↪ Fin n,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i, ¬ G.Adj (w i) (w (i + 1))) ∧
      (∀ i j : Fin 5, G.Adj (w i) (w (i + 2)) → G.Adj (w j) (w (j + 2)) → i = j) ∧
      (∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card ≤ 2)) →
    Even n →
    16 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Hexagon branch (`girth = 6`): connected cubic graphs of even order `n ≥ 16` with girth `6`
(no `3`-, `4`-, or `5`-cycles, containing a `6`-cycle), no `8`-cycle, and radius at least `3`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    16 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- High-girth branch (`girth ≥ 7`): connected cubic graphs of even order `n ≥ 24` avoiding
cycles of lengths `3, 4, 5, 6, 8`, with radius at least `3`. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    24 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

section DecidableHelpers

private lemma fin5_cases (i j : Fin 5) :
    j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by
  decide +revert

private lemma fin5_c_adj (i : Fin 5) :
    (cycleGraph 5).Adj i (i + 1) ∧ (cycleGraph 5).Adj i (i + 4) := by
  decide +revert

private lemma fin5_eqs (i : Fin 5) :
    (i + 4 + 1 = i) ∧ (i + 3 + 2 = i) ∧ (i + 3 + 4 = i + 2) ∧ (i + 4 + 3 = i + 2) := by
  decide +revert

private lemma fin5_ne0 (i a : Fin 5) (ha : a ≠ 0) : i ≠ i + a := by
  decide +revert

private lemma fin5_add_ne (i a b : Fin 5) (hab : a ≠ b) : i + a ≠ i + b := by
  decide +revert

private lemma fin5_indep_le_two :
    ∀ S : Finset (Fin 5), (∀ i : Fin 5, ¬ (i ∈ S ∧ i + 1 ∈ S)) → S.card ≤ 2 := by
  decide

private lemma fin5_disjoint_nonconsec_pair :
    ∀ S1 S2 : Finset (Fin 5), S1.card = 2 → S2.card = 2 → Disjoint S1 S2 →
      (∀ i : Fin 5, ¬ (i ∈ S1 ∧ i + 1 ∈ S1)) →
      (∀ i : Fin 5, ¬ (i ∈ S2 ∧ i + 1 ∈ S2)) →
      ∃ i : Fin 5, (i ∈ S1 ∧ i + 3 ∈ S2) ∨ (i ∈ S2 ∧ i + 3 ∈ S1) := by
  decide

private lemma fin12_ne0 (i a : Fin 12) (ha : a ≠ 0) : i ≠ i + a := by
  decide +revert

private lemma fin12_add_ne (i a b : Fin 12) (hab : a ≠ b) : i + a ≠ i + b := by
  decide +revert

private lemma fin12_sub_eqs (i j : Fin 12) :
    ((j - i).val = 1 → j = i + 1) ∧
    ((j - i).val = 2 → j = i + 2) ∧
    ((j - i).val = 3 → j = i + 3) ∧
    ((j - i).val = 4 → j = i + 4) ∧
    ((j - i).val = 6 → j = i + 6) := by
  decide +revert

private lemma fin12_hpq_57 (p q : Fin 12) (hpq : p ≠ q)
    (n1 : (q - p).val ≠ 1) (n2 : (q - p).val ≠ 2) (n3 : (q - p).val ≠ 3)
    (n4 : (q - p).val ≠ 4) (n6 : (q - p).val ≠ 6)
    (m1 : (p - q).val ≠ 1) (m2 : (p - q).val ≠ 2) (m3 : (p - q).val ≠ 3)
    (m4 : (p - q).val ≠ 4) (m6 : (p - q).val ≠ 6) :
    (q - p).val = 5 ∨ (q - p).val = 7 := by
  decide +revert

private lemma fin12_sibling_all (r t : Fin 12) (hrt : r ≠ t)
    (f1 : (r - t).val ≠ 1) (f2 : (r - t).val ≠ 2) (f4 : (r - t).val ≠ 4)
    (b1 : (t - r).val ≠ 1) (b2 : (t - r).val ≠ 2) (b4 : (t - r).val ≠ 4) :
    (r - t).val ≠ 0 ∧ (r - t).val ≠ 1 ∧ (r - t).val ≠ 2 ∧ (r - t).val ≠ 4 ∧
    (r - t).val ≠ 8 ∧ (r - t).val ≠ 10 ∧ (r - t).val ≠ 11 := by
  decide +revert

private lemma fin12_no_moore22_chords (p q r : Fin 12)
    (hpq : (q - p).val = 5 ∨ (q - p).val = 7)
    (p0 : (r - p).val ≠ 0) (p1 : (r - p).val ≠ 1) (p2 : (r - p).val ≠ 2) (p4 : (r - p).val ≠ 4)
    (p8 : (r - p).val ≠ 8) (p10 : (r - p).val ≠ 10) (p11 : (r - p).val ≠ 11)
    (q0 : (r - q).val ≠ 0) (q1 : (r - q).val ≠ 1) (q2 : (r - q).val ≠ 2) (q4 : (r - q).val ≠ 4)
    (q8 : (r - q).val ≠ 8) (q10 : (r - q).val ≠ 10) (q11 : (r - q).val ≠ 11) :
    False := by
  have hp := p.isLt
  have hq := q.isLt
  have hr := r.isLt
  rw [Fin.val_sub] at hpq p0 p1 p2 p4 p8 p10 p11 q0 q1 q2 q4 q8 q10 q11
  omega

end DecidableHelpers

section Helpers

open scoped Classical

/- ### Cycle embedding and girth primitives -/

private lemma nodup_five {X : Type*} {v0 v1 v2 v3 v4 : X}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4)
    (h34 : v3 ≠ v4) :
    ([v0, v1, v2, v3, v4] : List X).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩

private lemma nodup_six {X : Type*} {v0 v1 v2 v3 v4 v5 : X}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5)
    (h45 : v4 ≠ v5) :
    ([v0, v1, v2, v3, v4, v5] : List X).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩

private lemma nodup_eight {X : Type*} {v0 v1 v2 v3 v4 v5 v6 v7 : X}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h05 : v0 ≠ v5) (h06 : v0 ≠ v6) (h07 : v0 ≠ v7)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h16 : v1 ≠ v6) (h17 : v1 ≠ v7)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h26 : v2 ≠ v6) (h27 : v2 ≠ v7)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h36 : v3 ≠ v6) (h37 : v3 ≠ v7)
    (h45 : v4 ≠ v5) (h46 : v4 ≠ v6) (h47 : v4 ≠ v7)
    (h56 : v5 ≠ v6) (h57 : v5 ≠ v7)
    (h67 : v6 ≠ v7) :
    ([v0, v1, v2, v3, v4, v5, v6, v7] : List X).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨h01, h02, h03, h04, h05, h06, h07⟩,
    ⟨h12, h13, h14, h15, h16, h17⟩,
    ⟨h23, h24, h25, h26, h27⟩,
    ⟨h34, h35, h36, h37⟩,
    ⟨h45, h46, h47⟩,
    ⟨h56, h57⟩,
    h67⟩

private lemma copy_of_periodic {X : Type*} (K : SimpleGraph X) (N : ℕ) (_hN : 3 ≤ N) (d : ℕ → X)
    (hper : ∀ m, d (m + N) = d m) (hadj : ∀ m, K.Adj (d m) (d (m + 1)))
    (hinj : ∀ a b, a < N → b < N → d a = d b → a = b) : cycleGraph N ⊑ K := by
  have step : ∀ t t' : Fin N, (t' - t).val = 1 → K.Adj (d t.val) (d t'.val) := by
    intro t t' h
    rw [Fin.val_sub] at h
    have ht := t.isLt
    have ht' := t'.isLt
    by_cases hs : N - t.val + t'.val < N
    · rw [Nat.mod_eq_of_lt hs] at h
      have h0 : t'.val = 0 := by omega
      have h1 : t.val + 1 = N := by omega
      have e : d t'.val = d (t.val + 1) := by rw [h0, h1, ← hper 0, Nat.zero_add]
      rw [e]
      exact hadj _
    · have hs2 : N - t.val + t'.val - N < N := by omega
      rw [Nat.mod_eq_sub_mod (show N - t.val + t'.val ≥ N by omega), Nat.mod_eq_of_lt hs2] at h
      have h1 : t'.val = t.val + 1 := by omega
      rw [h1]
      exact hadj _
  refine ⟨⟨⟨fun t => d t.val, ?_⟩, ?_⟩⟩
  · intro t t' h
    rw [cycleGraph_adj'] at h
    rcases h with h | h
    · exact (step t' t h).symm
    · exact step t t' h
  · intro t t' h
    change d t.val = d t'.val at h
    exact Fin.ext (hinj _ _ t.isLt t'.isLt h)

private lemma copy_five {X : Type*} (K : SimpleGraph X)
    (v0 v1 v2 v3 v4 : X)
    (h01 : K.Adj v0 v1) (h12 : K.Adj v1 v2) (h23 : K.Adj v2 v3)
    (h34 : K.Adj v3 v4) (h40 : K.Adj v4 v0)
    (hnodup : ([v0, v1, v2, v3, v4] : List X).Nodup) :
    cycleGraph 5 ⊑ K := by
  let v : Fin 5 → X := ![v0, v1, v2, v3, v4]
  have hget : ∀ i : Fin 5, ([v0, v1, v2, v3, v4] : List X)[i.val]'(by simp) = v i := by
    intro i; fin_cases i <;> rfl
  have hinj : Function.Injective v := by
    intro i j hij
    have h' : ([v0, v1, v2, v3, v4] : List X)[i.val]'(by simp) =
        ([v0, v1, v2, v3, v4] : List X)[j.val]'(by simp) := by
      rw [hget i, hget j]; exact hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h')
  apply copy_of_periodic K 5 (by decide) (fun m => v ⟨m % 5, Nat.mod_lt _ (by omega)⟩)
  · intro m; simp [Nat.add_mod_right]
  · intro m
    have hr : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
    have hnext : (m + 1) % 5 = (m % 5 + 1) % 5 := by omega
    rcases hr with hr | hr | hr | hr | hr <;>
      simp [v, hnext, hr, h01, h12, h23, h34, h40]
  · intro a b ha hb hab
    have := hinj hab
    simp [Fin.ext_iff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this

private lemma copy_six {X : Type*} (K : SimpleGraph X)
    (v0 v1 v2 v3 v4 v5 : X)
    (h01 : K.Adj v0 v1) (h12 : K.Adj v1 v2) (h23 : K.Adj v2 v3)
    (h34 : K.Adj v3 v4) (h45 : K.Adj v4 v5) (h50 : K.Adj v5 v0)
    (hnodup : ([v0, v1, v2, v3, v4, v5] : List X).Nodup) :
    cycleGraph 6 ⊑ K := by
  let v : Fin 6 → X := ![v0, v1, v2, v3, v4, v5]
  have hget : ∀ i : Fin 6, ([v0, v1, v2, v3, v4, v5] : List X)[i.val]'(by simp) = v i := by
    intro i; fin_cases i <;> rfl
  have hinj : Function.Injective v := by
    intro i j hij
    have h' : ([v0, v1, v2, v3, v4, v5] : List X)[i.val]'(by simp) =
        ([v0, v1, v2, v3, v4, v5] : List X)[j.val]'(by simp) := by
      rw [hget i, hget j]; exact hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h')
  apply copy_of_periodic K 6 (by decide) (fun m => v ⟨m % 6, Nat.mod_lt _ (by omega)⟩)
  · intro m; simp [Nat.add_mod_right]
  · intro m
    have hr : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
    have hnext : (m + 1) % 6 = (m % 6 + 1) % 6 := by omega
    rcases hr with hr | hr | hr | hr | hr | hr <;>
      simp [v, hnext, hr, h01, h12, h23, h34, h45, h50]
  · intro a b ha hb hab
    have := hinj hab
    simp [Fin.ext_iff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this

private lemma copy_eight {X : Type*} (K : SimpleGraph X)
    (v0 v1 v2 v3 v4 v5 v6 v7 : X)
    (h01 : K.Adj v0 v1) (h12 : K.Adj v1 v2) (h23 : K.Adj v2 v3) (h34 : K.Adj v3 v4)
    (h45 : K.Adj v4 v5) (h56 : K.Adj v5 v6) (h67 : K.Adj v6 v7) (h70 : K.Adj v7 v0)
    (hnodup : ([v0, v1, v2, v3, v4, v5, v6, v7] : List X).Nodup) :
    cycleGraph 8 ⊑ K := by
  let v : Fin 8 → X := ![v0, v1, v2, v3, v4, v5, v6, v7]
  have hget : ∀ i : Fin 8, ([v0, v1, v2, v3, v4, v5, v6, v7] : List X)[i.val]'(by simp) = v i := by
    intro i; fin_cases i <;> rfl
  have hinj : Function.Injective v := by
    intro i j hij
    have h' : ([v0, v1, v2, v3, v4, v5, v6, v7] : List X)[i.val]'(by simp) =
        ([v0, v1, v2, v3, v4, v5, v6, v7] : List X)[j.val]'(by simp) := by
      rw [hget i, hget j]; exact hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h')
  apply copy_of_periodic K 8 (by decide) (fun m => v ⟨m % 8, Nat.mod_lt _ (by omega)⟩)
  · intro m; simp [Nat.add_mod_right]
  · intro m
    have hr : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨
        m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
    have hnext : (m + 1) % 8 = (m % 8 + 1) % 8 := by omega
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;>
      simp [v, hnext, hr, h01, h12, h23, h34, h45, h56, h67, h70]
  · intro a b ha hb hab
    have := hinj hab
    simp [Fin.ext_iff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this

private lemma common_unique {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    {a b x y : Fin n} (hab : a ≠ b)
    (hax : G.Adj a x) (hbx : G.Adj b x) (hay : G.Adj a y) (hby : G.Adj b y) : x = y := by
  by_contra hxy
  have hx : x ∈ (G.neighborFinset a) ∩ G.neighborFinset b :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a x).mpr hax, (G.mem_neighborFinset b x).mpr hbx⟩
  have hy : y ∈ (G.neighborFinset a) ∩ G.neighborFinset b :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a y).mpr hay, (G.mem_neighborFinset b y).mpr hby⟩
  have htwo : 2 ≤ ((G.neighborFinset a) ∩ G.neighborFinset b).card := by
    have hsub : ({x, y} : Finset (Fin n)) ⊆ (G.neighborFinset a) ∩ G.neighborFinset b := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    simpa [hxy] using hc
  have hle := pair a b hab
  omega

private lemma not_copy_three {n : ℕ} {G : SimpleGraph (Fin n)}
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    ¬ cycleGraph 3 ⊑ G := by
  rintro ⟨c⟩
  have a01 : G.Adj (c 0) (c 1) := c.toHom.map_adj (by decide)
  have a12 : G.Adj (c 1) (c 2) := c.toHom.map_adj (by decide)
  have a20 : G.Adj (c 2) (c 0) := c.toHom.map_adj (by decide)
  exact tri (c 0) (c 1) (c 2) a01 a12 a20

private lemma not_copy_four {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) :
    ¬ cycleGraph 4 ⊑ G := by
  rintro ⟨c⟩
  have h02 : c 0 ≠ c 2 := fun h => by have := c.injective h; revert this; decide
  have h13 : c 1 ≠ c 3 := fun h => by have := c.injective h; revert this; decide
  have a01 : G.Adj (c 0) (c 1) := c.toHom.map_adj (by decide)
  have a21 : G.Adj (c 2) (c 1) := c.toHom.map_adj (by decide)
  have a03 : G.Adj (c 0) (c 3) := c.toHom.map_adj (by decide)
  have a23 : G.Adj (c 2) (c 3) := c.toHom.map_adj (by decide)
  exact h13 (common_unique pair h02 a01 a21 a03 a23)

/- ### Part 1: Pentagon-collar structure and `n = 14` pentagon elimination -/

private lemma pentagon_collar {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (no8 : ¬ cycleGraph 8 ⊑ G)
    (c : (cycleGraph 5).Copy G) :
    ∃ w : Fin 5 ↪ Fin n,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i, ¬ G.Adj (w i) (w (i + 1))) ∧
      (∀ i j : Fin 5, G.Adj (w i) (w (i + 2)) → G.Adj (w j) (w (j + 2)) → i = j) ∧
      (∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card ≤ 2) := by
  have c_step : ∀ i : Fin 5, G.Adj (c i) (c (i + 1)) :=
    fun i => c.toHom.map_adj (fin5_c_adj i).1
  have c_prev : ∀ i : Fin 5, G.Adj (c i) (c (i + 4)) :=
    fun i => c.toHom.map_adj (fin5_c_adj i).2
  have c_chord_free : ∀ i j : Fin 5, G.Adj (c i) (c j) → j = i + 1 ∨ j = i + 4 := by
    intro i j hij
    rcases fin5_cases i j with rfl | rfl | rfl | rfl | rfl
    · exact (hij.ne rfl).elim
    · exact Or.inl rfl
    · exact (tri (c i) (c (i + 1)) (c (i + 2)) (c_step i)
        (by simpa [add_assoc] using c_step (i + 1)) hij.symm).elim
    · have h34 : G.Adj (c (i + 3)) (c (i + 4)) := by simpa [add_assoc] using c_step (i + 3)
      exact (tri (c (i + 3)) (c (i + 4)) (c i) h34 (c_prev i).symm hij).elim
    · exact Or.inr rfl
  have hex_w : ∀ i : Fin 5, (((G.neighborFinset (c i)).erase (c (i + 1))).erase (c (i + 4))).Nonempty := by
    intro i
    have hne14 : c (i + 4) ≠ c (i + 1) := fun h =>
      fin5_add_ne i 4 1 (by decide) (c.injective h)
    have hm1 : c (i + 1) ∈ G.neighborFinset (c i) := (G.mem_neighborFinset _ _).mpr (c_step i)
    have hm4 : c (i + 4) ∈ (G.neighborFinset (c i)).erase (c (i + 1)) :=
      Finset.mem_erase.mpr ⟨hne14, (G.mem_neighborFinset _ _).mpr (c_prev i)⟩
    have hcard : (((G.neighborFinset (c i)).erase (c (i + 1))).erase (c (i + 4))).card = 1 := by
      rw [Finset.card_erase_of_mem hm4, Finset.card_erase_of_mem hm1,
        G.card_neighborFinset_eq_degree, hdeg (c i)]
    exact Finset.card_pos.mp (by omega)
  let wFun : Fin 5 → Fin n := fun i => (hex_w i).choose
  have hw_spec : ∀ i : Fin 5, wFun i ≠ c (i + 4) ∧ wFun i ≠ c (i + 1) ∧ G.Adj (c i) (wFun i) := by
    intro i
    have hm := (hex_w i).choose_spec
    obtain ⟨hne4, hm'⟩ := Finset.mem_erase.mp hm
    obtain ⟨hne1, hmn⟩ := Finset.mem_erase.mp hm'
    exact ⟨hne4, hne1, (G.mem_neighborFinset _ _).mp hmn⟩
  have hcw : ∀ i j : Fin 5, c i ≠ wFun j := by
    intro i j h
    obtain ⟨hne4, hne1, hadj⟩ := hw_spec j
    rcases c_chord_free j i (h ▸ hadj) with rfl | rfl
    · exact hne1 h.symm
    · exact hne4 h.symm
  have hw_only_c : ∀ i j : Fin 5, G.Adj (wFun i) (c j) → j = i := by
    intro i j hadj
    rcases fin5_cases i j with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact (tri (c i) (c (i + 1)) (wFun i) (c_step i) hadj.symm (hw_spec i).2.2.symm).elim
    · have hc_ne : c i ≠ c (i + 2) := fun h => fin5_ne0 i 2 (by decide) (c.injective h)
      have h12 : G.Adj (c (i + 2)) (c (i + 1)) := by
        have := (c_step (i + 1)).symm
        simpa [add_assoc] using this
      have heq := common_unique pair hc_ne (c_step i) h12 (hw_spec i).2.2 hadj.symm
      exact (hcw (i + 1) i heq).elim
    · have hc_ne : c (i + 3) ≠ c i := fun h => (fin5_ne0 i 3 (by decide)).symm (c.injective h)
      have h34 : G.Adj (c (i + 3)) (c (i + 4)) := by simpa [add_assoc] using c_step (i + 3)
      have heq := common_unique pair hc_ne h34 (c_prev i) hadj.symm (hw_spec i).2.2
      exact (hcw (i + 4) i heq).elim
    · exact (tri (c (i + 4)) (c i) (wFun i) (c_prev i).symm
        (hw_spec i).2.2 hadj).elim
  have hw_inj : Function.Injective wFun := by
    intro i j hij
    exact (hw_only_c i j (hij ▸ (hw_spec j).2.2.symm)).symm
  let w : Fin 5 ↪ Fin n := ⟨wFun, hw_inj⟩
  have hw_adj : ∀ i : Fin 5, G.Adj (c i) (w i) := fun i => (hw_spec i).2.2
  have hcw' : ∀ i j : Fin 5, c i ≠ w j := hcw
  have hw_no_consec : ∀ i : Fin 5, ¬ G.Adj (w i) (w (i + 1)) := by
    intro i hadj
    have hne : c i ≠ w (i + 1) := hcw' i (i + 1)
    have heq := common_unique pair hne (c_step i) (hw_adj (i + 1)).symm (hw_adj i) hadj.symm
    exact hcw' (i + 1) i heq
  have c_idx_ne : ∀ a b : Fin 5, a ≠ b → c a ≠ c b := fun a b h heq => h (c.injective heq)
  have w_idx_ne : ∀ a b : Fin 5, a ≠ b → w a ≠ w b := fun a b h heq => h (w.injective heq)
  -- Helper: adjacent chords w i ~ w (i+2) and w (i+2) ~ w (i+4) give C8
  have adj_chords_c8 : ∀ i : Fin 5, G.Adj (w i) (w (i + 2)) → G.Adj (w (i + 2)) (w (i + 4)) → False := by
    intro i h02 h24
    apply no8
    have h01 : G.Adj (c i) (c (i + 1)) := c_step i
    have h12 : G.Adj (c (i + 1)) (c (i + 2)) := by simpa [add_assoc] using c_step (i + 1)
    have h23 : G.Adj (c (i + 2)) (c (i + 3)) := by simpa [add_assoc] using c_step (i + 2)
    have h34 : G.Adj (c (i + 3)) (c (i + 4)) := by simpa [add_assoc] using c_step (i + 3)
    apply copy_eight G (w i) (c i) (c (i + 1)) (c (i + 2)) (c (i + 3)) (c (i + 4)) (w (i + 4)) (w (i + 2))
      (hw_adj i).symm h01 h12 h23 h34 (hw_adj (i + 4)) h24.symm h02.symm
    exact nodup_eight
      (hcw' i i).symm (hcw' (i + 1) i).symm (hcw' (i + 2) i).symm (hcw' (i + 3) i).symm
      (hcw' (i + 4) i).symm (w_idx_ne i (i + 4) (fin5_ne0 i 4 (by decide))) (w_idx_ne i (i + 2) (fin5_ne0 i 2 (by decide)))
      (c_idx_ne i (i + 1) (fin5_ne0 i 1 (by decide))) (c_idx_ne i (i + 2) (fin5_ne0 i 2 (by decide)))
      (c_idx_ne i (i + 3) (fin5_ne0 i 3 (by decide))) (c_idx_ne i (i + 4) (fin5_ne0 i 4 (by decide)))
      (hcw' i (i + 4)) (hcw' i (i + 2))
      (c_idx_ne (i + 1) (i + 2) (fin5_add_ne i 1 2 (by decide)))
      (c_idx_ne (i + 1) (i + 3) (fin5_add_ne i 1 3 (by decide)))
      (c_idx_ne (i + 1) (i + 4) (fin5_add_ne i 1 4 (by decide)))
      (hcw' (i + 1) (i + 4)) (hcw' (i + 1) (i + 2))
      (c_idx_ne (i + 2) (i + 3) (fin5_add_ne i 2 3 (by decide)))
      (c_idx_ne (i + 2) (i + 4) (fin5_add_ne i 2 4 (by decide)))
      (hcw' (i + 2) (i + 4)) (hcw' (i + 2) (i + 2))
      (c_idx_ne (i + 3) (i + 4) (fin5_add_ne i 3 4 (by decide)))
      (hcw' (i + 3) (i + 4)) (hcw' (i + 3) (i + 2))
      (hcw' (i + 4) (i + 4)) (hcw' (i + 4) (i + 2))
      (w_idx_ne (i + 4) (i + 2) (fin5_add_ne i 4 2 (by decide)))
  -- Helper: crossing chords w i ~ w (i+2) and w (i+1) ~ w (i+3) give C8
  have cross_chords_c8 : ∀ i : Fin 5, G.Adj (w i) (w (i + 2)) → G.Adj (w (i + 1)) (w (i + 3)) → False := by
    intro i h02 h13
    apply no8
    have h23 : G.Adj (c (i + 2)) (c (i + 3)) := by simpa [add_assoc] using c_step (i + 2)
    have h10 : G.Adj (c (i + 1)) (c i) := (c_step i).symm
    apply copy_eight G (w i) (w (i + 2)) (c (i + 2)) (c (i + 3)) (w (i + 3)) (w (i + 1)) (c (i + 1)) (c i)
      h02 (hw_adj (i + 2)).symm h23 (hw_adj (i + 3)) h13.symm (hw_adj (i + 1)).symm h10 (hw_adj i)
    exact nodup_eight
      (w_idx_ne i (i + 2) (fin5_ne0 i 2 (by decide))) (hcw' (i + 2) i).symm (hcw' (i + 3) i).symm
      (w_idx_ne i (i + 3) (fin5_ne0 i 3 (by decide))) (w_idx_ne i (i + 1) (fin5_ne0 i 1 (by decide)))
      (hcw' (i + 1) i).symm (hcw' i i).symm
      (hcw' (i + 2) (i + 2)).symm (hcw' (i + 3) (i + 2)).symm
      (w_idx_ne (i + 2) (i + 3) (fin5_add_ne i 2 3 (by decide)))
      (w_idx_ne (i + 2) (i + 1) (fin5_add_ne i 2 1 (by decide)))
      (hcw' (i + 1) (i + 2)).symm (hcw' i (i + 2)).symm
      (c_idx_ne (i + 2) (i + 3) (fin5_add_ne i 2 3 (by decide)))
      (hcw' (i + 2) (i + 3)) (hcw' (i + 2) (i + 1))
      (c_idx_ne (i + 2) (i + 1) (fin5_add_ne i 2 1 (by decide)))
      (c_idx_ne (i + 2) i (fin5_ne0 i 2 (by decide)).symm)
      (hcw' (i + 3) (i + 3)) (hcw' (i + 3) (i + 1))
      (c_idx_ne (i + 3) (i + 1) (fin5_add_ne i 3 1 (by decide)))
      (c_idx_ne (i + 3) i (fin5_ne0 i 3 (by decide)).symm)
      (w_idx_ne (i + 3) (i + 1) (fin5_add_ne i 3 1 (by decide)))
      (hcw' (i + 1) (i + 3)).symm (hcw' i (i + 3)).symm
      (hcw' (i + 1) (i + 1)).symm (hcw' i (i + 1)).symm
      (c_idx_ne (i + 1) i (fin5_ne0 i 1 (by decide)).symm)
  have hw_chord_uniq : ∀ i j : Fin 5, G.Adj (w i) (w (i + 2)) → G.Adj (w j) (w (j + 2)) → i = j := by
    intro i j hi hj
    rcases fin5_cases i j with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact (cross_chords_c8 i hi (by simpa [add_assoc] using hj)).elim
    · exact (adj_chords_c8 i hi (by simpa [add_assoc] using hj)).elim
    · have h30 : G.Adj (w (i + 3)) (w (i + 3 + 2)) := hj
      have h02 : G.Adj (w (i + 3 + 2)) (w (i + 3 + 4)) := by
        rw [(fin5_eqs i).2.1, (fin5_eqs i).2.2.1]
        exact hi
      exact (adj_chords_c8 (i + 3) h30 h02).elim
    · have h41 : G.Adj (w (i + 4)) (w (i + 4 + 2)) := hj
      have h13 : G.Adj (w (i + 4 + 1)) (w (i + 4 + 3)) := by
        rw [(fin5_eqs i).1, (fin5_eqs i).2.2.2]
        exact hi
      exact (cross_chords_c8 (i + 4) h41 h13).elim
  have hu_le_two : ∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
      (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card ≤ 2 := by
    intro u huc huw
    apply fin5_indep_le_two
    rintro i ⟨hi1, hi2⟩
    have hu1 : G.Adj u (w i) := (Finset.mem_filter.mp hi1).2
    have hu2 : G.Adj u (w (i + 1)) := (Finset.mem_filter.mp hi2).2
    apply no8
    have h04 : G.Adj (c i) (c (i + 4)) := c_prev i
    have h43 : G.Adj (c (i + 4)) (c (i + 3)) := by
      have := (c_step (i + 3)).symm; simpa [add_assoc] using this
    have h32 : G.Adj (c (i + 3)) (c (i + 2)) := by
      have := (c_step (i + 2)).symm; simpa [add_assoc] using this
    have h21 : G.Adj (c (i + 2)) (c (i + 1)) := by
      have := (c_step (i + 1)).symm; simpa [add_assoc] using this
    apply copy_eight G u (w i) (c i) (c (i + 4)) (c (i + 3)) (c (i + 2)) (c (i + 1)) (w (i + 1))
      hu1 (hw_adj i).symm h04 h43 h32 h21 (hw_adj (i + 1)) hu2.symm
    exact nodup_eight
      (huw i) (huc i) (huc (i + 4)) (huc (i + 3)) (huc (i + 2)) (huc (i + 1)) (huw (i + 1))
      (hcw' i i).symm (hcw' (i + 4) i).symm (hcw' (i + 3) i).symm (hcw' (i + 2) i).symm
      (hcw' (i + 1) i).symm (w_idx_ne i (i + 1) (fin5_ne0 i 1 (by decide)))
      (c_idx_ne i (i + 4) (fin5_ne0 i 4 (by decide))) (c_idx_ne i (i + 3) (fin5_ne0 i 3 (by decide)))
      (c_idx_ne i (i + 2) (fin5_ne0 i 2 (by decide))) (c_idx_ne i (i + 1) (fin5_ne0 i 1 (by decide)))
      (hcw' i (i + 1))
      (c_idx_ne (i + 4) (i + 3) (fin5_add_ne i 4 3 (by decide)))
      (c_idx_ne (i + 4) (i + 2) (fin5_add_ne i 4 2 (by decide)))
      (c_idx_ne (i + 4) (i + 1) (fin5_add_ne i 4 1 (by decide)))
      (hcw' (i + 4) (i + 1))
      (c_idx_ne (i + 3) (i + 2) (fin5_add_ne i 3 2 (by decide)))
      (c_idx_ne (i + 3) (i + 1) (fin5_add_ne i 3 1 (by decide)))
      (hcw' (i + 3) (i + 1))
      (c_idx_ne (i + 2) (i + 1) (fin5_add_ne i 2 1 (by decide)))
      (hcw' (i + 2) (i + 1))
      (hcw' (i + 1) (i + 1))
  exact ⟨w, hcw', hw_adj, hw_no_consec, hw_chord_uniq, hu_le_two⟩

private lemma pentagon_fourteen_has_c8 (G : SimpleGraph (Fin 14)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (c : (cycleGraph 5).Copy G) :
    cycleGraph 8 ⊑ G := by
  by_contra no8
  obtain ⟨w, hcw, hw_adj, hw_noconsec, hw_uniq, hu_le2⟩ :=
    pentagon_collar G hdeg tri pair no8 c
  have c_step : ∀ i : Fin 5, G.Adj (c i) (c (i + 1)) :=
    fun i => c.toHom.map_adj (fin5_c_adj i).1
  have c_prev : ∀ i : Fin 5, G.Adj (c i) (c (i + 4)) :=
    fun i => c.toHom.map_adj (fin5_c_adj i).2
  let C : Finset (Fin 14) := univ.image c
  let W : Finset (Fin 14) := univ.image w
  let U : Finset (Fin 14) := univ \ (C ∪ W)
  have hC_card : C.card = 5 :=
    (Finset.card_image_of_injective univ c.injective).trans (Finset.card_fin 5)
  have hW_card : W.card = 5 :=
    (Finset.card_image_of_injective univ w.injective).trans (Finset.card_fin 5)
  have hdisj_CW : Disjoint C W := by
    refine Finset.disjoint_left.mpr fun z hzC hzW => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzC
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hzW
    exact hcw i j heq.symm
  have hU_card : U.card = 4 := by
    have hCW : (C ∪ W).card = 10 := by
      rw [Finset.card_union_of_disjoint hdisj_CW, hC_card, hW_card]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hCW]
  have hw_only_c : ∀ i j : Fin 5, G.Adj (w i) (c j) → j = i := by
    intro i j hadj
    rcases fin5_cases i j with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact (tri (c i) (c (i + 1)) (w i) (c_step i) hadj.symm (hw_adj i).symm).elim
    · have hc_ne : c i ≠ c (i + 2) := fun h => fin5_ne0 i 2 (by decide) (c.injective h)
      have h12 : G.Adj (c (i + 2)) (c (i + 1)) := by
        have := (c_step (i + 1)).symm; simpa [add_assoc] using this
      exact (hcw (i + 1) i (common_unique pair hc_ne (c_step i) h12 (hw_adj i) hadj.symm)).elim
    · have hc_ne : c (i + 3) ≠ c i := fun h => (fin5_ne0 i 3 (by decide)).symm (c.injective h)
      have h34 : G.Adj (c (i + 3)) (c (i + 4)) := by simpa [add_assoc] using c_step (i + 3)
      exact (hcw (i + 4) i (common_unique pair hc_ne h34 (c_prev i) hadj.symm (hw_adj i))).elim
    · exact (tri (c (i + 4)) (c i) (w i) (c_prev i).symm
        (hw_adj i) hadj).elim
  -- No external vertex u ∈ U is adjacent to any c i
  have hu_no_C : ∀ u ∈ U, ∀ i : Fin 5, ¬ G.Adj u (c i) := by
    intro u hu i hadj
    have hu_out : u ∉ C ∪ W := (Finset.mem_sdiff.mp hu).2
    have hci_set : G.neighborFinset (c i) = {c (i + 1), c (i + 4), w i} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr (c_step i)
        · exact (G.mem_neighborFinset _ _).mpr (c_prev i)
        · exact (G.mem_neighborFinset _ _).mpr (hw_adj i)
      · rw [G.card_neighborFinset_eq_degree, hdeg (c i)]
        have h14 : c (i + 1) ≠ c (i + 4) := fun h =>
          fin5_add_ne i 1 4 (by decide) (c.injective h)
        simp [h14, hcw (i + 1) i, hcw (i + 4) i]
    have hm : u ∈ G.neighborFinset (c i) := (G.mem_neighborFinset _ _).mpr hadj.symm
    rw [hci_set] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact hu_out (Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    · exact hu_out (Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    · exact hu_out (Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  -- Partition of N(w i) \ {c i} into W and U
  have hw_deg_split : ∀ i : Fin 5,
      (univ.filter (fun j : Fin 5 => G.Adj (w i) (w j))).card +
      ((G.neighborFinset (w i)) ∩ U).card = 2 := by
    intro i
    have hsplit : (G.neighborFinset (w i)).erase (c i) =
        ((G.neighborFinset (w i)) ∩ W) ∪ ((G.neighborFinset (w i)) ∩ U) := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨hzc, hzw⟩
        by_cases hzCU : z ∈ C ∪ W
        · rcases Finset.mem_union.mp hzCU with hzC | hzW
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzC
            exact (hzc (congrArg c (hw_only_c i j ((G.mem_neighborFinset _ _).mp hzw)))).elim
          · exact Or.inl ⟨hzw, hzW⟩
        · exact Or.inr ⟨hzw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzCU⟩⟩
      · rintro (⟨hzw, hzW⟩ | ⟨hzw, hzU⟩)
        · refine ⟨fun h => ?_, hzw⟩
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzW
          exact hcw i j h.symm
        · refine ⟨fun h => ?_, hzw⟩
          exact (Finset.mem_sdiff.mp hzU).2
            (h ▸ Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    have hdWU : Disjoint ((G.neighborFinset (w i)) ∩ W) ((G.neighborFinset (w i)) ∩ U) := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz2).2).2
        (Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hz1).2))
    have himg : (G.neighborFinset (w i)) ∩ W =
        (univ.filter (fun j : Fin 5 => G.Adj (w i) (w j))).image w := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        W, G.mem_neighborFinset]
      constructor
      · rintro ⟨hadj, j, _, rfl⟩
        exact ⟨j, hadj, rfl⟩
      · rintro ⟨j, hadj, rfl⟩
        exact ⟨hadj, j, rfl⟩
    have hc_er : ((G.neighborFinset (w i)).erase (c i)).card = 2 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (hw_adj i).symm),
        G.card_neighborFinset_eq_degree, hdeg (w i)]
    rw [hsplit, Finset.card_union_of_disjoint hdWU, himg,
      Finset.card_image_of_injective _ w.injective] at hc_er
    exact hc_er
  -- Bound ∑ i, |{j | w i ~ w j}| ≤ 2
  have hw_internal_sum :
      (∑ i : Fin 5, (univ.filter (fun j : Fin 5 => G.Adj (w i) (w j))).card) ≤ 2 := by
    let D : Finset (Fin 5) := univ.filter (fun k : Fin 5 => G.Adj (w k) (w (k + 2)))
    have hD_le : D.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      exact hw_uniq a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have hrow : ∀ i : Fin 5,
        (univ.filter (fun j : Fin 5 => G.Adj (w i) (w j))).card ≤
          (if i ∈ D then 1 else 0) + (if i + 3 ∈ D then 1 else 0) := by
      intro i
      have hsub : univ.filter (fun j : Fin 5 => G.Adj (w i) (w j)) ⊆
          (if i ∈ D then {i + 2} else ∅) ∪ (if i + 3 ∈ D then {i + 3} else ∅) := by
        intro j hj
        have hadj : G.Adj (w i) (w j) := (Finset.mem_filter.mp hj).2
        rcases fin5_cases i j with rfl | rfl | rfl | rfl | rfl
        · exact (hadj.ne rfl).elim
        · exact (hw_noconsec i hadj).elim
        · have hiD : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hadj⟩
          simp [hiD]
        · have h3D : i + 3 ∈ D := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [(fin5_eqs i).2.1]
            exact hadj.symm
          simp [h3D]
        · have h4 : ¬ G.Adj (w (i + 4)) (w (i + 4 + 1)) := hw_noconsec (i + 4)
          rw [(fin5_eqs i).1] at h4
          exact (h4 hadj.symm).elim
      calc (univ.filter (fun j : Fin 5 => G.Adj (w i) (w j))).card
          ≤ ((if i ∈ D then ({i + 2} : Finset (Fin 5)) else ∅) ∪
              (if i + 3 ∈ D then {i + 3} else ∅)).card := Finset.card_le_card hsub
        _ ≤ (if i ∈ D then ({i + 2} : Finset (Fin 5)) else ∅).card +
              (if i + 3 ∈ D then ({i + 3} : Finset (Fin 5)) else ∅).card := Finset.card_union_le _ _
        _ = (if i ∈ D then 1 else 0) + (if i + 3 ∈ D then 1 else 0) := by
            by_cases h1 : i ∈ D <;> by_cases h2 : i + 3 ∈ D <;> simp [h1, h2]
    have hsum1 : (∑ i : Fin 5, if i ∈ D then (1 : ℕ) else 0) = D.card := by
      simp
    have hsum2 : (∑ i : Fin 5, if i + 3 ∈ D then (1 : ℕ) else 0) = D.card := by
      have hbij : (∑ i : Fin 5, if i + 3 ∈ D then (1 : ℕ) else 0) =
          ∑ k : Fin 5, if k ∈ D then (1 : ℕ) else 0 :=
        Fintype.sum_equiv (Equiv.addRight (3 : Fin 5)) _ _ (fun _ => rfl)
      rw [hbij, hsum1]
    calc (∑ i : Fin 5, (univ.filter (fun j : Fin 5 => G.Adj (w i) (w j))).card)
        ≤ ∑ i : Fin 5, ((if i ∈ D then 1 else 0) + (if i + 3 ∈ D then 1 else 0)) :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = D.card + D.card := by rw [Finset.sum_add_distrib, hsum1, hsum2]
      _ ≤ 2 := by omega
  -- Swap double sum between Fin 5 and U
  have hcross_eq :
      (∑ i : Fin 5, ((G.neighborFinset (w i)) ∩ U).card) =
      ∑ u ∈ U, (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card := by
    have lhs_eq : ∀ i : Fin 5, ((G.neighborFinset (w i)) ∩ U).card =
        ∑ u ∈ U, if G.Adj u (w i) then 1 else 0 := by
      intro i
      have hflt : (G.neighborFinset (w i)) ∩ U = U.filter (fun u => G.Adj u (w i)) := by
        ext u; simp [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset, adj_comm, and_comm]
      rw [hflt, Finset.sum_boole]; simp
    have rhs_eq : ∀ u ∈ U, (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card =
        ∑ i : Fin 5, if G.Adj u (w i) then 1 else 0 := by
      intro u _; rw [Finset.sum_boole]; simp
    rw [Finset.sum_congr rfl fun i _ => lhs_eq i, Finset.sum_comm,
      Finset.sum_congr rfl rhs_eq]
  have hu_le2_U : ∀ u ∈ U, (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card ≤ 2 := by
    intro u hu
    have hu_out := (Finset.mem_sdiff.mp hu).2
    exact hu_le2 u
      (fun i h => hu_out (h ▸ Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
      (fun i h => hu_out (h ▸ Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
  have htotal10 :
      (∑ i : Fin 5, (univ.filter (fun j : Fin 5 => G.Adj (w i) (w j))).card) +
      (∑ u ∈ U, (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card) = 10 := by
    rw [← hcross_eq, ← Finset.sum_add_distrib]
    calc ∑ i : Fin 5, ((univ.filter (fun j : Fin 5 => G.Adj (w i) (w j))).card +
            ((G.neighborFinset (w i)) ∩ U).card)
        = ∑ _i : Fin 5, 2 := Finset.sum_congr rfl fun i _ => hw_deg_split i
      _ = 10 := by simp
  have hcross_le8 : (∑ u ∈ U, (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card) ≤ 8 := by
    calc (∑ u ∈ U, (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card)
        ≤ ∑ _u ∈ U, 2 := Finset.sum_le_sum hu_le2_U
      _ = 8 := by rw [Finset.sum_const, hU_card, smul_eq_mul]
  have hcross_eq8 : (∑ u ∈ U, (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card) = ∑ _u ∈ U, 2 := by
    have h8 : ∑ _u ∈ U, 2 = 8 := by rw [Finset.sum_const, hU_card, smul_eq_mul]
    omega
  have hu_eq2 : ∀ u ∈ U, (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card = 2 :=
    (Finset.sum_eq_sum_iff_of_le hu_le2_U).mp hcross_eq8
  -- Every u ∈ U therefore has exactly 1 neighbor in U
  have hu_U_deg : ∀ u ∈ U, ((G.neighborFinset u) ∩ U).card = 1 := by
    intro u hu
    have hpart : G.neighborFinset u = ((G.neighborFinset u) ∩ W) ∪ ((G.neighborFinset u) ∩ U) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hz
        by_cases hzCU : z ∈ C ∪ W
        · rcases Finset.mem_union.mp hzCU with hzC | hzW
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzC
            exact (hu_no_C u hu i ((G.mem_neighborFinset _ _).mp hz)).elim
          · exact Or.inl ⟨hz, hzW⟩
        · exact Or.inr ⟨hz, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzCU⟩⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hdWU : Disjoint ((G.neighborFinset u) ∩ W) ((G.neighborFinset u) ∩ U) := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz2).2).2
        (Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hz1).2))
    have himg : (G.neighborFinset u) ∩ W =
        (univ.filter (fun i : Fin 5 => G.Adj u (w i))).image w := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        W, G.mem_neighborFinset]
      constructor
      · rintro ⟨hadj, i, _, rfl⟩; exact ⟨i, hadj, rfl⟩
      · rintro ⟨i, hadj, rfl⟩; exact ⟨hadj, i, rfl⟩
    have hc3 := congrArg Finset.card hpart
    rw [G.card_neighborFinset_eq_degree, hdeg u, Finset.card_union_of_disjoint hdWU,
      himg, Finset.card_image_of_injective _ w.injective, hu_eq2 u hu] at hc3
    omega
  obtain ⟨u1, hu1U⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  obtain ⟨u2, hu2_inter⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset u1) ∩ U).card by
    rw [hu_U_deg u1 hu1U]; decide)
  obtain ⟨hu12_mem, hu2U⟩ := Finset.mem_inter.mp hu2_inter
  have hu12 : G.Adj u1 u2 := (G.mem_neighborFinset u1 u2).mp hu12_mem
  let S1 : Finset (Fin 5) := univ.filter (fun i : Fin 5 => G.Adj u1 (w i))
  let S2 : Finset (Fin 5) := univ.filter (fun i : Fin 5 => G.Adj u2 (w i))
  have hdisj_S12 : Disjoint S1 S2 := by
    refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
    exact tri u1 u2 (w i) hu12 (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2.symm
  have hnc_U : ∀ u ∈ U, ∀ i : Fin 5,
      ¬ (i ∈ univ.filter (fun j : Fin 5 => G.Adj u (w j)) ∧
         i + 1 ∈ univ.filter (fun j : Fin 5 => G.Adj u (w j))) := by
    rintro u hu i ⟨hi1, hi2⟩
    have hu_out := (Finset.mem_sdiff.mp hu).2
    have huc : ∀ j, u ≠ c j := fun j h =>
      hu_out (h ▸ Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    have huw : ∀ j, u ≠ w j := fun j h =>
      hu_out (h ▸ Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    have h04 : G.Adj (c i) (c (i + 4)) := c_prev i
    have h43 : G.Adj (c (i + 4)) (c (i + 3)) := by
      have := (c_step (i + 3)).symm; simpa [add_assoc] using this
    have h32 : G.Adj (c (i + 3)) (c (i + 2)) := by
      have := (c_step (i + 2)).symm; simpa [add_assoc] using this
    have h21 : G.Adj (c (i + 2)) (c (i + 1)) := by
      have := (c_step (i + 1)).symm; simpa [add_assoc] using this
    apply no8
    apply copy_eight G u (w i) (c i) (c (i + 4)) (c (i + 3)) (c (i + 2)) (c (i + 1)) (w (i + 1))
      (Finset.mem_filter.mp hi1).2 (hw_adj i).symm h04 h43 h32 h21
      (hw_adj (i + 1)) (Finset.mem_filter.mp hi2).2.symm
    exact nodup_eight
      (huw i) (huc i) (huc (i + 4)) (huc (i + 3)) (huc (i + 2)) (huc (i + 1)) (huw (i + 1))
      (hcw i i).symm (hcw (i + 4) i).symm (hcw (i + 3) i).symm (hcw (i + 2) i).symm
      (hcw (i + 1) i).symm (fun h => fin5_ne0 i 1 (by decide) (w.injective h))
      (fun h => fin5_ne0 i 4 (by decide) (c.injective h))
      (fun h => fin5_ne0 i 3 (by decide) (c.injective h))
      (fun h => fin5_ne0 i 2 (by decide) (c.injective h))
      (fun h => fin5_ne0 i 1 (by decide) (c.injective h)) (hcw i (i + 1))
      (fun h => fin5_add_ne i 4 3 (by decide) (c.injective h))
      (fun h => fin5_add_ne i 4 2 (by decide) (c.injective h))
      (fun h => fin5_add_ne i 4 1 (by decide) (c.injective h))
      (hcw (i + 4) (i + 1))
      (fun h => fin5_add_ne i 3 2 (by decide) (c.injective h))
      (fun h => fin5_add_ne i 3 1 (by decide) (c.injective h)) (hcw (i + 3) (i + 1))
      (fun h => fin5_add_ne i 2 1 (by decide) (c.injective h)) (hcw (i + 2) (i + 1))
      (hcw (i + 1) (i + 1))
  -- Build explicit C8 from any ua ~ ub in U with ua ~ w i and ub ~ w (i + 3)
  have make_u_c8 : ∀ ua ub : Fin 14, ua ∈ U → ub ∈ U → G.Adj ua ub →
      ∀ i : Fin 5, G.Adj ua (w i) → G.Adj ub (w (i + 3)) → cycleGraph 8 ⊑ G := by
    intro ua ub hua hub hab i haui hbu3
    have hua_out := (Finset.mem_sdiff.mp hua).2
    have hub_out := (Finset.mem_sdiff.mp hub).2
    have hauc : ∀ j, ua ≠ c j := fun j h =>
      hua_out (h ▸ Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    have hauw : ∀ j, ua ≠ w j := fun j h =>
      hua_out (h ▸ Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    have hbuc : ∀ j, ub ≠ c j := fun j h =>
      hub_out (h ▸ Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    have hbuw : ∀ j, ub ≠ w j := fun j h =>
      hub_out (h ▸ Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    have h01 : G.Adj (c i) (c (i + 1)) := c_step i
    have h12 : G.Adj (c (i + 1)) (c (i + 2)) := by simpa [add_assoc] using c_step (i + 1)
    have h23 : G.Adj (c (i + 2)) (c (i + 3)) := by simpa [add_assoc] using c_step (i + 2)
    apply copy_eight G ua (w i) (c i) (c (i + 1)) (c (i + 2)) (c (i + 3)) (w (i + 3)) ub
      haui (hw_adj i).symm h01 h12 h23 (hw_adj (i + 3)) hbu3.symm hab.symm
    exact nodup_eight
      (hauw i) (hauc i) (hauc (i + 1)) (hauc (i + 2)) (hauc (i + 3)) (hauw (i + 3)) hab.ne
      (hcw i i).symm (hcw (i + 1) i).symm (hcw (i + 2) i).symm (hcw (i + 3) i).symm
      (fun h => fin5_ne0 i 3 (by decide) (w.injective h)) (hbuw i).symm
      (fun h => fin5_ne0 i 1 (by decide) (c.injective h))
      (fun h => fin5_ne0 i 2 (by decide) (c.injective h))
      (fun h => fin5_ne0 i 3 (by decide) (c.injective h))
      (hcw i (i + 3)) (hbuc i).symm
      (fun h => fin5_add_ne i 1 2 (by decide) (c.injective h))
      (fun h => fin5_add_ne i 1 3 (by decide) (c.injective h)) (hcw (i + 1) (i + 3))
      (hbuc (i + 1)).symm
      (fun h => fin5_add_ne i 2 3 (by decide) (c.injective h)) (hcw (i + 2) (i + 3)) (hbuc (i + 2)).symm
      (hcw (i + 3) (i + 3)) (hbuc (i + 3)).symm
      (hbuw (i + 3)).symm
  obtain ⟨i, hi_pair⟩ := fin5_disjoint_nonconsec_pair S1 S2
    (hu_eq2 u1 hu1U) (hu_eq2 u2 hu2U) hdisj_S12 (hnc_U u1 hu1U) (hnc_U u2 hu2U)
  rcases hi_pair with ⟨hi1, hi2⟩ | ⟨hi2, hi1⟩
  · exact no8 (make_u_c8 u1 u2 hu1U hu2U hu12 i
      (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2)
  · exact no8 (make_u_c8 u2 u1 hu2U hu1U hu12.symm i
      (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2)

/- ### Part 2: Distance-2 sphere `S₂(x)` analysis for `girth ≥ 6` (`¬ cycleGraph 5 ⊑ G`) -/

private lemma two_isolated_in_R_has_c8 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    {x u1 u2 u3 y1 y2 : Fin n}
    (hxu1 : G.Adj x u1) (hxu2 : G.Adj x u2) (hxu3 : G.Adj x u3)
    (hu12 : u1 ≠ u2) (hu13 : u1 ≠ u3) (hu23 : u2 ≠ u3)
    (hdisj_BS : Disjoint ({x, u1, u2, u3} : Finset (Fin n))
      ((G.neighborFinset u1).erase x ∪ (G.neighborFinset u2).erase x ∪ (G.neighborFinset u3).erase x))
    (hy1_out : y1 ∉ ({x, u1, u2, u3} : Finset (Fin n)) ∪
      ((G.neighborFinset u1).erase x ∪ (G.neighborFinset u2).erase x ∪ (G.neighborFinset u3).erase x))
    (hy2_out : y2 ∉ ({x, u1, u2, u3} : Finset (Fin n)) ∪
      ((G.neighborFinset u1).erase x ∪ (G.neighborFinset u2).erase x ∪ (G.neighborFinset u3).erase x))
    (hy12_ne : y1 ≠ y2)
    (hy1_sub : G.neighborFinset y1 ⊆
      (G.neighborFinset u1).erase x ∪ (G.neighborFinset u2).erase x ∪ (G.neighborFinset u3).erase x)
    (hy2_sub : G.neighborFinset y2 ⊆
      (G.neighborFinset u1).erase x ∪ (G.neighborFinset u2).erase x ∪ (G.neighborFinset u3).erase x) :
    cycleGraph 8 ⊑ G := by
  let B' : Finset (Fin n) := {x, u1, u2, u3}
  let S1 := (G.neighborFinset u1).erase x
  let S2 := (G.neighborFinset u2).erase x
  let S3 := (G.neighborFinset u3).erase x
  have hu1B : u1 ∈ B' := by simp [B']
  have hu2B : u2 ∈ B' := by simp [B']
  have hu3B : u3 ∈ B' := by simp [B']
  have inS1 : ∀ z ∈ S1, z ∈ S1 ∪ S2 ∪ S3 := fun _ h =>
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h)))
  have inS2 : ∀ z ∈ S2, z ∈ S1 ∪ S2 ∪ S3 := fun _ h =>
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h)))
  have inS3 : ∀ z ∈ S3, z ∈ S1 ∪ S2 ∪ S3 := fun _ h =>
    Finset.mem_union.mpr (Or.inr h)
  have hS_disj12 : Disjoint S1 S2 := by
    refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
    obtain ⟨hwx, hwu1⟩ := Finset.mem_erase.mp hw1
    obtain ⟨_, hwu2⟩ := Finset.mem_erase.mp hw2
    exact hwx (common_unique pair hu12 hxu1.symm hxu2.symm
      ((G.mem_neighborFinset u1 w).mp hwu1) ((G.mem_neighborFinset u2 w).mp hwu2)).symm
  have hS_disj13 : Disjoint S1 S3 := by
    refine Finset.disjoint_left.mpr fun w hw1 hw3 => ?_
    obtain ⟨hwx, hwu1⟩ := Finset.mem_erase.mp hw1
    obtain ⟨_, hwu3⟩ := Finset.mem_erase.mp hw3
    exact hwx (common_unique pair hu13 hxu1.symm hxu3.symm
      ((G.mem_neighborFinset u1 w).mp hwu1) ((G.mem_neighborFinset u3 w).mp hwu3)).symm
  have hS_disj23 : Disjoint S2 S3 := by
    refine Finset.disjoint_left.mpr fun w hw2 hw3 => ?_
    obtain ⟨hwx, hwu2⟩ := Finset.mem_erase.mp hw2
    obtain ⟨_, hwu3⟩ := Finset.mem_erase.mp hw3
    exact hwx (common_unique pair hu23 hxu2.symm hxu3.symm
      ((G.mem_neighborFinset u2 w).mp hwu2) ((G.mem_neighborFinset u3 w).mp hwu3)).symm
  have hy_one_each : ∀ y, (y = y1 ∨ y = y2) →
      ((G.neighborFinset y) ∩ S1).card = 1 ∧
      ((G.neighborFinset y) ∩ S2).card = 1 ∧
      ((G.neighborFinset y) ∩ S3).card = 1 := by
    intro y hy
    have hy_out : y ∉ B' ∪ (S1 ∪ S2 ∪ S3) := by rcases hy with rfl | rfl <;> assumption
    have hsub : G.neighborFinset y ⊆ S1 ∪ S2 ∪ S3 := by rcases hy with rfl | rfl <;> assumption
    have hle1 : ((G.neighborFinset y) ∩ S1).card ≤ 1 :=
      (Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset _ _))).trans
        (pair y u1 (fun h => hy_out (Finset.mem_union.mpr (Or.inl (h ▸ hu1B)))))
    have hle2 : ((G.neighborFinset y) ∩ S2).card ≤ 1 :=
      (Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset _ _))).trans
        (pair y u2 (fun h => hy_out (Finset.mem_union.mpr (Or.inl (h ▸ hu2B)))))
    have hle3 : ((G.neighborFinset y) ∩ S3).card ≤ 1 :=
      (Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset _ _))).trans
        (pair y u3 (fun h => hy_out (Finset.mem_union.mpr (Or.inl (h ▸ hu3B)))))
    have heq : G.neighborFinset y =
        ((G.neighborFinset y) ∩ S1) ∪ ((G.neighborFinset y) ∩ S2) ∪ ((G.neighborFinset y) ∩ S3) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hz
        rcases Finset.mem_union.mp (hsub hz) with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact Or.inl (Or.inl ⟨hz, h1⟩)
          · exact Or.inl (Or.inr ⟨hz, h2⟩)
        · exact Or.inr ⟨hz, h3⟩
      · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
    have hd12 : Disjoint ((G.neighborFinset y) ∩ S1) ((G.neighborFinset y) ∩ S2) :=
      hS_disj12.mono Finset.inter_subset_right Finset.inter_subset_right
    have hd13 : Disjoint ((G.neighborFinset y) ∩ S1) ((G.neighborFinset y) ∩ S3) :=
      hS_disj13.mono Finset.inter_subset_right Finset.inter_subset_right
    have hd23 : Disjoint ((G.neighborFinset y) ∩ S2) ((G.neighborFinset y) ∩ S3) :=
      hS_disj23.mono Finset.inter_subset_right Finset.inter_subset_right
    have hc := congrArg Finset.card heq
    rw [G.card_neighborFinset_eq_degree, hdeg y,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12] at hc
    omega
  obtain ⟨c11, c12, c13⟩ := hy_one_each y1 (Or.inl rfl)
  obtain ⟨c21, c22, c23⟩ := hy_one_each y2 (Or.inr rfl)
  obtain ⟨a1, ha1_eq⟩ := Finset.card_eq_one.mp c11
  obtain ⟨a2, ha2_eq⟩ := Finset.card_eq_one.mp c12
  obtain ⟨a3, ha3_eq⟩ := Finset.card_eq_one.mp c13
  obtain ⟨b1, hb1_eq⟩ := Finset.card_eq_one.mp c21
  obtain ⟨b2, hb2_eq⟩ := Finset.card_eq_one.mp c22
  obtain ⟨b3, hb3_eq⟩ := Finset.card_eq_one.mp c23
  have ha1_m : a1 ∈ (G.neighborFinset y1) ∩ S1 := by rw [ha1_eq]; simp
  have ha2_m : a2 ∈ (G.neighborFinset y1) ∩ S2 := by rw [ha2_eq]; simp
  have ha3_m : a3 ∈ (G.neighborFinset y1) ∩ S3 := by rw [ha3_eq]; simp
  have hb1_m : b1 ∈ (G.neighborFinset y2) ∩ S1 := by rw [hb1_eq]; simp
  have hb2_m : b2 ∈ (G.neighborFinset y2) ∩ S2 := by rw [hb2_eq]; simp
  have hb3_m : b3 ∈ (G.neighborFinset y2) ∩ S3 := by rw [hb3_eq]; simp
  have hnot_two_eq : (a1 ≠ b1 ∧ a2 ≠ b2) ∨ (a1 ≠ b1 ∧ a3 ≠ b3) ∨ (a2 ≠ b2 ∧ a3 ≠ b3) := by
    by_contra hbad
    push Not at hbad
    by_cases h1 : a1 = b1
    · by_cases h2 : a2 = b2
      · have hne12 : a1 ≠ a2 := fun h =>
          Finset.disjoint_left.mp hS_disj12 (Finset.mem_inter.mp ha1_m).2 (h ▸ (Finset.mem_inter.mp ha2_m).2)
        exact hne12 (common_unique pair hy12_ne
          ((G.mem_neighborFinset y1 a1).mp (Finset.mem_inter.mp ha1_m).1)
          (h1 ▸ (G.mem_neighborFinset y2 b1).mp (Finset.mem_inter.mp hb1_m).1)
          ((G.mem_neighborFinset y1 a2).mp (Finset.mem_inter.mp ha2_m).1)
          (h2 ▸ (G.mem_neighborFinset y2 b2).mp (Finset.mem_inter.mp hb2_m).1))
      · have h3 : a3 = b3 := hbad.2.2 h2
        have hne13 : a1 ≠ a3 := fun h =>
          Finset.disjoint_left.mp hS_disj13 (Finset.mem_inter.mp ha1_m).2 (h ▸ (Finset.mem_inter.mp ha3_m).2)
        exact hne13 (common_unique pair hy12_ne
          ((G.mem_neighborFinset y1 a1).mp (Finset.mem_inter.mp ha1_m).1)
          (h1 ▸ (G.mem_neighborFinset y2 b1).mp (Finset.mem_inter.mp hb1_m).1)
          ((G.mem_neighborFinset y1 a3).mp (Finset.mem_inter.mp ha3_m).1)
          (h3 ▸ (G.mem_neighborFinset y2 b3).mp (Finset.mem_inter.mp hb3_m).1))
    · have h2 : a2 = b2 := hbad.1 h1
      have h3 : a3 = b3 := hbad.2.1 h1
      have hne23 : a2 ≠ a3 := fun h =>
        Finset.disjoint_left.mp hS_disj23 (Finset.mem_inter.mp ha2_m).2 (h ▸ (Finset.mem_inter.mp ha3_m).2)
      exact hne23 (common_unique pair hy12_ne
        ((G.mem_neighborFinset y1 a2).mp (Finset.mem_inter.mp ha2_m).1)
        (h2 ▸ (G.mem_neighborFinset y2 b2).mp (Finset.mem_inter.mp hb2_m).1)
        ((G.mem_neighborFinset y1 a3).mp (Finset.mem_inter.mp ha3_m).1)
        (h3 ▸ (G.mem_neighborFinset y2 b3).mp (Finset.mem_inter.mp hb3_m).1))
  have make8 : ∀ vi vj ai bi aj bj : Fin n,
      vi ∈ ({u1, u2, u3} : Finset (Fin n)) → vj ∈ ({u1, u2, u3} : Finset (Fin n)) → vi ≠ vj →
      ai ∈ (G.neighborFinset vi).erase x → bi ∈ (G.neighborFinset vi).erase x → ai ≠ bi →
      aj ∈ (G.neighborFinset vj).erase x → bj ∈ (G.neighborFinset vj).erase x → aj ≠ bj →
      ai ∈ S1 ∪ S2 ∪ S3 → bi ∈ S1 ∪ S2 ∪ S3 → aj ∈ S1 ∪ S2 ∪ S3 → bj ∈ S1 ∪ S2 ∪ S3 →
      Disjoint ((G.neighborFinset vi).erase x) ((G.neighborFinset vj).erase x) →
      G.Adj y1 ai → G.Adj y1 aj → G.Adj y2 bi → G.Adj y2 bj →
      cycleGraph 8 ⊑ G := by
    intro vi vj ai bi aj bj hvi hvj hvivj hai hbi haibi haj hbj hajbj haiS hbiS hajS hbjS hdisj hy1ai hy1aj hy2bi hy2bj
    apply copy_eight G vi ai y1 aj vj bj y2 bi
      ((G.mem_neighborFinset vi ai).mp (Finset.mem_erase.mp hai).2)
      hy1ai.symm hy1aj
      ((G.mem_neighborFinset vj aj).mp (Finset.mem_erase.mp haj).2).symm
      ((G.mem_neighborFinset vj bj).mp (Finset.mem_erase.mp hbj).2)
      hy2bj.symm hy2bi
      ((G.mem_neighborFinset vi bi).mp (Finset.mem_erase.mp hbi).2).symm
    have hviU : vi ∈ B' := Finset.mem_insert_of_mem hvi
    have hvjU : vj ∈ B' := Finset.mem_insert_of_mem hvj
    have ne_BS : ∀ u ∈ B', ∀ s ∈ S1 ∪ S2 ∪ S3, u ≠ s := fun u hu s hs h =>
      Finset.disjoint_left.mp hdisj_BS hu (h ▸ hs)
    have ne_ij : ∀ a ∈ (G.neighborFinset vi).erase x, ∀ b ∈ (G.neighborFinset vj).erase x, a ≠ b :=
      fun a ha b hb h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
    have ne_y1B : ∀ u ∈ B', y1 ≠ u := fun u hu h => hy1_out (h ▸ Finset.mem_union.mpr (Or.inl hu))
    have ne_y2B : ∀ u ∈ B', y2 ≠ u := fun u hu h => hy2_out (h ▸ Finset.mem_union.mpr (Or.inl hu))
    have ne_y1S : ∀ s ∈ S1 ∪ S2 ∪ S3, y1 ≠ s := fun s hs h => hy1_out (h ▸ Finset.mem_union.mpr (Or.inr hs))
    have ne_y2S : ∀ s ∈ S1 ∪ S2 ∪ S3, y2 ≠ s := fun s hs h => hy2_out (h ▸ Finset.mem_union.mpr (Or.inr hs))
    exact nodup_eight
      (ne_BS vi hviU ai haiS) (ne_y1B vi hviU).symm (ne_BS vi hviU aj hajS) hvivj
      (ne_BS vi hviU bj hbjS) (ne_y2B vi hviU).symm (ne_BS vi hviU bi hbiS)
      (ne_y1S ai haiS).symm (ne_ij ai hai aj haj) (ne_BS vj hvjU ai haiS).symm
      (ne_ij ai hai bj hbj) (ne_y2S ai haiS).symm haibi
      (ne_y1S aj hajS) (ne_y1B vj hvjU) (ne_y1S bj hbjS) hy12_ne (ne_y1S bi hbiS)
      (ne_BS vj hvjU aj hajS).symm hajbj (ne_y2S aj hajS).symm (ne_ij bi hbi aj haj).symm
      (ne_BS vj hvjU bj hbjS) (ne_y2B vj hvjU).symm (ne_BS vj hvjU bi hbiS)
      (ne_y2S bj hbjS).symm (ne_ij bi hbi bj hbj).symm
      (ne_y2S bi hbiS)
  rcases hnot_two_eq with ⟨hn1, hn2⟩ | ⟨hn1, hn3⟩ | ⟨hn2, hn3⟩
  · exact make8 u1 u2 a1 b1 a2 b2 (by simp) (by simp) hu12
      (Finset.mem_inter.mp ha1_m).2 (Finset.mem_inter.mp hb1_m).2 hn1
      (Finset.mem_inter.mp ha2_m).2 (Finset.mem_inter.mp hb2_m).2 hn2
      (inS1 a1 (Finset.mem_inter.mp ha1_m).2) (inS1 b1 (Finset.mem_inter.mp hb1_m).2)
      (inS2 a2 (Finset.mem_inter.mp ha2_m).2) (inS2 b2 (Finset.mem_inter.mp hb2_m).2)
      hS_disj12
      ((G.mem_neighborFinset y1 a1).mp (Finset.mem_inter.mp ha1_m).1)
      ((G.mem_neighborFinset y1 a2).mp (Finset.mem_inter.mp ha2_m).1)
      ((G.mem_neighborFinset y2 b1).mp (Finset.mem_inter.mp hb1_m).1)
      ((G.mem_neighborFinset y2 b2).mp (Finset.mem_inter.mp hb2_m).1)
  · exact make8 u1 u3 a1 b1 a3 b3 (by simp) (by simp) hu13
      (Finset.mem_inter.mp ha1_m).2 (Finset.mem_inter.mp hb1_m).2 hn1
      (Finset.mem_inter.mp ha3_m).2 (Finset.mem_inter.mp hb3_m).2 hn3
      (inS1 a1 (Finset.mem_inter.mp ha1_m).2) (inS1 b1 (Finset.mem_inter.mp hb1_m).2)
      (inS3 a3 (Finset.mem_inter.mp ha3_m).2) (inS3 b3 (Finset.mem_inter.mp hb3_m).2)
      hS_disj13
      ((G.mem_neighborFinset y1 a1).mp (Finset.mem_inter.mp ha1_m).1)
      ((G.mem_neighborFinset y1 a3).mp (Finset.mem_inter.mp ha3_m).1)
      ((G.mem_neighborFinset y2 b1).mp (Finset.mem_inter.mp hb1_m).1)
      ((G.mem_neighborFinset y2 b3).mp (Finset.mem_inter.mp hb3_m).1)
  · exact make8 u2 u3 a2 b2 a3 b3 (by simp) (by simp) hu23
      (Finset.mem_inter.mp ha2_m).2 (Finset.mem_inter.mp hb2_m).2 hn2
      (Finset.mem_inter.mp ha3_m).2 (Finset.mem_inter.mp hb3_m).2 hn3
      (inS2 a2 (Finset.mem_inter.mp ha2_m).2) (inS2 b2 (Finset.mem_inter.mp hb2_m).2)
      (inS3 a3 (Finset.mem_inter.mp ha3_m).2) (inS3 b3 (Finset.mem_inter.mp hb3_m).2)
      hS_disj23
      ((G.mem_neighborFinset y1 a2).mp (Finset.mem_inter.mp ha2_m).1)
      ((G.mem_neighborFinset y1 a3).mp (Finset.mem_inter.mp ha3_m).1)
      ((G.mem_neighborFinset y2 b2).mp (Finset.mem_inter.mp hb2_m).1)
      ((G.mem_neighborFinset y2 b3).mp (Finset.mem_inter.mp hb3_m).1)

/-- Common distance-`≤ 2` decomposition around `x` when `G` is cubic of girth `≥ 6` (`¬ C5`). -/
private lemma girth6_ball_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (no5 : ¬ cycleGraph 5 ⊑ G)
    (x : Fin n) :
    ∃ u1 u2 u3 : Fin n,
      G.Adj x u1 ∧ G.Adj x u2 ∧ G.Adj x u3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧
      let B' : Finset (Fin n) := {x, u1, u2, u3}
      let S1 := (G.neighborFinset u1).erase x
      let S2 := (G.neighborFinset u2).erase x
      let S3 := (G.neighborFinset u3).erase x
      let S := S1 ∪ S2 ∪ S3
      let U := B' ∪ S
      let R := univ \ U
      Disjoint B' S ∧ U.card = 10 ∧
      (∀ s ∈ S, ((G.neighborFinset s) ∩ R).card = 2) ∧
      (∀ y ∈ R, G.neighborFinset y ⊆ S ∪ R) ∧
      (∑ y ∈ R, ((G.neighborFinset y) ∩ S).card) = 12 := by
  have hBx_card : (G.neighborFinset x).card = 3 := by
    rw [G.card_neighborFinset_eq_degree, hdeg x]
  obtain ⟨u1, u2, u3, hu12, hu13, hu23, hBx⟩ := Finset.card_eq_three.mp hBx_card
  have hxu1 : G.Adj x u1 := (G.mem_neighborFinset x u1).mp (by rw [hBx]; simp)
  have hxu2 : G.Adj x u2 := (G.mem_neighborFinset x u2).mp (by rw [hBx]; simp)
  have hxu3 : G.Adj x u3 := (G.mem_neighborFinset x u3).mp (by rw [hBx]; simp)
  refine ⟨u1, u2, u3, hxu1, hxu2, hxu3, hu12, hu13, hu23, ?_⟩
  dsimp only
  let B' : Finset (Fin n) := {x, u1, u2, u3}
  let S1 := (G.neighborFinset u1).erase x
  let S2 := (G.neighborFinset u2).erase x
  let S3 := (G.neighborFinset u3).erase x
  let S := S1 ∪ S2 ∪ S3
  let U := B' ∪ S
  let R := univ \ U
  have hS1_card : S1.card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u1 x).mpr hxu1.symm),
      G.card_neighborFinset_eq_degree, hdeg u1]
  have hS2_card : S2.card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u2 x).mpr hxu2.symm),
      G.card_neighborFinset_eq_degree, hdeg u2]
  have hS3_card : S3.card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u3 x).mpr hxu3.symm),
      G.card_neighborFinset_eq_degree, hdeg u3]
  have hS_disj12 : Disjoint S1 S2 := by
    refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
    exact (Finset.mem_erase.mp hw1).1 (common_unique pair hu12 hxu1.symm hxu2.symm
      ((G.mem_neighborFinset u1 w).mp (Finset.mem_erase.mp hw1).2)
      ((G.mem_neighborFinset u2 w).mp (Finset.mem_erase.mp hw2).2)).symm
  have hS_disj13 : Disjoint S1 S3 := by
    refine Finset.disjoint_left.mpr fun w hw1 hw3 => ?_
    exact (Finset.mem_erase.mp hw1).1 (common_unique pair hu13 hxu1.symm hxu3.symm
      ((G.mem_neighborFinset u1 w).mp (Finset.mem_erase.mp hw1).2)
      ((G.mem_neighborFinset u3 w).mp (Finset.mem_erase.mp hw3).2)).symm
  have hS_disj23 : Disjoint S2 S3 := by
    refine Finset.disjoint_left.mpr fun w hw2 hw3 => ?_
    exact (Finset.mem_erase.mp hw2).1 (common_unique pair hu23 hxu2.symm hxu3.symm
      ((G.mem_neighborFinset u2 w).mp (Finset.mem_erase.mp hw2).2)
      ((G.mem_neighborFinset u3 w).mp (Finset.mem_erase.mp hw3).2)).symm
  have hdisj_BS : Disjoint B' S := by
    refine Finset.disjoint_left.mpr fun z hzB hzS => ?_
    have hzx : z ≠ x := by
      rcases Finset.mem_union.mp hzS with hz12 | hz3
      · rcases Finset.mem_union.mp hz12 with hz1 | hz2
        · exact (Finset.mem_erase.mp hz1).1
        · exact (Finset.mem_erase.mp hz2).1
      · exact (Finset.mem_erase.mp hz3).1
    have hxz : G.Adj x z := by
      simp only [B', Finset.mem_insert, Finset.mem_singleton] at hzB
      rcases hzB with rfl | rfl | rfl | rfl
      · exact (hzx rfl).elim
      · exact hxu1
      · exact hxu2
      · exact hxu3
    rcases Finset.mem_union.mp hzS with hz12 | hz3
    · rcases Finset.mem_union.mp hz12 with hz1 | hz2
      · exact tri x u1 z hxu1 ((G.mem_neighborFinset u1 z).mp (Finset.mem_erase.mp hz1).2) hxz.symm
      · exact tri x u2 z hxu2 ((G.mem_neighborFinset u2 z).mp (Finset.mem_erase.mp hz2).2) hxz.symm
    · exact tri x u3 z hxu3 ((G.mem_neighborFinset u3 z).mp (Finset.mem_erase.mp hz3).2) hxz.symm
  have hS_card : S.card = 6 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hS_disj13, hS_disj23⟩),
      Finset.card_union_of_disjoint hS_disj12, hS1_card, hS2_card, hS3_card]
  have hU_card : U.card = 10 := by
    have hB4 : B'.card = 4 := by simp [B', hxu1.ne, hxu2.ne, hxu3.ne, hu12, hu13, hu23]
    rw [Finset.card_union_of_disjoint hdisj_BS, hB4, hS_card]
  -- S is an independent set because G has no 3-cycle and no 5-cycle
  have hS_branch : ∀ s ∈ S, ∃ ui ∈ ({u1, u2, u3} : Finset (Fin n)), s ∈ (G.neighborFinset ui).erase x := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs12 | hs3
    · rcases Finset.mem_union.mp hs12 with hs1 | hs2
      · exact ⟨u1, by simp, hs1⟩
      · exact ⟨u2, by simp, hs2⟩
    · exact ⟨u3, by simp, hs3⟩
  have hS_indep : ∀ s ∈ S, ∀ t ∈ S, ¬ G.Adj s t := by
    intro s hs t ht hst
    obtain ⟨ui, hui, hsi⟩ := hS_branch s hs
    obtain ⟨uj, huj, htj⟩ := hS_branch t ht
    have hxui : G.Adj x ui := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hui
      rcases hui with rfl | rfl | rfl <;> assumption
    have hxuj : G.Adj x uj := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at huj
      rcases huj with rfl | rfl | rfl <;> assumption
    have huis : G.Adj ui s := (G.mem_neighborFinset ui s).mp (Finset.mem_erase.mp hsi).2
    have hujt : G.Adj uj t := (G.mem_neighborFinset uj t).mp (Finset.mem_erase.mp htj).2
    by_cases huij : ui = uj
    · subst huij
      exact tri ui s t huis hst hujt.symm
    · apply no5
      have hsB : ∀ b ∈ B', b ≠ s := fun b hb h => Finset.disjoint_left.mp hdisj_BS hb (h ▸ hs)
      have htB : ∀ b ∈ B', b ≠ t := fun b hb h => Finset.disjoint_left.mp hdisj_BS hb (h ▸ ht)
      exact copy_five G x ui s t uj hxui huis hst hujt.symm hxuj.symm
        (nodup_five hxui.ne (hsB x (by simp [B'])) (htB x (by simp [B'])) hxuj.ne
          (hsB ui (Finset.mem_insert_of_mem hui)) (htB ui (Finset.mem_insert_of_mem hui)) huij
          hst.ne (hsB uj (Finset.mem_insert_of_mem huj)).symm
          (htB uj (Finset.mem_insert_of_mem huj)).symm)
  -- Each s ∈ S has unique neighbor in B' (its parent ui) and 2 neighbors in R
  have hs_R2 : ∀ s ∈ S, ((G.neighborFinset s) ∩ R).card = 2 := by
    intro s hs
    obtain ⟨ui, hui, hsi⟩ := hS_branch s hs
    have hxui : G.Adj x ui := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hui
      rcases hui with rfl | rfl | rfl <;> assumption
    have huis : G.Adj ui s := (G.mem_neighborFinset ui s).mp (Finset.mem_erase.mp hsi).2
    have hsx : s ≠ x := (Finset.mem_erase.mp hsi).1
    have hsub : (G.neighborFinset s).erase ui = (G.neighborFinset s) ∩ R := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_inter]
      constructor
      · rintro ⟨hzui, hzs⟩
        have hsz : G.Adj s z := (G.mem_neighborFinset s z).mp hzs
        refine ⟨hzs, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzU => ?_⟩⟩
        rcases Finset.mem_union.mp hzU with hzB | hzS
        · simp only [B', Finset.mem_insert, Finset.mem_singleton] at hzB
          rcases hzB with hzx' | hzu1' | hzu2' | hzu3'
          · rw [hzx'] at hsz; exact tri x ui s hxui huis hsz
          · rw [hzu1'] at hsz hzui; exact hzui (common_unique pair hsx huis.symm hxui hsz hxu1).symm
          · rw [hzu2'] at hsz hzui; exact hzui (common_unique pair hsx huis.symm hxui hsz hxu2).symm
          · rw [hzu3'] at hsz hzui; exact hzui (common_unique pair hsx huis.symm hxui hsz hxu3).symm
        · exact hS_indep s hs z hzS hsz
      · rintro ⟨hzs, hzR⟩
        refine ⟨fun h => ?_, hzs⟩
        exact (Finset.mem_sdiff.mp hzR).2
          (h ▸ Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem hui)))
    have hc : ((G.neighborFinset s).erase ui).card = 2 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset s ui).mpr huis.symm),
        G.card_neighborFinset_eq_degree, hdeg s]
    rwa [hsub] at hc
  have hy_sub_SR : ∀ y ∈ R, G.neighborFinset y ⊆ S ∪ R := by
    intro y hyR z hzy
    have hy_out := (Finset.mem_sdiff.mp hyR).2
    have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp hzy
    by_cases hzU : z ∈ U
    · rcases Finset.mem_union.mp hzU with hzB | hzS
      · exfalso
        have hyx : y ≠ x := fun h => hy_out (h ▸ Finset.mem_union.mpr (Or.inl (by simp [B'])))
        simp only [B', Finset.mem_insert, Finset.mem_singleton] at hzB
        rcases hzB with hzx' | hzu1' | hzu2' | hzu3'
        · rw [hzx'] at hyz
          have hyB : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hyz.symm
          rw [hBx] at hyB
          exact hy_out (Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem hyB)))
        · rw [hzu1'] at hyz
          exact hy_out (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hyx, (G.mem_neighborFinset u1 y).mpr hyz.symm⟩)))))))
        · rw [hzu2'] at hyz
          exact hy_out (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hyx, (G.mem_neighborFinset u2 y).mpr hyz.symm⟩)))))))
        · rw [hzu3'] at hyz
          exact hy_out (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hyx, (G.mem_neighborFinset u3 y).mpr hyz.symm⟩)))))
      · exact Finset.mem_union.mpr (Or.inl hzS)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzU⟩))
  have hsum12 : (∑ y ∈ R, ((G.neighborFinset y) ∩ S).card) = 12 := by
    have lhs_eq : ∀ y ∈ R, ((G.neighborFinset y) ∩ S).card = ∑ s ∈ S, if G.Adj y s then 1 else 0 := by
      intro y _
      have hflt : (G.neighborFinset y) ∩ S = S.filter (fun s => G.Adj y s) := by
        ext s; simp [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset, and_comm]
      rw [hflt, Finset.sum_boole]; simp
    have rhs_eq : ∀ s ∈ S, ((G.neighborFinset s) ∩ R).card = ∑ y ∈ R, if G.Adj y s then 1 else 0 := by
      intro s _
      have hflt : (G.neighborFinset s) ∩ R = R.filter (fun y => G.Adj y s) := by
        ext y; simp [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset, adj_comm, and_comm]
      rw [hflt, Finset.sum_boole]; simp
    rw [Finset.sum_congr rfl lhs_eq, Finset.sum_comm,
      ← Finset.sum_congr rfl rhs_eq, Finset.sum_congr rfl hs_R2,
      Finset.sum_const, hS_card, smul_eq_mul]
  exact ⟨hdisj_BS, hU_card, hs_R2, hy_sub_SR, hsum12⟩

private lemma girth6_fourteen_has_c8 (G : SimpleGraph (Fin 14)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (no5 : ¬ cycleGraph 5 ⊑ G) :
    cycleGraph 8 ⊑ G := by
  obtain ⟨u1, u2, u3, hxu1, hxu2, hxu3, hu12, hu13, hu23,
    hdisj_BS, hU_card, _, _, hsum12⟩ := girth6_ball_edges G hdeg tri pair no5 0
  let B' : Finset (Fin 14) := {0, u1, u2, u3}
  let S := (G.neighborFinset u1).erase 0 ∪ (G.neighborFinset u2).erase 0 ∪ (G.neighborFinset u3).erase 0
  let U := B' ∪ S
  let R := univ \ U
  have hR_card : R.card = 4 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hU_card]
  have hle3 : ∀ y ∈ R, ((G.neighborFinset y) ∩ S).card ≤ 3 := by
    intro y _
    calc ((G.neighborFinset y) ∩ S).card ≤ (G.neighborFinset y).card := Finset.card_le_card Finset.inter_subset_left
      _ = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg y]
  have hsum_eq : (∑ y ∈ R, ((G.neighborFinset y) ∩ S).card) = ∑ _y ∈ R, 3 := by
    rw [hsum12, Finset.sum_const, hR_card, smul_eq_mul]
  have hall3 : ∀ y ∈ R, ((G.neighborFinset y) ∩ S).card = 3 :=
    (Finset.sum_eq_sum_iff_of_le hle3).mp hsum_eq
  have hy_sub_S : ∀ y ∈ R, G.neighborFinset y ⊆ S := by
    intro y hyR
    have heq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := G.neighborFinset y) (s₂ := S))
      (by rw [hall3 y hyR, G.card_neighborFinset_eq_degree, hdeg y])
    rw [← heq]
    exact Finset.inter_subset_right
  obtain ⟨y1, hy1R⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
  have hR_er : (R.erase y1).card = 3 := by rw [Finset.card_erase_of_mem hy1R, hR_card]
  obtain ⟨y2, hy2_er⟩ := Finset.card_pos.mp (show 0 < (R.erase y1).card by omega)
  obtain ⟨hy21, hy2R⟩ := Finset.mem_erase.mp hy2_er
  exact two_isolated_in_R_has_c8 G hdeg pair hxu1 hxu2 hxu3 hu12 hu13 hu23 hdisj_BS
    (Finset.mem_sdiff.mp hy1R).2 (Finset.mem_sdiff.mp hy2R).2 hy21.symm
    (hy_sub_S y1 hy1R) (hy_sub_S y2 hy2R)

/- ### Part 3 & 4: `girth ≥ 7` Moore bound (`22 ≤ n`) and elimination of `n = 22` (`24 ≤ n`) -/

private lemma girth7_R_cap_S_le_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (no6 : ¬ cycleGraph 6 ⊑ G)
    {x u1 u2 u3 y : Fin n}
    (hxu1 : G.Adj x u1) (hxu2 : G.Adj x u2) (hxu3 : G.Adj x u3)
    (hdisj_BS : Disjoint ({x, u1, u2, u3} : Finset (Fin n))
      ((G.neighborFinset u1).erase x ∪ (G.neighborFinset u2).erase x ∪ (G.neighborFinset u3).erase x))
    (hy_out : y ∉ ({x, u1, u2, u3} : Finset (Fin n)) ∪
      ((G.neighborFinset u1).erase x ∪ (G.neighborFinset u2).erase x ∪ (G.neighborFinset u3).erase x)) :
    ((G.neighborFinset y) ∩
      ((G.neighborFinset u1).erase x ∪ (G.neighborFinset u2).erase x ∪ (G.neighborFinset u3).erase x)).card ≤ 1 := by
  let B' : Finset (Fin n) := {x, u1, u2, u3}
  let S := (G.neighborFinset u1).erase x ∪ (G.neighborFinset u2).erase x ∪ (G.neighborFinset u3).erase x
  refine Finset.card_le_one.mpr fun s hs t ht => ?_
  by_contra hst
  obtain ⟨hys_m, hsS⟩ := Finset.mem_inter.mp hs
  obtain ⟨hyt_m, htS⟩ := Finset.mem_inter.mp ht
  have hys : G.Adj y s := (G.mem_neighborFinset y s).mp hys_m
  have hyt : G.Adj y t := (G.mem_neighborFinset y t).mp hyt_m
  have hbranch : ∀ z ∈ S, ∃ ui ∈ ({u1, u2, u3} : Finset (Fin n)), z ∈ (G.neighborFinset ui).erase x := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz12 | hz3
    · rcases Finset.mem_union.mp hz12 with hz1 | hz2
      · exact ⟨u1, by simp, hz1⟩
      · exact ⟨u2, by simp, hz2⟩
    · exact ⟨u3, by simp, hz3⟩
  obtain ⟨ui, hui, hsi⟩ := hbranch s hsS
  obtain ⟨uj, huj, htj⟩ := hbranch t htS
  have hxui : G.Adj x ui := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hui
    rcases hui with rfl | rfl | rfl <;> assumption
  have hxuj : G.Adj x uj := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at huj
    rcases huj with rfl | rfl | rfl <;> assumption
  have huis : G.Adj ui s := (G.mem_neighborFinset ui s).mp (Finset.mem_erase.mp hsi).2
  have hujt : G.Adj uj t := (G.mem_neighborFinset uj t).mp (Finset.mem_erase.mp htj).2
  by_cases huij : ui = uj
  · subst huij
    have hyui : y ≠ ui := fun h =>
      hy_out (h ▸ Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem hui)))
    exact hst (common_unique pair hyui hys huis hyt hujt)
  · apply no6
    have hsB : ∀ b ∈ B', b ≠ s := fun b hb h => Finset.disjoint_left.mp hdisj_BS hb (h ▸ hsS)
    have htB : ∀ b ∈ B', b ≠ t := fun b hb h => Finset.disjoint_left.mp hdisj_BS hb (h ▸ htS)
    have hyB : ∀ b ∈ B', b ≠ y := fun b hb h => hy_out (h ▸ Finset.mem_union.mpr (Or.inl hb))
    have hyS : ∀ z ∈ S, z ≠ y := fun z hz h => hy_out (h ▸ Finset.mem_union.mpr (Or.inr hz))
    exact copy_six G x ui s y t uj hxui huis hys.symm hyt hujt.symm hxuj.symm
      (nodup_six hxui.ne (hsB x (by simp [B'])) (hyB x (by simp [B'])) (htB x (by simp [B'])) hxuj.ne
        (hsB ui (Finset.mem_insert_of_mem hui)) (hyB ui (Finset.mem_insert_of_mem hui))
        (htB ui (Finset.mem_insert_of_mem hui)) huij
        (hyS s hsS) hst (hsB uj (Finset.mem_insert_of_mem huj)).symm
        (hyS t htS).symm (hyB uj (Finset.mem_insert_of_mem huj)).symm
        (htB uj (Finset.mem_insert_of_mem huj)).symm)

private lemma girth7_moore_ge_22 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hpos : 0 < n)
    (hdeg : ∀ v, G.degree v = 3)
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (no5 : ¬ cycleGraph 5 ⊑ G)
    (no6 : ¬ cycleGraph 6 ⊑ G) :
    22 ≤ n := by
  let x : Fin n := ⟨0, hpos⟩
  obtain ⟨u1, u2, u3, hxu1, hxu2, hxu3, _, _, _,
    hdisj_BS, hU_card, _, _, hsum12⟩ := girth6_ball_edges G hdeg tri pair no5 x
  let B' : Finset (Fin n) := {x, u1, u2, u3}
  let S := (G.neighborFinset u1).erase x ∪ (G.neighborFinset u2).erase x ∪ (G.neighborFinset u3).erase x
  let U := B' ∪ S
  let R := univ \ U
  have hle1 : ∀ y ∈ R, ((G.neighborFinset y) ∩ S).card ≤ 1 := fun y hyR =>
    girth7_R_cap_S_le_one G pair no6 hxu1 hxu2 hxu3 hdisj_BS (Finset.mem_sdiff.mp hyR).2
  have h12_le : 12 ≤ R.card := by
    calc 12 = ∑ y ∈ R, ((G.neighborFinset y) ∩ S).card := hsum12.symm
      _ ≤ ∑ _y ∈ R, 1 := Finset.sum_le_sum hle1
      _ = R.card := by simp
  have hU_sub : U ⊆ univ := Finset.subset_univ U
  have hR_eq : R.card = n - 10 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hU_card]
  have hn10 : 10 ≤ n := by
    have := Finset.card_le_univ U
    rwa [Fintype.card_fin, hU_card] at this
  omega

/-- Every nonempty `2`-regular induced subset `T` in a graph avoiding `C3..C6` contains a
cycle component `C ⊆ T` of length `7 ≤ C.card` with no edges to `T \ C`. -/
private lemma two_regular_cycle_component (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (no5 : ¬ cycleGraph 5 ⊑ G)
    (no6 : ¬ cycleGraph 6 ⊑ G)
    {T : Finset (Fin 22)} (hTne : T.Nonempty)
    (hT2 : ∀ y ∈ T, ((G.neighborFinset y) ∩ T).card = 2) :
    ∃ (L : ℕ) (v : ℕ → Fin 22),
      7 ≤ L ∧ L ≤ T.card ∧
      (∀ k, v k ∈ T) ∧
      (∀ k, G.Adj (v k) (v (k + 1))) ∧
      v L = v 0 ∧
      (∀ a b, a < L → b < L → v a = v b → a = b) ∧
      (∀ z ∈ T \ (Finset.range L).image v,
        ((G.neighborFinset z) ∩ (T \ (Finset.range L).image v)).card = 2) := by
  obtain ⟨y0, hy0T⟩ := hTne
  obtain ⟨y1, hy1_m⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset y0) ∩ T).card by
    rw [hT2 y0 hy0T]; decide)
  obtain ⟨hy01_m, hy1T⟩ := Finset.mem_inter.mp hy1_m
  have hy01 : G.Adj y0 y1 := (G.mem_neighborFinset y0 y1).mp hy01_m
  let nxt : Fin 22 → Fin 22 → Fin 22 := fun prev cur =>
    if h : (((G.neighborFinset cur) ∩ T).erase prev).Nonempty then h.choose else cur
  have hnxt_spec : ∀ prev cur, prev ∈ T → cur ∈ T → G.Adj prev cur →
      nxt prev cur ∈ T ∧ G.Adj cur (nxt prev cur) ∧ nxt prev cur ≠ prev ∧
      (G.neighborFinset cur) ∩ T = {prev, nxt prev cur} := by
    intro prev cur hpT hcT hpc
    have hp_mem : prev ∈ (G.neighborFinset cur) ∩ T :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset cur prev).mpr hpc.symm, hpT⟩
    have her_card : (((G.neighborFinset cur) ∩ T).erase prev).card = 1 := by
      rw [Finset.card_erase_of_mem hp_mem, hT2 cur hcT]
    have hne : (((G.neighborFinset cur) ∩ T).erase prev).Nonempty :=
      Finset.card_pos.mp (by omega)
    have hch : nxt prev cur ∈ ((G.neighborFinset cur) ∩ T).erase prev := by
      simp only [nxt, dif_pos hne]; exact hne.choose_spec
    obtain ⟨hne_p, hmem⟩ := Finset.mem_erase.mp hch
    obtain ⟨hcn, hnT⟩ := Finset.mem_inter.mp hmem
    refine ⟨hnT, (G.mem_neighborFinset cur _).mp hcn, hne_p, ?_⟩
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hp_mem
      · exact hmem
    · rw [hT2 cur hcT, Finset.card_pair hne_p.symm]
  let stepPair : Fin 22 × Fin 22 → Fin 22 × Fin 22 := fun p => (p.2, nxt p.1 p.2)
  let seq : ℕ → Fin 22 × Fin 22 := fun k => stepPair^[k] (y0, y1)
  have hseq_inv : ∀ k, (seq k).1 ∈ T ∧ (seq k).2 ∈ T ∧ G.Adj (seq k).1 (seq k).2 := by
    intro k
    induction k with
    | zero => exact ⟨hy0T, hy1T, hy01⟩
    | succ k ih =>
      have hrec : seq (k + 1) = stepPair (seq k) := Function.iterate_succ_apply' stepPair k (y0, y1)
      rw [hrec]
      obtain ⟨hnT, hcn, _, _⟩ := hnxt_spec (seq k).1 (seq k).2 ih.1 ih.2.1 ih.2.2
      exact ⟨ih.2.1, hnT, hcn⟩
  let v : ℕ → Fin 22 := fun k => (seq k).1
  have hv_snd : ∀ k, (seq k).2 = v (k + 1) := by
    intro k
    change (seq k).2 = (stepPair^[k + 1] (y0, y1)).1
    rw [Function.iterate_succ_apply']
  have hvT : ∀ k, v k ∈ T := fun k => (hseq_inv k).1
  have hv_adj : ∀ k, G.Adj (v k) (v (k + 1)) := by
    intro k; rw [← hv_snd k]; exact (hseq_inv k).2.2
  have hv_step2 : ∀ k, v (k + 2) = nxt (v k) (v (k + 1)) := by
    intro k
    have h1 : v (k + 2) = (seq (k + 1)).2 := (hv_snd (k + 1)).symm
    have h2 : seq (k + 1) = stepPair (seq k) := Function.iterate_succ_apply' stepPair k (y0, y1)
    rw [h1, h2]
    dsimp [stepPair]
    rw [hv_snd k]
  have hv_no_back : ∀ k, v (k + 2) ≠ v k ∧
      (G.neighborFinset (v (k + 1))) ∩ T = {v k, v (k + 2)} := by
    intro k
    rw [hv_step2 k]
    obtain ⟨_, _, hne, hset⟩ := hnxt_spec (v k) (v (k + 1)) (hvT k) (hvT (k + 1)) (hv_adj k)
    exact ⟨hne, hset⟩
  -- Pigeonhole on T.card + 1 steps
  have hex_rep : ∃ j, ∃ i < j, v i = v j := by
    by_contra hnorep
    push Not at hnorep
    let f : Fin (T.card + 1) → T := fun idx => ⟨v idx.val, hvT idx.val⟩
    have hfinj : Function.Injective f := by
      intro a b hab
      have hvab : v a.val = v b.val := congrArg Subtype.val hab
      rcases lt_trichotomy a.val b.val with hlt | heq | hgt
      · exact (hnorep b.val a.val hlt hvab).elim
      · exact Fin.ext heq
      · exact (hnorep a.val b.val hgt hvab.symm).elim
    have hle := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_fin, Fintype.card_coe] at hle
    omega
  obtain ⟨L, hL_def⟩ : ∃ L, L = Nat.find hex_rep := ⟨_, rfl⟩
  have hspec : ∃ i < L, v i = v L := hL_def ▸ Nat.find_spec hex_rep
  obtain ⟨i0, hi0_lt, hi0_eq⟩ := hspec
  have hL_min : ∀ j < L, ∀ i < j, v i ≠ v j := fun j hj => by
    have hnot := Nat.find_min hex_rep (hL_def ▸ hj)
    push Not at hnot
    exact hnot
  have hL_ge3 : 3 ≤ L := by
    by_contra hlt3
    have hcases : L = 0 ∨ L = 1 ∨ L = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · omega
    · have hi0 : i0 = 0 := by omega
      rw [hi0, h1] at hi0_eq
      exact (hv_adj 0).ne hi0_eq
    · have hi0 : i0 = 0 ∨ i0 = 1 := by omega
      rcases hi0 with hi0 | hi0
      · rw [hi0, h2] at hi0_eq
        exact (hv_no_back 0).1 hi0_eq.symm
      · rw [hi0, h2] at hi0_eq
        exact (hv_adj 1).ne hi0_eq
  have hi0_zero : i0 = 0 := by
    by_contra hi0_pos
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0_pos
    have hne1 : L ≠ i' + 2 := fun h => by
      rw [h] at hi0_eq
      exact (hv_adj (i' + 1)).ne hi0_eq
    have hne2 : L ≠ i' + 3 := fun h => by
      rw [h] at hi0_eq
      exact (hv_no_back (i' + 1)).1 hi0_eq.symm
    have hge4 : i' + 4 ≤ L := by omega
    have hLm1_adj : G.Adj (v (L - 1)) (v (i' + 1)) := by
      have := hv_adj (L - 1)
      rwa [show L - 1 + 1 = L by omega, ← hi0_eq] at this
    have hLm1_mem : v (L - 1) ∈ (G.neighborFinset (v (i' + 1))) ∩ T :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hLm1_adj.symm, hvT (L - 1)⟩
    rw [(hv_no_back i').2] at hLm1_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hLm1_mem
    rcases hLm1_mem with heq1 | heq2
    · exact hL_min (L - 1) (by omega) i' (by omega) heq1.symm
    · exact hL_min (L - 1) (by omega) (i' + 2) (by omega) heq2.symm
  have hvL : v L = v 0 := by rw [← hi0_eq, hi0_zero]
  have hv_inj_L : ∀ a b, a < L → b < L → v a = v b → a = b := by
    intro a b ha hb hab
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact (hL_min b hb a hlt hab).elim
    · exact heq
    · exact (hL_min a ha b hgt hab.symm).elim
  have hcycL : cycleGraph L ⊑ G := by
    apply copy_of_periodic G L hL_ge3 (fun m => v (m % L))
    · intro m; simp [Nat.add_mod_right]
    · intro m
      have hlt : m % L < L := Nat.mod_lt m (by omega)
      by_cases hlast : m % L + 1 = L
      · have hm1 : (m + 1) % L = 0 := by
          rw [← Nat.mod_add_mod, hlast, Nat.mod_self]
        have hv_last : G.Adj (v (m % L)) (v L) :=
          Eq.mp (congrArg (G.Adj (v (m % L))) (congrArg v hlast)) (hv_adj (m % L))
        rwa [hm1, ← hvL]
      · have hm1 : (m + 1) % L = m % L + 1 := by
          rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hm1]
        exact hv_adj (m % L)
    · intro a b ha hb hab
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
      exact hv_inj_L a b ha hb hab
  have hL_ge7 : 7 ≤ L := by
    by_contra hlt7
    have hcases : L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact not_copy_three tri hcycL
    · exact not_copy_four pair hcycL
    · exact no5 hcycL
    · exact no6 hcycL
  let C : Finset (Fin 22) := (Finset.range L).image v
  have hC_sub : C ⊆ T := by
    intro z hz
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
    exact hvT k
  have hC_card : C.card = L := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range L
    · intro a ha b hb hab
      exact hv_inj_L a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  have hL_le_T : L ≤ T.card := hC_card ▸ Finset.card_le_card hC_sub
  -- Every vertex in C already has both its T-neighbors inside C
  have hC_closed : ∀ w ∈ C, ∀ z ∈ T, G.Adj w z → z ∈ C := by
    intro w hwC z hzT hwz
    obtain ⟨k, hk_r, rfl⟩ := Finset.mem_image.mp hwC
    have hk : k < L := Finset.mem_range.mp hk_r
    let prevIdx : ℕ := if k = 0 then L - 1 else k - 1
    let nextIdx : ℕ := if k + 1 = L then 0 else k + 1
    have hp_lt : prevIdx < L := by dsimp [prevIdx]; split_ifs <;> omega
    have hn_lt : nextIdx < L := by dsimp [nextIdx]; split_ifs <;> omega
    have hpn_ne : prevIdx ≠ nextIdx := by dsimp [prevIdx, nextIdx]; split_ifs <;> omega
    have hp_adj : G.Adj (v k) (v prevIdx) := by
      dsimp [prevIdx]
      split_ifs with hk0
      · subst hk0
        have := (hv_adj (L - 1)).symm
        rwa [show L - 1 + 1 = L by omega, hvL] at this
      · have := (hv_adj (k - 1)).symm
        rwa [show k - 1 + 1 = k by omega] at this
    have hn_adj : G.Adj (v k) (v nextIdx) := by
      dsimp [nextIdx]
      split_ifs with hkl
      · have := hv_adj k
        rwa [hkl, hvL] at this
      · exact hv_adj k
    have hpair_sub : ({v prevIdx, v nextIdx} : Finset (Fin 22)) ⊆ (G.neighborFinset (v k)) ∩ T := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hp_adj, hvT prevIdx⟩
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hn_adj, hvT nextIdx⟩
    have hpair_eq : ({v prevIdx, v nextIdx} : Finset (Fin 22)) = (G.neighborFinset (v k)) ∩ T :=
      Finset.eq_of_subset_of_card_le hpair_sub
        (by rw [hT2 (v k) (hvT k), Finset.card_pair (fun h => hpn_ne (hv_inj_L _ _ hp_lt hn_lt h))])
    have hz_in : z ∈ (G.neighborFinset (v k)) ∩ T :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hwz, hzT⟩
    rw [← hpair_eq] at hz_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
    rcases hz_in with rfl | rfl
    · exact Finset.mem_image_of_mem v (Finset.mem_range.mpr hp_lt)
    · exact Finset.mem_image_of_mem v (Finset.mem_range.mpr hn_lt)
  have hrem_deg2 : ∀ z ∈ T \ C, ((G.neighborFinset z) ∩ (T \ C)).card = 2 := by
    intro z hzTC
    obtain ⟨hzT, hznotC⟩ := Finset.mem_sdiff.mp hzTC
    have heq : (G.neighborFinset z) ∩ (T \ C) = (G.neighborFinset z) ∩ T := by
      ext u
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨hzu, huT⟩
        refine ⟨hzu, huT, fun huC => hznotC ?_⟩
        exact hC_closed u huC z hzT ((G.mem_neighborFinset z u).mp hzu).symm
    rw [heq, hT2 z hzT]
  exact ⟨L, v, hL_ge7, hL_le_T, hvT, hv_adj, hvL, hv_inj_L, hrem_deg2⟩

private lemma cubic_moore22_has_c8 (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (no5 : ¬ cycleGraph 5 ⊑ G)
    (no6 : ¬ cycleGraph 6 ⊑ G) :
    cycleGraph 8 ⊑ G := by
  by_contra no8
  obtain ⟨u1, u2, u3, hxu1, hxu2, hxu3, _, _, _,
    hdisj_BS, hU_card, hs_R2, hy_sub_SR, hsum12⟩ := girth6_ball_edges G hdeg tri pair no5 0
  let B' : Finset (Fin 22) := {0, u1, u2, u3}
  let S1 := (G.neighborFinset u1).erase 0
  let S2 := (G.neighborFinset u2).erase 0
  let S3 := (G.neighborFinset u3).erase 0
  let S := S1 ∪ S2 ∪ S3
  let U := B' ∪ S
  let R := univ \ U
  have hR_card : R.card = 12 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hU_card]
  have hle1 : ∀ y ∈ R, ((G.neighborFinset y) ∩ S).card ≤ 1 := fun y hyR =>
    girth7_R_cap_S_le_one G pair no6 hxu1 hxu2 hxu3 hdisj_BS (Finset.mem_sdiff.mp hyR).2
  have hsum_eq : (∑ y ∈ R, ((G.neighborFinset y) ∩ S).card) = ∑ _y ∈ R, 1 := by
    rw [hsum12, Finset.sum_const, hR_card, smul_eq_mul]
  have hall1 : ∀ y ∈ R, ((G.neighborFinset y) ∩ S).card = 1 :=
    (Finset.sum_eq_sum_iff_of_le hle1).mp hsum_eq
  have hR_deg2 : ∀ y ∈ R, ((G.neighborFinset y) ∩ R).card = 2 := by
    intro y hyR
    have hpart : G.neighborFinset y = ((G.neighborFinset y) ∩ S) ∪ ((G.neighborFinset y) ∩ R) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hz
        rcases Finset.mem_union.mp (hy_sub_SR y hyR hz) with hzS | hzR
        · exact Or.inl ⟨hz, hzS⟩
        · exact Or.inr ⟨hz, hzR⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hdSR : Disjoint ((G.neighborFinset y) ∩ S) ((G.neighborFinset y) ∩ R) := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz2).2).2
        (Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hz1).2))
    have hc := congrArg Finset.card hpart
    rw [G.card_neighborFinset_eq_degree, hdeg y, Finset.card_union_of_disjoint hdSR,
      hall1 y hyR] at hc
    omega
  obtain ⟨L, v, hL7, hL_le12, hvR, hv_adj, hvL, hv_inj, hrem2⟩ :=
    two_regular_cycle_component G tri pair no5 no6
      (Finset.card_pos.mp (show 0 < R.card by omega)) hR_deg2
  have hL12 : L = 12 := by
    by_contra hne12
    let C := (Finset.range L).image v
    have hC_sub : C ⊆ R := fun z hz => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz; exact hvR k
    have hC_card : C.card = L := by
      rw [Finset.card_image_of_injOn (fun a ha b hb h =>
        hv_inj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h), Finset.card_range]
    have hrem_card : (R \ C).card = 12 - L := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC_sub, hR_card, hC_card]
    have hrem_ne : (R \ C).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨L2, _, hL2_7, hL2_le, _, _, _, _, _⟩ :=
      two_regular_cycle_component G tri pair no5 no6 hrem_ne hrem2
    omega
  subst hL12
  let e : Fin 12 ↪ Fin 22 := ⟨fun i => v i.val, fun i j h => Fin.ext (hv_inj i.val j.val i.isLt j.isLt h)⟩
  have he_adj : ∀ i : Fin 12, G.Adj (e i) (e (i + 1)) := by
    intro i
    by_cases hlast : i.val + 1 = 12
    · have hi1 : i + 1 = 0 := by ext; simp [Fin.val_add, hlast]
      have hv_last : G.Adj (v i.val) (v 12) :=
        Eq.mp (congrArg (G.Adj (v i.val)) (congrArg v hlast)) (hv_adj i.val)
      change G.Adj (v i.val) (v (i + 1).val)
      rw [hi1, Fin.val_zero, ← hvL]
      exact hv_last
    · have hi1 : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      change G.Adj (v i.val) (v (i + 1).val)
      rw [hi1]
      exact hv_adj i.val
  have he_surj : ∀ y ∈ R, ∃ i : Fin 12, e i = y := by
    intro y hyR
    have hC_eq : (Finset.range 12).image v = R := by
      refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz; exact hvR k
      · rw [hR_card, Finset.card_image_of_injOn (fun a ha b hb h =>
          hv_inj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h), Finset.card_range]
    rw [← hC_eq] at hyR
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hyR
    exact ⟨⟨k, Finset.mem_range.mp hk⟩, rfl⟩
  have he_in_R : ∀ i : Fin 12, e i ∈ R := fun i => hvR i.val
  -- Extract sibling pair a1, b1 ∈ S1
  have hS1_card : S1.card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u1 0).mpr hxu1.symm),
      G.card_neighborFinset_eq_degree, hdeg u1]
  obtain ⟨a1, b1, hab1_ne, hS1_eq⟩ := Finset.card_eq_two.mp hS1_card
  have ha1_in_S1 : a1 ∈ S1 := by rw [hS1_eq]; simp
  have hb1_in_S1 : b1 ∈ S1 := by rw [hS1_eq]; simp
  have ha1S : a1 ∈ S := Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ha1_in_S1)))
  have hb1S : b1 ∈ S := Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hb1_in_S1)))
  have hu1a1 : G.Adj u1 a1 := (G.mem_neighborFinset u1 a1).mp (Finset.mem_erase.mp ha1_in_S1).2
  have hu1b1 : G.Adj u1 b1 := (G.mem_neighborFinset u1 b1).mp (Finset.mem_erase.mp hb1_in_S1).2
  have ha1_notR : ∀ i : Fin 12, a1 ≠ e i := fun i h =>
    (Finset.mem_sdiff.mp (he_in_R i)).2 (h ▸ Finset.mem_union.mpr (Or.inr ha1S))
  have hb1_notR : ∀ i : Fin 12, b1 ≠ e i := fun i h =>
    (Finset.mem_sdiff.mp (he_in_R i)).2 (h ▸ Finset.mem_union.mpr (Or.inr hb1S))
  have hu1_notR : ∀ i : Fin 12, u1 ≠ e i := fun i h =>
    (Finset.mem_sdiff.mp (he_in_R i)).2 (h ▸ Finset.mem_union.mpr (Or.inl (by simp [B'])))
  have hu1_ne_a1 : u1 ≠ a1 := hu1a1.ne
  have hu1_ne_b1 : u1 ≠ b1 := hu1b1.ne
  obtain ⟨y_p, y_q, hypq_ne, ha1R_eq⟩ := Finset.card_eq_two.mp (hs_R2 a1 ha1S)
  have hyp_m : y_p ∈ (G.neighborFinset a1) ∩ R := by rw [ha1R_eq]; simp
  have hyq_m : y_q ∈ (G.neighborFinset a1) ∩ R := by rw [ha1R_eq]; simp
  obtain ⟨p, hp_eq⟩ := he_surj y_p (Finset.mem_inter.mp hyp_m).2
  obtain ⟨q, hq_eq⟩ := he_surj y_q (Finset.mem_inter.mp hyq_m).2
  have ha1p : G.Adj a1 (e p) := hp_eq ▸ (G.mem_neighborFinset a1 y_p).mp (Finset.mem_inter.mp hyp_m).1
  have ha1q : G.Adj a1 (e q) := hq_eq ▸ (G.mem_neighborFinset a1 y_q).mp (Finset.mem_inter.mp hyq_m).1
  have hpq_ne : p ≠ q := fun h => hypq_ne (by rw [← hp_eq, ← hq_eq, h])
  obtain ⟨y_r, hyr_m⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset b1) ∩ R).card by
    rw [hs_R2 b1 hb1S]; decide)
  obtain ⟨r, hr_eq⟩ := he_surj y_r (Finset.mem_inter.mp hyr_m).2
  have hb1r : G.Adj b1 (e r) := hr_eq ▸ (G.mem_neighborFinset b1 y_r).mp (Finset.mem_inter.mp hyr_m).1
  -- Chord distance between p and q on C_12 must be 5 (so (q - p).val ∈ {5, 7})
  have chord_a1_forbid : ∀ i j : Fin 12, G.Adj a1 (e i) → G.Adj a1 (e j) →
      (j - i).val ≠ 1 ∧ (j - i).val ≠ 2 ∧ (j - i).val ≠ 3 ∧ (j - i).val ≠ 4 ∧ (j - i).val ≠ 6 := by
    intro i j hi hj
    have e_ne : ∀ a b : Fin 12, a ≠ b → e a ≠ e b := fun a b h heq => h (e.injective heq)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h1
      have hj_eq : j = i + 1 := (fin12_sub_eqs i j).1 h1
      subst hj_eq
      exact tri a1 (e i) (e (i + 1)) hi (he_adj i) hj.symm
    · intro h2
      have hj_eq : j = i + 2 := (fin12_sub_eqs i j).2.1 h2
      subst hj_eq
      have h12 : G.Adj (e (i + 1)) (e (i + 2)) := by simpa [add_assoc] using he_adj (i + 1)
      exact e_ne i (i + 2) (fin12_ne0 i 2 (by decide))
        (common_unique pair (ha1_notR (i + 1)) hi (he_adj i).symm hj h12)
    · intro h3
      have hj_eq : j = i + 3 := (fin12_sub_eqs i j).2.2.1 h3
      subst hj_eq
      have h12 : G.Adj (e (i + 1)) (e (i + 2)) := by simpa [add_assoc] using he_adj (i + 1)
      have h23 : G.Adj (e (i + 2)) (e (i + 3)) := by simpa [add_assoc] using he_adj (i + 2)
      apply no5
      apply copy_five G a1 (e i) (e (i + 1)) (e (i + 2)) (e (i + 3))
        hi (he_adj i) h12 h23 hj.symm
      exact nodup_five
        (ha1_notR i) (ha1_notR (i + 1)) (ha1_notR (i + 2)) (ha1_notR (i + 3))
        (e_ne i (i + 1) (fin12_ne0 i 1 (by decide))) (e_ne i (i + 2) (fin12_ne0 i 2 (by decide)))
        (e_ne i (i + 3) (fin12_ne0 i 3 (by decide)))
        (e_ne (i + 1) (i + 2) (fin12_add_ne i 1 2 (by decide)))
        (e_ne (i + 1) (i + 3) (fin12_add_ne i 1 3 (by decide)))
        (e_ne (i + 2) (i + 3) (fin12_add_ne i 2 3 (by decide)))
    · intro h4
      have hj_eq : j = i + 4 := (fin12_sub_eqs i j).2.2.2.1 h4
      subst hj_eq
      have h12 : G.Adj (e (i + 1)) (e (i + 2)) := by simpa [add_assoc] using he_adj (i + 1)
      have h23 : G.Adj (e (i + 2)) (e (i + 3)) := by simpa [add_assoc] using he_adj (i + 2)
      have h34 : G.Adj (e (i + 3)) (e (i + 4)) := by simpa [add_assoc] using he_adj (i + 3)
      apply no6
      apply copy_six G a1 (e i) (e (i + 1)) (e (i + 2)) (e (i + 3)) (e (i + 4))
        hi (he_adj i) h12 h23 h34 hj.symm
      exact nodup_six
        (ha1_notR i) (ha1_notR (i + 1)) (ha1_notR (i + 2)) (ha1_notR (i + 3)) (ha1_notR (i + 4))
        (e_ne i (i + 1) (fin12_ne0 i 1 (by decide))) (e_ne i (i + 2) (fin12_ne0 i 2 (by decide)))
        (e_ne i (i + 3) (fin12_ne0 i 3 (by decide))) (e_ne i (i + 4) (fin12_ne0 i 4 (by decide)))
        (e_ne (i + 1) (i + 2) (fin12_add_ne i 1 2 (by decide)))
        (e_ne (i + 1) (i + 3) (fin12_add_ne i 1 3 (by decide)))
        (e_ne (i + 1) (i + 4) (fin12_add_ne i 1 4 (by decide)))
        (e_ne (i + 2) (i + 3) (fin12_add_ne i 2 3 (by decide)))
        (e_ne (i + 2) (i + 4) (fin12_add_ne i 2 4 (by decide)))
        (e_ne (i + 3) (i + 4) (fin12_add_ne i 3 4 (by decide)))
    · intro h6
      have hj_eq : j = i + 6 := (fin12_sub_eqs i j).2.2.2.2 h6
      subst hj_eq
      have h12 : G.Adj (e (i + 1)) (e (i + 2)) := by simpa [add_assoc] using he_adj (i + 1)
      have h23 : G.Adj (e (i + 2)) (e (i + 3)) := by simpa [add_assoc] using he_adj (i + 2)
      have h34 : G.Adj (e (i + 3)) (e (i + 4)) := by simpa [add_assoc] using he_adj (i + 3)
      have h45 : G.Adj (e (i + 4)) (e (i + 5)) := by simpa [add_assoc] using he_adj (i + 4)
      have h56 : G.Adj (e (i + 5)) (e (i + 6)) := by simpa [add_assoc] using he_adj (i + 5)
      apply no8
      apply copy_eight G a1 (e i) (e (i + 1)) (e (i + 2)) (e (i + 3)) (e (i + 4)) (e (i + 5)) (e (i + 6))
        hi (he_adj i) h12 h23 h34 h45 h56 hj.symm
      exact nodup_eight
        (ha1_notR i) (ha1_notR (i + 1)) (ha1_notR (i + 2)) (ha1_notR (i + 3))
        (ha1_notR (i + 4)) (ha1_notR (i + 5)) (ha1_notR (i + 6))
        (e_ne i (i + 1) (fin12_ne0 i 1 (by decide))) (e_ne i (i + 2) (fin12_ne0 i 2 (by decide)))
        (e_ne i (i + 3) (fin12_ne0 i 3 (by decide))) (e_ne i (i + 4) (fin12_ne0 i 4 (by decide)))
        (e_ne i (i + 5) (fin12_ne0 i 5 (by decide))) (e_ne i (i + 6) (fin12_ne0 i 6 (by decide)))
        (e_ne (i + 1) (i + 2) (fin12_add_ne i 1 2 (by decide)))
        (e_ne (i + 1) (i + 3) (fin12_add_ne i 1 3 (by decide)))
        (e_ne (i + 1) (i + 4) (fin12_add_ne i 1 4 (by decide)))
        (e_ne (i + 1) (i + 5) (fin12_add_ne i 1 5 (by decide)))
        (e_ne (i + 1) (i + 6) (fin12_add_ne i 1 6 (by decide)))
        (e_ne (i + 2) (i + 3) (fin12_add_ne i 2 3 (by decide)))
        (e_ne (i + 2) (i + 4) (fin12_add_ne i 2 4 (by decide)))
        (e_ne (i + 2) (i + 5) (fin12_add_ne i 2 5 (by decide)))
        (e_ne (i + 2) (i + 6) (fin12_add_ne i 2 6 (by decide)))
        (e_ne (i + 3) (i + 4) (fin12_add_ne i 3 4 (by decide)))
        (e_ne (i + 3) (i + 5) (fin12_add_ne i 3 5 (by decide)))
        (e_ne (i + 3) (i + 6) (fin12_add_ne i 3 6 (by decide)))
        (e_ne (i + 4) (i + 5) (fin12_add_ne i 4 5 (by decide)))
        (e_ne (i + 4) (i + 6) (fin12_add_ne i 4 6 (by decide)))
        (e_ne (i + 5) (i + 6) (fin12_add_ne i 5 6 (by decide)))
  have hpq_57 : (q - p).val = 5 ∨ (q - p).val = 7 := by
    obtain ⟨n1, n2, n3, n4, n6⟩ := chord_a1_forbid p q ha1p ha1q
    obtain ⟨m1, m2, m3, m4, m6⟩ := chord_a1_forbid q p ha1q ha1p
    exact fin12_hpq_57 p q hpq_ne n1 n2 n3 n4 n6 m1 m2 m3 m4 m6
  -- Sibling path distances u1 - c1 - e i - ... - e j - c2 - u1 forbid (j - i).val ∈ {1, 2, 4}
  have sibling_forbid_fwd : ∀ c1 c2 : Fin 22,
      c1 ≠ c2 → u1 ≠ c1 → u1 ≠ c2 → (∀ k, c1 ≠ e k) → (∀ k, c2 ≠ e k) →
      G.Adj u1 c1 → G.Adj u1 c2 →
      ∀ i j : Fin 12, G.Adj c1 (e i) → G.Adj c2 (e j) →
        (j - i).val ≠ 1 ∧ (j - i).val ≠ 2 ∧ (j - i).val ≠ 4 := by
    intro c1 c2 hc12 huc1 huc2 hc1R hc2R h1 h2 i j hi hj
    have e_ne : ∀ a b : Fin 12, a ≠ b → e a ≠ e b := fun a b h heq => h (e.injective heq)
    refine ⟨?_, ?_, ?_⟩
    · intro hd1
      have hj_eq : j = i + 1 := (fin12_sub_eqs i j).1 hd1
      subst hj_eq
      apply no5
      apply copy_five G u1 c1 (e i) (e (i + 1)) c2 h1 hi (he_adj i) hj.symm h2.symm
      exact nodup_five
        huc1 (hu1_notR i) (hu1_notR (i + 1)) huc2
        (hc1R i) (hc1R (i + 1)) hc12
        (e_ne i (i + 1) (fin12_ne0 i 1 (by decide))) (hc2R i).symm
        (hc2R (i + 1)).symm
    · intro hd2
      have hj_eq : j = i + 2 := (fin12_sub_eqs i j).2.1 hd2
      subst hj_eq
      have h12' : G.Adj (e (i + 1)) (e (i + 2)) := by simpa [add_assoc] using he_adj (i + 1)
      apply no6
      apply copy_six G u1 c1 (e i) (e (i + 1)) (e (i + 2)) c2 h1 hi (he_adj i) h12' hj.symm h2.symm
      exact nodup_six
        huc1 (hu1_notR i) (hu1_notR (i + 1)) (hu1_notR (i + 2)) huc2
        (hc1R i) (hc1R (i + 1)) (hc1R (i + 2)) hc12
        (e_ne i (i + 1) (fin12_ne0 i 1 (by decide))) (e_ne i (i + 2) (fin12_ne0 i 2 (by decide)))
        (hc2R i).symm
        (e_ne (i + 1) (i + 2) (fin12_add_ne i 1 2 (by decide))) (hc2R (i + 1)).symm
        (hc2R (i + 2)).symm
    · intro hd4
      have hj_eq : j = i + 4 := (fin12_sub_eqs i j).2.2.2.1 hd4
      subst hj_eq
      have h12' : G.Adj (e (i + 1)) (e (i + 2)) := by simpa [add_assoc] using he_adj (i + 1)
      have h23' : G.Adj (e (i + 2)) (e (i + 3)) := by simpa [add_assoc] using he_adj (i + 2)
      have h34' : G.Adj (e (i + 3)) (e (i + 4)) := by simpa [add_assoc] using he_adj (i + 3)
      apply no8
      apply copy_eight G u1 c1 (e i) (e (i + 1)) (e (i + 2)) (e (i + 3)) (e (i + 4)) c2
        h1 hi (he_adj i) h12' h23' h34' hj.symm h2.symm
      exact nodup_eight
        huc1 (hu1_notR i) (hu1_notR (i + 1)) (hu1_notR (i + 2))
        (hu1_notR (i + 3)) (hu1_notR (i + 4)) huc2
        (hc1R i) (hc1R (i + 1)) (hc1R (i + 2)) (hc1R (i + 3)) (hc1R (i + 4)) hc12
        (e_ne i (i + 1) (fin12_ne0 i 1 (by decide))) (e_ne i (i + 2) (fin12_ne0 i 2 (by decide)))
        (e_ne i (i + 3) (fin12_ne0 i 3 (by decide))) (e_ne i (i + 4) (fin12_ne0 i 4 (by decide)))
        (hc2R i).symm
        (e_ne (i + 1) (i + 2) (fin12_add_ne i 1 2 (by decide)))
        (e_ne (i + 1) (i + 3) (fin12_add_ne i 1 3 (by decide)))
        (e_ne (i + 1) (i + 4) (fin12_add_ne i 1 4 (by decide))) (hc2R (i + 1)).symm
        (e_ne (i + 2) (i + 3) (fin12_add_ne i 2 3 (by decide)))
        (e_ne (i + 2) (i + 4) (fin12_add_ne i 2 4 (by decide))) (hc2R (i + 2)).symm
        (e_ne (i + 3) (i + 4) (fin12_add_ne i 3 4 (by decide))) (hc2R (i + 3)).symm
        (hc2R (i + 4)).symm
  have sibling_forbid_all : ∀ t : Fin 12, G.Adj a1 (e t) →
      (r - t).val ≠ 0 ∧ (r - t).val ≠ 1 ∧ (r - t).val ≠ 2 ∧ (r - t).val ≠ 4 ∧
      (r - t).val ≠ 8 ∧ (r - t).val ≠ 10 ∧ (r - t).val ≠ 11 := by
    intro t hat
    have hrt_ne : r ≠ t := by
      intro hrt
      subst hrt
      exact hu1_notR r (common_unique pair hab1_ne hu1a1.symm hu1b1.symm hat hb1r)
    obtain ⟨f1, f2, f4⟩ := sibling_forbid_fwd a1 b1 hab1_ne hu1_ne_a1 hu1_ne_b1
      ha1_notR hb1_notR hu1a1 hu1b1 t r hat hb1r
    obtain ⟨b1', b2', b4'⟩ := sibling_forbid_fwd b1 a1 hab1_ne.symm hu1_ne_b1 hu1_ne_a1
      hb1_notR ha1_notR hu1b1 hu1a1 r t hb1r hat
    exact fin12_sibling_all r t hrt_ne f1 f2 f4 b1' b2' b4'
  obtain ⟨p0, p1, p2, p4, p8, p10, p11⟩ := sibling_forbid_all p ha1p
  obtain ⟨q0, q1, q2, q4, q8, q10, q11⟩ := sibling_forbid_all q ha1q
  exact fin12_no_moore22_chords p q r hpq_57 p0 p1 p2 p4 p8 p10 p11 q0 q1 q2 q4 q8 q10 q11

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R2_H1_R1.H1 := by
  intro hPent hHex hHigh n G _ hconn hdeg htri hpair hc8 hecc heven h14
  by_cases hc5 : cycleGraph 5 ⊑ G
  · -- Pentagon branch (girth = 5): eliminate n = 14 to obtain 16 ≤ n
    have hne14 : n ≠ 14 := by
      rintro rfl
      obtain ⟨c⟩ := hc5
      exact hc8 (pentagon_fourteen_has_c8 G hdeg htri hpair c)
    have h16 : 16 ≤ n := by
      obtain ⟨m, rfl⟩ := heven
      omega
    have hcollar := fun c => pentagon_collar G hdeg htri hpair hc8 c
    exact hPent n G hconn hdeg htri hpair hc5 hc8 hecc hcollar heven h16
  · -- Pentagon-free branch (girth ≥ 6): first eliminate n = 14 to obtain 16 ≤ n
    have hne14 : n ≠ 14 := by
      rintro rfl
      exact hc8 (girth6_fourteen_has_c8 G hdeg htri hpair hc5)
    have h16 : 16 ≤ n := by
      obtain ⟨m, rfl⟩ := heven
      omega
    by_cases hc6 : cycleGraph 6 ⊑ G
    · -- Hexagon branch (girth = 6, 16 ≤ n)
      exact hHex n G hconn hdeg htri hpair hc5 hc6 hc8 hecc heven h16
    · -- High-girth branch (girth ≥ 7): Moore bound gives 22 ≤ n, and n = 22 is eliminated
      have h22 : 22 ≤ n := girth7_moore_ge_22 G (by omega) hdeg htri hpair hc5 hc6
      have hne22 : n ≠ 22 := by
        rintro rfl
        exact hc8 (cubic_moore22_has_c8 G hdeg htri hpair hc5 hc6)
      have h24 : 24 ≤ n := by
        obtain ⟨m, rfl⟩ := heven
        omega
      exact hHigh n G hconn hdeg htri hpair hc5 hc6 hc8 hecc heven h24

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1
