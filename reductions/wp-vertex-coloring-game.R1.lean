import OMAStatements.S_wp_vertex_coloring_game
import Mathlib.Data.Fintype.Card

/-!
# Structural Reduction of the Vertex Coloring Game Monotonicity Problem

Zhu's monotonicity problem (`OMA.S_wp_vertex_coloring_game.main`) asks whether adding one extra
color preserves a winning strategy for Alice in the vertex coloring game on a finite simple graph.

This reduction establishes the following unconditional theorems in Lean 4 before splitting the
remaining open problem into two exact, non-overlapping cases:

1. **Graph-Isomorphism Invariance**: `AliceWinsFrom` is preserved under `SimpleGraph.Iso`,
   reducing arbitrary finite vertex types `V` to canonical vertex sets `Fin n`.
2. **Proper `k`-Colorability Necessity**: Any winning strategy for Alice with `k` colors produces
   a proper `k`-coloring `f : Fin n → Fin k` with `∀ u v, G.Adj u v → f u ≠ f v`.
3. **Greedy Dominance for `Δ(G) ≤ k`**: Whenever every vertex of `G` has degree at most `k`,
   no vertex can ever be blocked in the `(k + 1)`-coloring game, so Alice wins unconditionally
   from every position (proved by strong induction on the number of uncolored vertices).
4. **Complete Resolution of `k = 0` and `k = 1`**: Combining `k`-colorability necessity with
   greedy dominance settles both `k = 0` (empty graph) and `k = 1` (edgeless graph).

Consequently, monotonicity reduces without loss of generality to `k`-colorable simple graphs on
`Fin n` with `2 ≤ k`, `k + 2 ≤ n`, and at least one vertex of degree strictly exceeding `k`,
split into:

* `H1`: The bipartite (`k = 2 → 3`) case (`4 ≤ n`, `∃ v, 3 ≤ deg v`).
* `H2`: The general `3 ≤ k` case (`k + 2 ≤ n`, `∃ v, k < deg v`).
-/

namespace OMA.R_wp_vertex_coloring_game_R1

open OMA.S_wp_vertex_coloring_game

/-- `H1`: Monotonicity for `k = 2` on `2`-colorable graphs on `Fin n` (`4 ≤ n`) having a vertex
of degree at least `3`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    4 ≤ n →
    (∃ f : Fin n → Fin 2, ∀ u v, G.Adj u v → f u ≠ f v) →
    (∃ v : Fin n, 3 ≤ (Finset.univ.filter (G.Adj v)).card) →
    AliceWinsFrom G 2 .alice (fun _ ↦ none) →
    AliceWinsFrom G 3 .alice (fun _ ↦ none)

/-- `H2`: Monotonicity for `3 ≤ k` on `k`-colorable graphs on `Fin n` (`k + 2 ≤ n`) having a
vertex of degree strictly greater than `k`. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    3 ≤ k →
    k + 2 ≤ n →
    (∃ f : Fin n → Fin k, ∀ u v, G.Adj u v → f u ≠ f v) →
    (∃ v : Fin n, k < (Finset.univ.filter (G.Adj v)).card) →
    AliceWinsFrom G k .alice (fun _ ↦ none) →
    AliceWinsFrom G (k + 1) .alice (fun _ ↦ none)

section

/-- A partial coloring is proper if adjacent colored vertices have distinct colors. -/
private def PartialProper {V : Type*} {k : ℕ} (G : SimpleGraph V)
    (colors : V → Option (Fin k)) : Prop :=
  ∀ u v c, G.Adj u v → colors u = some c → colors v ≠ some c

private lemma partialProper_update {V : Type*} [DecidableEq V] {k : ℕ} {G : SimpleGraph V}
    {colors : V → Option (Fin k)} (hp : PartialProper G colors)
    {v : V} {c : Fin k} (hleg : LegalMove G colors v c) :
    PartialProper G (Function.update colors v (some c)) := by
  intro x y d hxy hx hy
  by_cases hxv : x = v
  · subst hxv
    have hyv : y ≠ x := hxy.ne.symm
    rw [Function.update_self] at hx
    rw [Function.update_of_ne hyv] at hy
    cases hx
    exact hleg.2 y hxy hy
  · by_cases hyv : y = v
    · subst hyv
      rw [Function.update_of_ne hxv] at hx
      rw [Function.update_self] at hy
      cases hy
      exact hleg.2 x hxy.symm hx
    · rw [Function.update_of_ne hxv] at hx
      rw [Function.update_of_ne hyv] at hy
      exact hp x y d hxy hx hy

/-- Any winning strategy from a proper partial coloring extends to a proper `k`-coloring. -/
private lemma coloring_of_aliceWinsFrom {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {turn : Player} {colors : V → Option (Fin k)}
    (hwin : AliceWinsFrom G k turn colors) (hp : PartialProper G colors) :
    ∃ f : V → Fin k, ∀ u v, G.Adj u v → f u ≠ f v := by
  induction hwin with
  | complete _ colors full =>
    refine ⟨fun v => (full v).choose, ?_⟩
    intro u v huv hEq
    dsimp only at hEq
    have hu := (full u).choose_spec
    have hv := (full v).choose_spec
    rw [← hEq] at hv
    exact hp u v _ huv hu hv
  | alice colors _ v c legal _ ih =>
    exact ih (partialProper_update hp legal)
  | bob colors ready _ ih =>
    by_cases hfull : ∀ v, ∃ c, colors v = some c
    · refine ⟨fun v => (hfull v).choose, ?_⟩
      intro u v huv hEq
      dsimp only at hEq
      have hu := (hfull u).choose_spec
      have hv := (hfull v).choose_spec
      rw [← hEq] at hv
      exact hp u v _ huv hu hv
    · push Not at hfull
      obtain ⟨v, hv⟩ := hfull
      have hvnone : colors v = none := by
        cases hcv : colors v with
        | none => rfl
        | some c => exact absurd hcv (hv c)
      obtain ⟨c, hleg⟩ := ready v hvnone
      exact ih v c hleg (partialProper_update hp hleg)

private lemma coloring_of_aliceWins {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hwin : AliceWinsFrom G k .alice (fun _ ↦ none)) :
    ∃ f : V → Fin k, ∀ u v, G.Adj u v → f u ≠ f v :=
  coloring_of_aliceWinsFrom hwin (fun _ _ _ _ h => by simp at h)

/-- Transporting a winning strategy along a graph isomorphism. -/
private lemma aliceWinsFrom_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (e : V ≃ W) (he : ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b)
    {turn : Player} {colors : V → Option (Fin k)}
    (hwin : AliceWinsFrom G k turn colors) :
    AliceWinsFrom H k turn (fun w => colors (e.symm w)) := by
  have hleg_fwd : ∀ {c0 : V → Option (Fin k)} {v : V} {c : Fin k},
      LegalMove G c0 v c → LegalMove H (fun w => c0 (e.symm w)) (e v) c := by
    intro c0 v c hleg
    refine ⟨by simpa using hleg.1, fun w hw => ?_⟩
    have hadj : G.Adj v (e.symm w) := by
      have : H.Adj (e v) (e (e.symm w)) := by simpa using hw
      exact (he v (e.symm w)).mp this
    exact hleg.2 (e.symm w) hadj
  have hleg_bwd : ∀ {c0 : V → Option (Fin k)} {w : W} {c : Fin k},
      LegalMove H (fun x => c0 (e.symm x)) w c → LegalMove G c0 (e.symm w) c := by
    intro c0 w c hleg
    refine ⟨hleg.1, fun u hu => ?_⟩
    have hadj : H.Adj w (e u) := by
      have : H.Adj (e (e.symm w)) (e u) := (he (e.symm w) u).mpr hu
      simpa using this
    simpa using hleg.2 (e u) hadj
  have hready : ∀ {c0 : V → Option (Fin k)},
      NoBlockedVertex G c0 → NoBlockedVertex H (fun w => c0 (e.symm w)) := by
    intro c0 hr w hw
    obtain ⟨c, hleg⟩ := hr (e.symm w) hw
    refine ⟨c, ?_⟩
    simpa using hleg_fwd hleg
  have hupd : ∀ (c0 : V → Option (Fin k)) (v : V) (o : Option (Fin k)),
      Function.update (fun w => c0 (e.symm w)) (e v) o =
        fun w => Function.update c0 v o (e.symm w) := by
    intro c0 v o
    funext w
    by_cases hw : w = e v
    · subst hw; simp
    · have hne : e.symm w ≠ v := fun h => hw (by rw [← h, e.apply_symm_apply])
      simp [Function.update_of_ne hw, Function.update_of_ne hne]
  induction hwin with
  | complete turn colors full =>
    exact .complete turn _ (fun w => full (e.symm w))
  | alice colors ready v c legal _ ih =>
    refine .alice _ (hready ready) (e v) c (hleg_fwd legal) ?_
    rw [hupd]
    exact ih
  | bob colors ready _ ih =>
    refine .bob _ (hready ready) (fun w c hleg => ?_)
    have hlegG := hleg_bwd hleg
    have hEq : Function.update (fun x => colors (e.symm x)) w (some c) =
        fun x => Function.update colors (e.symm w) (some c) (e.symm x) := by
      simpa using hupd colors (e.symm w) (some c)
    rw [hEq]
    exact ih (e.symm w) c hlegG

/-- If every vertex has degree at most `k`, no vertex can be blocked in the `(k + 1)`-game. -/
private lemma noBlockedVertex_of_deg_le {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, (Finset.univ.filter (G.Adj v)).card ≤ k)
    (colors : Fin n → Option (Fin (k + 1))) :
    NoBlockedVertex G colors := by
  classical
  intro v hv
  let used : Finset (Option (Fin (k + 1))) :=
    (Finset.univ.filter (G.Adj v)).image colors
  have hused_le : used.card ≤ (Finset.univ.filter (G.Adj v)).card :=
    Finset.card_image_le
  let allColors : Finset (Option (Fin (k + 1))) :=
    (Finset.univ : Finset (Fin (k + 1))).image some
  have hall_card : allColors.card = k + 1 := by
    rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ, Fintype.card_fin]
  have hlt : used.card < allColors.card := by
    rw [hall_card]
    have := hdeg v
    omega
  obtain ⟨o, ho_mem, ho_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rcases Finset.mem_image.mp ho_mem with ⟨c, _, rfl⟩
  refine ⟨c, hv, fun w hw hcw => ho_not ?_⟩
  exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩, hcw⟩

/-- Greedy dominance: if `Δ(G) ≤ k`, Alice wins the `(k + 1)`-coloring game from any state. -/
private lemma aliceWinsFrom_of_deg_le {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, (Finset.univ.filter (G.Adj v)).card ≤ k) :
    ∀ (m : ℕ) (turn : Player) (colors : Fin n → Option (Fin (k + 1))),
      (Finset.univ.filter (fun v => colors v = none)).card = m →
      AliceWinsFrom G (k + 1) turn colors := by
  intro m
  induction m with
  | zero =>
    intro turn colors hm
    refine .complete turn colors (fun v => ?_)
    have hnone : colors v ≠ none := by
      intro h
      have hmem : v ∈ Finset.univ.filter (fun x => colors x = none) := by simp [h]
      have hpos : 0 < (Finset.univ.filter (fun x => colors x = none)).card :=
        Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    cases hcv : colors v with
    | none => exact absurd hcv hnone
    | some c => exact ⟨c, rfl⟩
  | succ m ih =>
    have hupd_card : ∀ (colors : Fin n → Option (Fin (k + 1))) (v : Fin n) (c : Fin (k + 1)),
        (Finset.univ.filter (fun x => colors x = none)).card = m + 1 →
        colors v = none →
        (Finset.univ.filter (fun x => Function.update colors v (some c) x = none)).card = m := by
      intro colors v c hm hv
      have hset : Finset.univ.filter (fun x => Function.update colors v (some c) x = none) =
          (Finset.univ.filter (fun x => colors x = none)).erase v := by
        ext x
        by_cases hxv : x = v
        · subst hxv; simp
        · simp [hxv]
      rw [hset, Finset.card_erase_of_mem (by simp [hv]), hm]
      omega
    intro turn colors hm
    cases turn with
    | alice =>
      have hne : (Finset.univ.filter (fun x => colors x = none)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hne
      have hvnone : colors v = none := (Finset.mem_filter.mp hv).2
      have hready := noBlockedVertex_of_deg_le hdeg colors
      obtain ⟨c, hleg⟩ := hready v hvnone
      exact .alice colors hready v c hleg
        (ih .bob _ (hupd_card colors v c hm hvnone))
    | bob =>
      exact .bob colors (noBlockedVertex_of_deg_le hdeg colors) (fun v c hleg =>
        ih .alice _ (hupd_card colors v c hm hleg.1))

end

theorem main : H1 → H2 → type_of% @OMA.S_wp_vertex_coloring_game.main := by
  intro h1 h2 V _ _ G k hwin
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let n := Fintype.card V
  let eV : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun a b => G.Adj (eV.symm a) (eV.symm b)
      symm := ⟨fun _ _ h => SimpleGraph.Adj.symm h⟩
      loopless := ⟨fun a h => G.loopless.irrefl (eV.symm a) h⟩ }
  have he_fwd : ∀ a b, G'.Adj (eV a) (eV b) ↔ G.Adj a b := by
    intro a b; simp [G']
  have he_bwd : ∀ a b, G.Adj (eV.symm a) (eV.symm b) ↔ G'.Adj a b := by
    intro a b; rfl
  have hwin' : AliceWinsFrom G' k .alice (fun _ ↦ none) :=
    aliceWinsFrom_iso eV he_fwd hwin
  suffices hgoal : AliceWinsFrom G' (k + 1) .alice (fun _ ↦ none) from
    aliceWinsFrom_iso eV.symm he_bwd hgoal
  by_cases hdeg : ∀ v : Fin n, (Finset.univ.filter (G'.Adj v)).card ≤ k
  · exact aliceWinsFrom_of_deg_le hdeg _ .alice (fun _ ↦ none) rfl
  · push Not at hdeg
    obtain ⟨v₀, hv₀⟩ := hdeg
    have hcol : ∃ f : Fin n → Fin k, ∀ u v, G'.Adj u v → f u ≠ f v := coloring_of_aliceWins hwin'
    -- `k = 0` and `k = 1` are impossible when some vertex has degree `> k`
    have hk2 : 2 ≤ k := by
      by_contra hklt
      have hk01 : k = 0 ∨ k = 1 := by omega
      obtain ⟨f, hf⟩ := hcol
      rcases hk01 with rfl | rfl
      · exact Fin.elim0 (f v₀)
      · have hpos : 0 < (Finset.univ.filter (G'.Adj v₀)).card := by omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hadj : G'.Adj v₀ w := (Finset.mem_filter.mp hw).2
        exact hf v₀ w hadj (Subsingleton.elim (f v₀) (f w))
    -- Any vertex of degree `> k` in a loopless graph on `Fin n` forces `k + 2 ≤ n`
    have hn : k + 2 ≤ n := by
      have hsub : Finset.univ.filter (G'.Adj v₀) ⊆ Finset.univ.erase v₀ := by
        intro w hw
        have hadj : G'.Adj v₀ w := (Finset.mem_filter.mp hw).2
        exact Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ w⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin] at hle
      omega
    by_cases hk_eq : k = 2
    · subst hk_eq
      exact h1 n G' (by omega) hcol ⟨v₀, by omega⟩ hwin'
    · exact h2 n k G' (by omega) hn hcol ⟨v₀, hv₀⟩ hwin'

end OMA.R_wp_vertex_coloring_game_R1
