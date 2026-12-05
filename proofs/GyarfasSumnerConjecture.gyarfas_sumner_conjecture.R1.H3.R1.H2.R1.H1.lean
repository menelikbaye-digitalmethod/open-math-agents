import OMAReductions.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1_H2_R1

-- Step GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H3.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H3.R1.H2.R1.H1`

Proves the two parts of Gyárfás's BFS-layering reduction:
1. For `d = 0`, any singleton induced subgraph `{v₀}` of a connected host `G` is connected with
   radius `0 ≤ 2`, contradicting `0`-colorability. For `d = 1`, any edge `{u, v}` induces a
   connected radius-1 `K_2`, contradicting `1`-colorability, so `G = ⊥` is `1`-colorable.
2. For general `d ≤ c`, the closed radius-2 ball `B₂(v₀) = {v | G.dist v₀ v ≤ 2}` is connected of
   internal radius at most `2` (every vertex at distance `2` in `G` has a length-2 walk whose
   midpoint lies at distance `1 ≤ 2`, hence inside `B₂(v₀)`). Thus `B₂(v₀)` is `d`-colorable and
   hence `c`-colorable, covering layers `k = 0, 1, 2`. Combining colorings of all layers `L_k`
   with disjoint color palettes `[0, c)` (even `k`) and `[c, 2 * c)` (odd `k`) produces a proper
   `(2 * c)`-coloring of `G` via `SimpleGraph.Adj.diff_dist_adj`.
-/

namespace OMA.GyarfasBFSLayeringH1

open SimpleGraph
open scoped Classical

private lemma small_d_colorable (d : ℕ) (hd : d ≤ 1) {V : Type} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected)
    (hball : ∀ {U : Type} [Fintype U] (B : SimpleGraph U), B.IsIndContained G →
      B.Connected → (∃ c : U, ∀ w : U, B.dist c w ≤ 2) → B.Colorable d) :
    G.Colorable d := by
  have hd01 : d = 0 ∨ d = 1 := by omega
  rcases hd01 with rfl | rfl
  · exfalso
    obtain ⟨v₀⟩ := hconn.nonempty
    let S : Set V := {v₀}
    let _ : Fintype S := Fintype.ofFinite S
    let B : SimpleGraph S := G.induce S
    have hBconn : B.Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨v₀, Set.mem_singleton v₀⟩, fun w => ?_⟩
      have hw : w = ⟨v₀, Set.mem_singleton v₀⟩ := Subtype.ext (Set.mem_singleton_iff.mp w.2)
      rw [hw]
    have hBrad : ∃ c : S, ∀ w : S, B.dist c w ≤ 2 := by
      refine ⟨⟨v₀, Set.mem_singleton v₀⟩, fun w => ?_⟩
      have hw : w = ⟨v₀, Set.mem_singleton v₀⟩ := Subtype.ext (Set.mem_singleton_iff.mp w.2)
      rw [hw, SimpleGraph.dist_self]
      omega
    have hcol0 : B.Colorable 0 := hball B ⟨SimpleGraph.Embedding.induce S⟩ hBconn hBrad
    have hemp : IsEmpty S := SimpleGraph.colorable_zero_iff.mp hcol0
    exact hemp.false ⟨v₀, Set.mem_singleton v₀⟩
  · rw [SimpleGraph.colorable_one_iff]
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro huv
    let S : Set V := {u, v}
    let _ : Fintype S := Fintype.ofFinite S
    let B : SimpleGraph S := G.induce S
    let cu : S := ⟨u, Or.inl rfl⟩
    let cv : S := ⟨v, Or.inr rfl⟩
    have hBuv : B.Adj cu cv := huv
    have hBconn : B.Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨cu, fun w => ?_⟩
      have hw2 : w.1 = u ∨ w.1 = v := by
        simpa only [S, Set.mem_insert_iff, Set.mem_singleton_iff] using w.2
      rcases hw2 with hw | hw
      · have : w = cu := Subtype.ext hw
        rw [this]
      · have : w = cv := Subtype.ext hw
        rw [this]
        exact hBuv.reachable
    have hBrad : ∃ c : S, ∀ w : S, B.dist c w ≤ 2 := by
      refine ⟨cu, fun w => ?_⟩
      have hw2 : w.1 = u ∨ w.1 = v := by
        simpa only [S, Set.mem_insert_iff, Set.mem_singleton_iff] using w.2
      rcases hw2 with hw | hw
      · have : w = cu := Subtype.ext hw
        rw [this, SimpleGraph.dist_self]
        omega
      · have : w = cv := Subtype.ext hw
        rw [this, SimpleGraph.dist_eq_one_iff_adj.mpr hBuv]
        omega
    have hcol1 : B.Colorable 1 := hball B ⟨SimpleGraph.Embedding.induce S⟩ hBconn hBrad
    have hBbot : B = ⊥ := SimpleGraph.colorable_one_iff.mp hcol1
    rw [hBbot] at hBuv
    exact hBuv

private lemma radius_two_ball_colorable {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    (hconn : G.Connected)
    (hball : ∀ {U : Type} [Fintype U] (B : SimpleGraph U), B.IsIndContained G →
      B.Connected → (∃ r : U, ∀ w : U, B.dist r w ≤ 2) → B.Colorable d)
    (v₀ : V) :
    (G.induce {v : V | G.dist v₀ v ≤ 2}).Colorable d := by
  let S : Set V := {v : V | G.dist v₀ v ≤ 2}
  let _ : Fintype S := Fintype.ofFinite S
  let B : SimpleGraph S := G.induce S
  let r : S := ⟨v₀, by show G.dist v₀ v₀ ≤ 2; rw [SimpleGraph.dist_self]; omega⟩
  have hreach_dist : ∀ w : S, B.Reachable r w ∧ B.dist r w ≤ 2 := by
    intro w
    have hw : G.dist v₀ w.1 ≤ 2 := w.2
    have hcases : G.dist v₀ w.1 = 0 ∨ G.dist v₀ w.1 = 1 ∨ G.dist v₀ w.1 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have heq : v₀ = w.1 := by
        rcases G.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with h | hnr
        · exact h
        · exact absurd (hconn v₀ w.1) hnr
      have hwr : w = r := Subtype.ext heq.symm
      rw [hwr, SimpleGraph.dist_self]
      exact ⟨SimpleGraph.Reachable.refl r, by omega⟩
    · have hadj : G.Adj v₀ w.1 := SimpleGraph.dist_eq_one_iff_adj.mp h1
      have hBadj : B.Adj r w := hadj
      exact ⟨hBadj.reachable, by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hBadj]; omega⟩
    · have hex_mid : ∃ u : V, G.Adj v₀ u ∧ G.Adj u w.1 := by
        have hwalk : ∀ x : V, G.dist v₀ x = 2 → ∃ u : V, G.Adj v₀ u ∧ G.Adj u x := by
          intro x hx
          obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v₀ x
          rw [hx] at hp
          cases p with
          | nil => simp at hp
          | @cons _ u _ hvu p1 =>
            cases p1 with
            | nil => simp at hp
            | @cons _ u2 _ huw p2 =>
              cases p2 with
              | nil => exact ⟨u, hvu, huw⟩
              | cons _ _ => simp at hp
        exact hwalk w.1 h2
      obtain ⟨u, hvu, huw⟩ := hex_mid
      have hu_mem : u ∈ S := by
        show G.dist v₀ u ≤ 2
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hvu]
        omega
      let u' : S := ⟨u, hu_mem⟩
      have h1' : B.Adj r u' := hvu
      have h2' : B.Adj u' w := huw
      let q : B.Walk r w := SimpleGraph.Walk.cons h1' (SimpleGraph.Walk.cons h2' .nil)
      exact ⟨⟨q⟩, SimpleGraph.dist_le q⟩
  have hBconn : B.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨r, fun w => (hreach_dist w).1⟩
  have hBrad : ∃ c : S, ∀ w : S, B.dist c w ≤ 2 := ⟨r, fun w => (hreach_dist w).2⟩
  exact hball B ⟨SimpleGraph.Embedding.induce S⟩ hBconn hBrad

private lemma bfs_layering_colorable {V : Type} [Fintype V] (G : SimpleGraph V) (d c : ℕ)
    (hconn : G.Connected) (hdc : d ≤ c)
    (hball : ∀ {U : Type} [Fintype U] (B : SimpleGraph U), B.IsIndContained G →
      B.Connected → (∃ r : U, ∀ w : U, B.dist r w ≤ 2) → B.Colorable d)
    (v₀ : V)
    (hspheres : ∀ k : ℕ, 3 ≤ k → (G.induce {v : V | G.dist v₀ v = k}).Colorable c) :
    G.Colorable (2 * c) := by
  have hBcol : (G.induce {v : V | G.dist v₀ v ≤ 2}).Colorable c :=
    (radius_two_ball_colorable G d hconn hball v₀).mono hdc
  obtain ⟨colB⟩ := hBcol
  have hall : ∀ k : ℕ, (G.induce {v : V | G.dist v₀ v = k}).Colorable c := by
    intro k
    by_cases hk : 3 ≤ k
    · exact hspheres k hk
    · refine ⟨SimpleGraph.Coloring.mk
        (fun x => colB ⟨x.1, by show G.dist v₀ x.1 ≤ 2; have hx : G.dist v₀ x.1 = k := x.2; omega⟩)
        (fun hadj => colB.valid hadj)⟩
  let col : ∀ k : ℕ, (G.induce {v : V | G.dist v₀ v = k}).Coloring (Fin c) :=
    fun k => Classical.choice (hall k)
  have hcol_val : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (v : V) (h1 : G.dist v₀ v = k₁)
      (h2 : G.dist v₀ v = k₂), (col k₁ ⟨v, h1⟩).val = (col k₂ ⟨v, h2⟩).val := by
    rintro k _ rfl v h1 h2
    rfl
  let f : V → Fin (2 * c) := fun v =>
    if G.dist v₀ v % 2 = 0 then
      ⟨(col (G.dist v₀ v) ⟨v, rfl⟩).val, by have := (col (G.dist v₀ v) ⟨v, rfl⟩).isLt; omega⟩
    else
      ⟨c + (col (G.dist v₀ v) ⟨v, rfl⟩).val, by have := (col (G.dist v₀ v) ⟨v, rfl⟩).isLt; omega⟩
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro u v huv hfeq
  have hval : (f u).val = (f v).val := congrArg Fin.val hfeq
  have hlt_u : (col (G.dist v₀ u) ⟨u, rfl⟩).val < c := (col (G.dist v₀ u) ⟨u, rfl⟩).isLt
  have hlt_v : (col (G.dist v₀ v) ⟨v, rfl⟩).val < c := (col (G.dist v₀ v) ⟨v, rfl⟩).isLt
  by_cases hdeq : G.dist v₀ v = G.dist v₀ u
  · have hsame : (col (G.dist v₀ u) ⟨u, rfl⟩).val = (col (G.dist v₀ u) ⟨v, hdeq⟩).val := by
      have htr := hcol_val hdeq v rfl hdeq
      dsimp only [f] at hval
      by_cases hpu : G.dist v₀ u % 2 = 0
      · have hpv : G.dist v₀ v % 2 = 0 := by rwa [hdeq]
        simp only [if_pos hpu, if_pos hpv] at hval
        rwa [htr] at hval
      · have hpv : ¬ G.dist v₀ v % 2 = 0 := by rwa [hdeq]
        simp only [if_neg hpu, if_neg hpv] at hval
        rw [htr] at hval
        omega
    have hne : col (G.dist v₀ u) ⟨u, rfl⟩ ≠ col (G.dist v₀ u) ⟨v, hdeq⟩ :=
      (col (G.dist v₀ u)).valid huv
    exact hne (Fin.ext hsame)
  · have hdiff := huv.diff_dist_adj (u := v₀)
    have hpar : G.dist v₀ u % 2 ≠ G.dist v₀ v % 2 := by omega
    dsimp only [f] at hval
    split_ifs at hval <;> (dsimp only at hval; omega)

end OMA.GyarfasBFSLayeringH1

open OMA.GyarfasBFSLayeringH1 in
theorem OMA.solution :
    OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1_H2_R1.H1 :=
  ⟨small_d_colorable, bfs_layering_colorable⟩
