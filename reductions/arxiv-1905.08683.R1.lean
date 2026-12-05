import OMAStatements.S_arxiv_1905_08683
import Mathlib

/-!
# Reduction R1 for Graham's Pebbling Conjecture (arxiv-1905.08683)

We establish foundational pebbling lemmas, Chung's 2-pebbling property and its
`2k`-pebbling amplification, the potential lower bound `2^a <= pi(P_{a+1})`,
and Chung's 1989 Path-Product Theorem (`pi(G box P) <= pi(G) * pi(P)` whenever
`G` has the 2-pebbling property and `P` is a path graph). Together with
Cartesian-product symmetry and the 1-vertex base case, this reduces Graham's
conjecture to:
- `H1`: non-path trees times graphs with the 2-pebbling property
  (the known Moews 1992 / Snevily-Foster 2000 tree-product theorem), and
- `H2`: the remaining open core where neither factor is a tree paired with a
  2-pebbling partner.
-/

namespace OMA.R_arxiv_1905_08683_R1

open OMA.S_arxiv_1905_08683

private def SolvableK {V : Type} (G : SimpleGraph V) (D : V → ℕ) (r : V) (k : ℕ) : Prop :=
  ∃ D' : V → ℕ, Relation.ReflTransGen (Move G) D D' ∧ k ≤ D' r

open Classical in
private def HasTwoPebblingProperty {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ (D : V → ℕ) (r : V),
    2 * pebblingNumber G + 1 ≤
      (∑ v : V, D v) + (Finset.univ.filter (fun v : V => 0 < D v)).card →
    SolvableK G D r 2

private def IsPathGraph {W : Type} [Fintype W] (H : SimpleGraph W) : Prop :=
  ∃ (a : ℕ) (e : Fin (a + 1) ≃ W),
    ∀ i j : Fin (a + 1), H.Adj (e i) (e j) ↔ Nat.dist i.val j.val = 1

open Classical in
/-- H1: Known tree-product case (Moews 1992 / Snevily-Foster 2000) for non-path trees
paired with graphs satisfying Chung's 2-pebbling property. -/
def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    G.Connected → H.IsTree →
    (¬ ∃ (a : ℕ) (e : Fin (a + 1) ≃ W),
      ∀ i j : Fin (a + 1), H.Adj (e i) (e j) ↔ Nat.dist i.val j.val = 1) →
    (∀ (D : V → ℕ) (r : V),
      2 * pebblingNumber G + 1 ≤
        (∑ v : V, D v) + (Finset.univ.filter (fun v : V => 0 < D v)).card →
      ∃ D' : V → ℕ, Relation.ReflTransGen (Move G) D D' ∧ 2 ≤ D' r) →
    pebblingNumber (G □ H) ≤ pebblingNumber G * pebblingNumber H

open Classical in
/-- H2: Open core of Graham's conjecture beyond 1-vertex factors and tree times
2-pebbling pairs. -/
def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    G.Connected → H.Connected →
    2 ≤ Fintype.card V → 2 ≤ Fintype.card W →
    ¬ (H.IsTree ∧
      ∀ (D : V → ℕ) (r : V),
        2 * pebblingNumber G + 1 ≤
          (∑ v : V, D v) + (Finset.univ.filter (fun v : V => 0 < D v)).card →
        ∃ D' : V → ℕ, Relation.ReflTransGen (Move G) D D' ∧ 2 ≤ D' r) →
    ¬ (G.IsTree ∧
      ∀ (D : W → ℕ) (r : W),
        2 * pebblingNumber H + 1 ≤
          (∑ w : W, D w) + (Finset.univ.filter (fun w : W => 0 < D w)).card →
        ∃ D' : W → ℕ, Relation.ReflTransGen (Move H) D D' ∧ 2 ≤ D' r) →
    pebblingNumber (G □ H) ≤ pebblingNumber G * pebblingNumber H

section Helpers

private lemma move_add_right {V : Type} {G : SimpleGraph V} {D D' E : V → ℕ}
    (h : Move G D D') : Move G (fun v => D v + E v) (fun v => D' v + E v) := by
  rcases h with ⟨u, v, huv, h2, hupd⟩
  refine ⟨u, v, huv, by dsimp only; omega, fun w => ?_⟩
  have hw := hupd w
  dsimp only
  omega

private lemma moves_add_right {V : Type} {G : SimpleGraph V} {D D' E : V → ℕ}
    (h : Relation.ReflTransGen (Move G) D D') :
    Relation.ReflTransGen (Move G) (fun v => D v + E v) (fun v => D' v + E v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (move_add_right hstep)

private lemma moves_add {V : Type} {G : SimpleGraph V} {D₁ D₁' D₂ D₂' : V → ℕ}
    (h₁ : Relation.ReflTransGen (Move G) D₁ D₁')
    (h₂ : Relation.ReflTransGen (Move G) D₂ D₂') :
    Relation.ReflTransGen (Move G) (fun v => D₁ v + D₂ v) (fun v => D₁' v + D₂' v) := by
  have ha := moves_add_right (E := D₂) h₁
  have hb := moves_add_right (E := D₁') h₂
  have hcomm1 : (fun v => D₁' v + D₂ v) = (fun v => D₂ v + D₁' v) := by
    funext v; exact Nat.add_comm _ _
  have hcomm2 : (fun v => D₂' v + D₁' v) = (fun v => D₁' v + D₂' v) := by
    funext v; exact Nat.add_comm _ _
  rw [hcomm1] at ha
  rw [hcomm2] at hb
  exact ha.trans hb

private lemma solvableK_mono {V : Type} {G : SimpleGraph V} {D₁ D₂ : V → ℕ} {r : V} {k : ℕ}
    (hle : ∀ v, D₁ v ≤ D₂ v) (h : SolvableK G D₁ r k) : SolvableK G D₂ r k := by
  rcases h with ⟨D₁', hm, hk⟩
  let E : V → ℕ := fun v => D₂ v - D₁ v
  have hsum : (fun v => D₁ v + E v) = D₂ := by
    funext v; dsimp only [E]; exact Nat.add_sub_of_le (hle v)
  refine ⟨fun v => D₁' v + E v, ?_, by dsimp only; omega⟩
  rw [← hsum]
  exact moves_add_right hm

private lemma solvable_mono {V : Type} {G : SimpleGraph V} {D₁ D₂ : V → ℕ} {r : V}
    (hle : ∀ v, D₁ v ≤ D₂ v) (h : Solvable G D₁ r) : Solvable G D₂ r :=
  solvableK_mono hle h

private lemma solvableK_add {V : Type} {G : SimpleGraph V} {D₁ D₂ : V → ℕ} {r : V} {k₁ k₂ : ℕ}
    (h₁ : SolvableK G D₁ r k₁) (h₂ : SolvableK G D₂ r k₂) :
    SolvableK G (fun v => D₁ v + D₂ v) r (k₁ + k₂) := by
  rcases h₁ with ⟨D₁', hm₁, hk₁⟩
  rcases h₂ with ⟨D₂', hm₂, hk₂⟩
  exact ⟨fun v => D₁' v + D₂' v, moves_add hm₁ hm₂, by dsimp only; omega⟩

private lemma exists_sub_dist_sum {V : Type} [Fintype V] (E : V → ℕ) (m : ℕ)
    (hm : m ≤ ∑ v : V, E v) :
    ∃ F : V → ℕ, (∀ v, F v ≤ E v) ∧ ∑ v : V, F v = m := by
  classical
  suffices h : ∀ (S : Finset V) (k : ℕ), k ≤ ∑ v ∈ S, E v →
      ∃ F : V → ℕ, (∀ v ∈ S, F v ≤ E v) ∧ (∀ v ∉ S, F v = 0) ∧ ∑ v ∈ S, F v = k by
    obtain ⟨F, hle, _, hsum⟩ := h Finset.univ m hm
    exact ⟨F, fun v => hle v (Finset.mem_univ v), hsum⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro k hk
    simp only [Finset.sum_empty, Nat.le_zero] at hk
    refine ⟨fun _ => 0, by simp, by simp, by simp [hk]⟩
  | @insert a s ha ih =>
    intro k hk
    rw [Finset.sum_insert ha] at hk
    let t := min k (E a)
    have hrem : k - t ≤ ∑ v ∈ s, E v := by omega
    obtain ⟨F, hle, hzero, hsum⟩ := ih (k - t) hrem
    refine ⟨fun v => if v = a then t else F v, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · simp [t]
      · have hne : v ≠ a := fun h => ha (h ▸ hvs)
        simp [hne, hle v hvs]
    · intro v hv
      have hne : v ≠ a := fun h => hv (Finset.mem_insert.mpr (Or.inl h))
      have hns : v ∉ s := fun h => hv (Finset.mem_insert.mpr (Or.inr h))
      simp [hne, hzero v hns]
    · rw [Finset.sum_insert ha]
      simp only [ite_true]
      have hsub : ∑ v ∈ s, (if v = a then t else F v) = ∑ v ∈ s, F v := by
        apply Finset.sum_congr rfl
        intro v hv
        have hne : v ≠ a := fun h => ha (h ▸ hv)
        simp [hne]
      rw [hsub, hsum]
      omega

private lemma move_single_step {V : Type} {G : SimpleGraph V} (u v : V) (huv : G.Adj u v)
    (D : V → ℕ) (h2 : 2 ≤ D u) :
    ∃ D' : V → ℕ, Move G D D' ∧
      D' u = D u - 2 ∧ D' v = D v + 1 ∧ ∀ w, w ≠ u → w ≠ v → D' w = D w := by
  classical
  have hne : u ≠ v := huv.ne
  let D' : V → ℕ := fun w =>
    if w = u then D u - 2 else if w = v then D v + 1 else D w
  refine ⟨D', ⟨u, v, huv, h2, fun w => ?_⟩, ?_, ?_, ?_⟩
  · by_cases hwu : w = u
    · subst hwu; simp [D', hne]; omega
    · by_cases hwv : w = v
      · subst hwv; simp [D', hwu]
      · simp [D', hwu, hwv]
  · simp [D']
  · simp [D', hne.symm]
  · intro w hwu hwv; simp [D', hwu, hwv]

private lemma move_k_steps {V : Type} {G : SimpleGraph V} (u v : V) (huv : G.Adj u v) :
    ∀ (k : ℕ) (D : V → ℕ), 2 * k ≤ D u →
      ∃ D' : V → ℕ, Relation.ReflTransGen (Move G) D D' ∧
        D' u = D u - 2 * k ∧ D' v = D v + k ∧ ∀ w, w ≠ u → w ≠ v → D' w = D w := by
  intro k
  induction k with
  | zero =>
    intro D _
    exact ⟨D, Relation.ReflTransGen.refl, by simp, by simp, fun _ _ _ => rfl⟩
  | succ k ih =>
    intro D hk
    obtain ⟨D1, hm1, hu1, hv1, ho1⟩ := move_single_step u v huv D (by omega)
    obtain ⟨D2, hm2, hu2, hv2, ho2⟩ := ih D1 (by omega)
    refine ⟨D2, hm2.head hm1, by omega, by omega, fun w hwu hwv => ?_⟩
    rw [ho2 w hwu hwv, ho1 w hwu hwv]

private lemma solvableK_along_walk {V : Type} {G : SimpleGraph V} {u r : V}
    (w : G.Walk u r) : ∀ (k : ℕ) (D : V → ℕ), k * 2 ^ w.length ≤ D u → SolvableK G D r k := by
  induction w with
  | nil =>
    intro k D hk
    simp only [SimpleGraph.Walk.length_nil, pow_zero, mul_one] at hk
    exact ⟨D, Relation.ReflTransGen.refl, hk⟩
  | @cons x y z hxy w' ih =>
    intro k D hk
    simp only [SimpleGraph.Walk.length_cons, pow_succ] at hk
    obtain ⟨D1, hm1, _, hy1, _⟩ := move_k_steps x y hxy (k * 2 ^ w'.length) D (by linarith)
    obtain ⟨D2, hm2, hz2⟩ := ih k D1 (by omega)
    exact ⟨D2, hm1.trans hm2, hz2⟩

private lemma pebbling_set_nonempty {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ({n : ℕ | ∀ D : V → ℕ, ∑ v : V, D v = n → ∀ r : V, Solvable G D r}).Nonempty := by
  classical
  let N := Fintype.card V
  refine ⟨N * 2 ^ N, fun D hsum r => ?_⟩
  have hex : ∃ u : V, 2 ^ N ≤ D u := by
    by_contra h
    push Not at h
    have hlt : ∑ v : V, D v < ∑ _v : V, 2 ^ N := by
      apply Finset.sum_lt_sum_of_nonempty
      · have : Nonempty V := hG.nonempty
        exact Finset.univ_nonempty
      · intro v _; exact h v
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    dsimp only [N] at hsum hlt
    omega
  obtain ⟨u, hu⟩ := hex
  obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist u r
  let p := w.bypass
  have hp_nodup : p.support.Nodup := w.bypass_isPath.support_nodup
  have hp_len : p.length ≤ N := by
    have h1 := List.Nodup.length_le_card hp_nodup
    have h2 := p.length_support
    omega
  have hpow : 1 * 2 ^ p.length ≤ D u := by
    rw [one_mul]
    exact le_trans (Nat.pow_le_pow_right (by omega) hp_len) hu
  exact solvableK_along_walk p 1 D hpow

private lemma pebblingNumber_spec {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∀ D : V → ℕ, ∑ v : V, D v = pebblingNumber G → ∀ r : V, Solvable G D r :=
  Nat.sInf_mem (pebbling_set_nonempty hG)

private lemma pebblingNumber_solvable_of_ge {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {D : V → ℕ} (hge : pebblingNumber G ≤ ∑ v : V, D v) (r : V) :
    Solvable G D r := by
  obtain ⟨F, hle, hsum⟩ := exists_sub_dist_sum D (pebblingNumber G) hge
  exact solvable_mono hle (pebblingNumber_spec hG F hsum r)

private lemma pebblingNumber_le_of_solvable {V : Type} [Fintype V] {G : SimpleGraph V}
    (n : ℕ) (h : ∀ D : V → ℕ, ∑ v : V, D v = n → ∀ r : V, Solvable G D r) :
    pebblingNumber G ≤ n :=
  Nat.sInf_le h

private lemma card_le_pebblingNumber {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : Fintype.card V ≤ pebblingNumber G := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨r⟩ := hG.nonempty
  by_contra hlt
  push Not at hlt
  let D : V → ℕ := fun v => if v = r then 0 else 1
  have hsum : ∑ v : V, D v = Fintype.card V - 1 := by
    have hr : D r = 0 := by simp [D]
    have h2 := Finset.add_sum_erase Finset.univ D (Finset.mem_univ r)
    have hrest : ∑ v ∈ Finset.univ.erase r, D v = Fintype.card V - 1 := by
      have : ∑ v ∈ Finset.univ.erase r, D v = ∑ _v ∈ Finset.univ.erase r, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro v hv
        simp [D, (Finset.mem_erase.mp hv).1]
      rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, smul_eq_mul, mul_one]
    rw [hr, zero_add, hrest] at h2
    exact h2.symm
  have hsol : Solvable G D r := pebblingNumber_solvable_of_ge hG (by omega) r
  rcases hsol with ⟨D', hm, h1⟩
  have hno : ∀ E, ¬ Move G D E := by
    rintro E ⟨u, v, _, h2, _⟩
    have hle1 : D u ≤ 1 := by by_cases h : u = r <;> simp [D, h]
    omega
  rcases Relation.ReflTransGen.cases_head hm with rfl | ⟨y, hy, _⟩
  · simp [D] at h1
  · exact hno y hy

private lemma pebblingNumber_pos {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : 1 ≤ pebblingNumber G := by
  have : Nonempty V := hG.nonempty
  exact le_trans Fintype.card_pos (card_le_pebblingNumber hG)

private lemma move_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {D D' : V → ℕ} (h : Move G D D') :
    Move H (fun w => D (e.symm w)) (fun w => D' (e.symm w)) := by
  rcases h with ⟨u, v, huv, h2, hupd⟩
  refine ⟨e u, e v, (e.map_rel_iff).mpr huv, by simpa using h2, fun w => ?_⟩
  have hw := hupd (e.symm w)
  have h1 : (w = e u) ↔ (e.symm w = u) :=
    ⟨fun h => by subst h; simp, fun h => by rw [← h]; simp⟩
  have h2' : (w = e v) ↔ (e.symm w = v) :=
    ⟨fun h => by subst h; simp, fun h => by rw [← h]; simp⟩
  by_cases hwu : w = e u <;> by_cases hwv : w = e v
  · rw [if_pos hwu, if_pos hwv]
    rw [if_pos (h1.mp hwu), if_pos (h2'.mp hwv)] at hw
    exact hw
  · rw [if_pos hwu, if_neg hwv]
    rw [if_pos (h1.mp hwu), if_neg (fun h => hwv (h2'.mpr h))] at hw
    exact hw
  · rw [if_neg hwu, if_pos hwv]
    rw [if_neg (fun h => hwu (h1.mpr h)), if_pos (h2'.mp hwv)] at hw
    exact hw
  · rw [if_neg hwu, if_neg hwv]
    rw [if_neg (fun h => hwu (h1.mpr h)), if_neg (fun h => hwv (h2'.mpr h))] at hw
    exact hw

private lemma moves_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {D D' : V → ℕ} (h : Relation.ReflTransGen (Move G) D D') :
    Relation.ReflTransGen (Move H) (fun w => D (e.symm w)) (fun w => D' (e.symm w)) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (move_iso e hstep)

private lemma pebblingNumber_le_of_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (e : G ≃g H) :
    pebblingNumber H ≤ pebblingNumber G := by
  apply pebblingNumber_le_of_solvable
  intro D hsum r
  let D₀ : V → ℕ := fun v => D (e v)
  have hsum₀ : ∑ v : V, D₀ v = pebblingNumber G := by
    have := Equiv.sum_comp e.toEquiv D
    simpa [D₀] using this.trans hsum
  obtain ⟨D₀', hm, h1⟩ := pebblingNumber_spec hG D₀ hsum₀ (e.symm r)
  have hm' := moves_iso e hm
  have hD : (fun w => D₀ (e.symm w)) = D := by funext w; simp [D₀]
  rw [hD] at hm'
  exact ⟨fun w => D₀' (e.symm w), hm', h1⟩

private lemma pebblingNumber_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (e : G ≃g H) : pebblingNumber G = pebblingNumber H :=
  le_antisymm (pebblingNumber_le_of_iso hH e.symm) (pebblingNumber_le_of_iso hG e)

private def boxCommIso {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H) ≃g (H □ G) where
  toEquiv := Equiv.prodComm V W
  map_rel_iff' := by
    intro a b
    rcases a with ⟨v1, w1⟩
    rcases b with ⟨v2, w2⟩
    simp only [Equiv.prodComm_apply, Prod.swap, SimpleGraph.boxProd_adj]
    tauto

private lemma pebblingNumber_box_comm {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : G.Connected) (hH : H.Connected) :
    pebblingNumber (G □ H) = pebblingNumber (H □ G) :=
  pebblingNumber_iso (hG.boxProd hH) (hH.boxProd hG) (boxCommIso G H)

private lemma pebblingNumber_eq_one_of_card_one {V : Type} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (hcard : Fintype.card V = 1) :
    pebblingNumber G = 1 := by
  have hge := pebblingNumber_pos hG
  have hle : pebblingNumber G ≤ 1 := by
    apply pebblingNumber_le_of_solvable
    intro D hsum r
    have huniq : ∀ v : V, v = r := by
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      intro v; exact Subsingleton.elim v r
    have hDr : D r = 1 := by
      have : ∑ v : V, D v = D r := by
        rw [Finset.sum_eq_single r]
        · intro v _ hne; exact absurd (huniq v) hne
        · intro hr; exact absurd (Finset.mem_univ r) hr
      omega
    exact ⟨D, Relation.ReflTransGen.refl, by omega⟩
  omega

private lemma pebblingNumber_box_of_card_one_right {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : G.Connected) (hH : H.Connected)
    (hcard : Fintype.card W = 1) :
    pebblingNumber (G □ H) = pebblingNumber G * pebblingNumber H := by
  have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨w₀⟩ := hH.nonempty
  let e : G ≃g (G □ H) :=
    { toEquiv :=
        { toFun := fun v => (v, w₀)
          invFun := Prod.fst
          left_inv := fun _ => rfl
          right_inv := fun ⟨v, w⟩ => Prod.ext rfl (Subsingleton.elim w₀ w) }
      map_rel_iff' := by
        intro u v
        simp only [Equiv.coe_fn_mk, SimpleGraph.boxProd_adj, H.loopless.irrefl w₀, false_and,
          or_false, and_true] }
  rw [pebblingNumber_eq_one_of_card_one H hH hcard, mul_one]
  exact (pebblingNumber_iso hG (hG.boxProd hH) e).symm

open Classical in
/-- Amplification of Chung's 2-pebbling property to any even target `2 * k`. -/
private lemma twoPebbling_implies_evenPebbling {V : Type} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (h2p : HasTwoPebblingProperty G) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (D : V → ℕ) (r : V),
      2 * k * pebblingNumber G + 1 ≤
        (∑ v : V, D v) + (Finset.univ.filter (fun v : V => 0 < D v)).card →
      SolvableK G D r (2 * k) := by
  intro k
  induction k with
  | zero => intro h0; omega
  | succ k ih =>
    intro _ D r hcond
    by_cases hk0 : k = 0
    · subst hk0
      simpa using h2p D r (by simpa using hcond)
    · have hk1 : 1 ≤ k := by omega
      let q := (Finset.univ.filter (fun v : V => 0 < D v)).card
      have hq_le_card : q ≤ Fintype.card V := by
        simpa [q] using Finset.card_filter_le Finset.univ (fun v : V => 0 < D v)
      have hcard_le : Fintype.card V ≤ pebblingNumber G := card_le_pebblingNumber hG
      have hq_le_pi : q ≤ pebblingNumber G := le_trans hq_le_card hcard_le
      have hpi_pos : 1 ≤ pebblingNumber G := pebblingNumber_pos hG
      let A0 : V → ℕ := fun v => if 0 < D v then 1 else 0
      have hA0_le : ∀ v, A0 v ≤ D v := by
        intro v; dsimp only [A0]; split_ifs with h <;> omega
      have hA0_sum : ∑ v : V, A0 v = q := by
        dsimp only [A0, q]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      let E : V → ℕ := fun v => D v - A0 v
      have hE_sum : ∑ v : V, E v + q = ∑ v : V, D v := by
        rw [← hA0_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        dsimp only [E]
        exact Nat.sub_add_cancel (hA0_le v)
      have hneed : 2 * pebblingNumber G + 1 - 2 * q ≤ ∑ v : V, E v := by
        have h1 : 2 * (k + 1) * pebblingNumber G + 1 ≤ (∑ v : V, D v) + q := hcond
        have h2 : 2 * k * pebblingNumber G + 2 * pebblingNumber G + 1 ≤ (∑ v : V, D v) + q := by
          linarith
        omega
      obtain ⟨F, hF_le, hF_sum⟩ := exists_sub_dist_sum E (2 * pebblingNumber G + 1 - 2 * q) hneed
      let A : V → ℕ := fun v => A0 v + F v
      let B : V → ℕ := fun v => D v - A v
      have hA_le : ∀ v, A v ≤ D v := by
        intro v; have := hA0_le v; have := hF_le v; dsimp only [A, E] at *; omega
      have hAB : (fun v => A v + B v) = D := by
        funext v; dsimp only [B]; exact Nat.add_sub_of_le (hA_le v)
      have hA_sum : ∑ v : V, A v = 2 * pebblingNumber G + 1 - q := by
        dsimp only [A]
        rw [Finset.sum_add_distrib, hA0_sum, hF_sum]
        omega
      have hA_q : q ≤ (Finset.univ.filter (fun v : V => 0 < A v)).card := by
        apply Finset.card_le_card
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        have : A0 v = 1 := by simp [A0, hv]
        dsimp only [A]; omega
      have hA_sol : SolvableK G A r 2 := by
        apply h2p A r
        omega
      have hB_sum : ∑ v : V, B v + ∑ v : V, A v = ∑ v : V, D v := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        dsimp only [B]
        exact Nat.sub_add_cancel (hA_le v)
      have hB_ge : 2 * k * pebblingNumber G ≤ ∑ v : V, B v := by
        have h1 : 2 * (k + 1) * pebblingNumber G + 1 ≤ (∑ v : V, D v) + q := hcond
        have h2 : 2 * k * pebblingNumber G + 2 * pebblingNumber G + 1 ≤ (∑ v : V, D v) + q := by
          linarith
        omega
      have hB_pos : 0 < ∑ v : V, B v := by
        have : 2 ≤ 2 * k * pebblingNumber G := by nlinarith
        omega
      have hB_q : 1 ≤ (Finset.univ.filter (fun v : V => 0 < B v)).card := by
        obtain ⟨v₀, _, hv₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ v : V, B v ≠ 0)
        exact Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, by omega⟩⟩
      have hB_sol : SolvableK G B r (2 * k) := ih hk1 B r (by omega)
      have htot := solvableK_add hA_sol hB_sol
      rw [hAB] at htot
      have heq : 2 + 2 * k = 2 * (k + 1) := by omega
      rwa [heq] at htot

open Classical in
private lemma move_box_left {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (w₀ : W) {D D' : V → ℕ} (E : V × W → ℕ)
    (hmatch : ∀ v, E (v, w₀) = D v) (h : Move G D D') :
    Move (G □ H) E (fun p => if p.2 = w₀ then D' p.1 else E p) := by
  rcases h with ⟨u, v, huv, h2, hupd⟩
  refine ⟨(u, w₀), (v, w₀), SimpleGraph.boxProd_adj.mpr (Or.inl ⟨huv, rfl⟩), ?_, fun p => ?_⟩
  · rw [hmatch u]; exact h2
  · rcases p with ⟨x, y⟩
    by_cases hy : y = w₀
    · subst hy
      simp only [ite_true, Prod.mk.injEq, and_true, hmatch x]
      exact hupd x
    · simp only [hy, ite_false, Prod.mk.injEq, and_false, add_zero]

open Classical in
private lemma moves_box_left {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (w₀ : W) {D D' : V → ℕ} (h : Relation.ReflTransGen (Move G) D D') :
    ∀ (E : V × W → ℕ), (∀ v, E (v, w₀) = D v) →
      Relation.ReflTransGen (Move (G □ H)) E (fun p => if p.2 = w₀ then D' p.1 else E p) := by
  induction h with
  | refl =>
    intro E hmatch
    have heq : (fun p : V × W => if p.2 = w₀ then D p.1 else E p) = E := by
      funext ⟨x, y⟩
      by_cases hy : y = w₀
      · subst hy; simp [hmatch x]
      · simp [hy]
    rw [heq]
  | @tail b c h1 h2 ih =>
    intro E hmatch
    have hfirst := ih E hmatch
    let E1 : V × W → ℕ := fun p => if p.2 = w₀ then b p.1 else E p
    have hstep := move_box_left (H := H) w₀ E1 (fun v => by simp [E1]) h2
    have heq : (fun p : V × W => if p.2 = w₀ then c p.1 else E1 p) =
        (fun p : V × W => if p.2 = w₀ then c p.1 else E p) := by
      funext ⟨x, y⟩
      by_cases hy : y = w₀
      · subst hy; simp
      · simp [E1, hy]
    rw [heq] at hstep
    exact hfirst.tail hstep

private lemma move_box_right_step {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (v₀ : V) {w₁ w₂ : W} (hadj : H.Adj w₁ w₂) (D : V × W → ℕ) (h2 : 2 ≤ D (v₀, w₁)) :
    ∃ D' : V × W → ℕ, Move (G □ H) D D' ∧
      D' (v₀, w₁) = D (v₀, w₁) - 2 ∧ D' (v₀, w₂) = D (v₀, w₂) + 1 ∧
      ∀ p, p ≠ (v₀, w₁) → p ≠ (v₀, w₂) → D' p = D p :=
  move_single_step (v₀, w₁) (v₀, w₂)
    (SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hadj, rfl⟩)) D h2

/-- Transfer all pairs `D(v, w₁) / 2` from slice `w₁` to adjacent slice `w₂` in `G □ H`. -/
private lemma transfer_slice_pairs {V W : Type} [Fintype V]
    {G : SimpleGraph V} {H : SimpleGraph W} {w₁ w₂ : W} (hadj : H.Adj w₁ w₂)
    (D : V × W → ℕ) :
    ∃ D' : V × W → ℕ, Relation.ReflTransGen (Move (G □ H)) D D' ∧
      (∀ v, D' (v, w₂) = D (v, w₂) + D (v, w₁) / 2) ∧
      (∀ v, D' (v, w₁) = D (v, w₁) % 2) ∧
      (∀ v w, w ≠ w₁ → w ≠ w₂ → D' (v, w) = D (v, w)) := by
  classical
  have hne : w₁ ≠ w₂ := hadj.ne
  suffices h : ∀ (S : Finset V),
      ∃ D' : V × W → ℕ, Relation.ReflTransGen (Move (G □ H)) D D' ∧
        (∀ v ∈ S, D' (v, w₂) = D (v, w₂) + D (v, w₁) / 2) ∧
        (∀ v ∈ S, D' (v, w₁) = D (v, w₁) % 2) ∧
        (∀ v ∉ S, D' (v, w₂) = D (v, w₂) ∧ D' (v, w₁) = D (v, w₁)) ∧
        (∀ v w, w ≠ w₁ → w ≠ w₂ → D' (v, w) = D (v, w)) by
    obtain ⟨D', hm, h2, h1, _, ho⟩ := h Finset.univ
    exact ⟨D', hm, fun v => h2 v (Finset.mem_univ v), fun v => h1 v (Finset.mem_univ v), ho⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨D, Relation.ReflTransGen.refl, by simp, by simp, by simp, fun _ _ _ _ => rfl⟩
  | @insert a s ha ih =>
    obtain ⟨D1, hm1, h2_1, h1_1, hout1, ho1⟩ := ih
    have ha_eq := hout1 a ha
    obtain ⟨D2, hm2, ha1, ha2, ho2⟩ := move_k_steps (G := G □ H) (a, w₁) (a, w₂)
      (SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hadj, rfl⟩)) (D (a, w₁) / 2) D1 (by omega)
    refine ⟨D2, hm1.trans hm2, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · omega
      · have hnev : v ≠ a := fun h => ha (h ▸ hvs)
        rw [ho2 (v, w₂) (by simp [hnev]) (by simp [hnev]), h2_1 v hvs]
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · omega
      · have hnev : v ≠ a := fun h => ha (h ▸ hvs)
        rw [ho2 (v, w₁) (by simp [hnev]) (by simp [hnev]), h1_1 v hvs]
    · intro v hv
      have hnev : v ≠ a := fun h => hv (Finset.mem_insert.mpr (Or.inl h))
      have hns : v ∉ s := fun h => hv (Finset.mem_insert.mpr (Or.inr h))
      constructor
      · rw [ho2 (v, w₂) (by simp [hnev]) (by simp [hnev])]
        exact (hout1 v hns).1
      · rw [ho2 (v, w₁) (by simp [hnev]) (by simp [hnev])]
        exact (hout1 v hns).2
    · intro v w hw1 hw2
      rw [ho2 (v, w) (by simp [hw1]) (by simp [hw2]), ho1 v w hw1 hw2]

/-- Move `k * 2^d` pebbles along a path of length `d` in the second factor of `G □ H`
to put `k` pebbles on `(r, target)`. -/
private lemma push_along_path_slice {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (r : V) : ∀ (d : ℕ) (f : Fin (d + 1) → W),
      (∀ i : Fin d, H.Adj (f ⟨i.val + 1, by omega⟩) (f ⟨i.val, by omega⟩)) →
      ∀ (D : V × W → ℕ), 2 ^ d ≤ D (r, f ⟨d, by omega⟩) →
        Solvable (G □ H) D (r, f ⟨0, by omega⟩) := by
  intro d
  induction d with
  | zero =>
    intro f _ D hD
    simp only [pow_zero] at hD
    exact ⟨D, Relation.ReflTransGen.refl, hD⟩
  | succ d ih =>
    intro f hadj D hD
    have hstep_adj : H.Adj (f ⟨d + 1, by omega⟩) (f ⟨d, by omega⟩) :=
      hadj ⟨d, by omega⟩
    have h2 : 2 * 2 ^ d ≤ D (r, f ⟨d + 1, by omega⟩) := by
      simpa [pow_succ, mul_comm] using hD
    obtain ⟨D1, hm1, _, hnext, _⟩ := move_k_steps (G := G □ H)
      (r, f ⟨d + 1, by omega⟩) (r, f ⟨d, by omega⟩)
      (SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hstep_adj, rfl⟩)) (2 ^ d) D h2
    let f' : Fin (d + 1) → W := fun i => f ⟨i.val, by omega⟩
    have hadj' : ∀ i : Fin d, H.Adj (f' ⟨i.val + 1, by omega⟩) (f' ⟨i.val, by omega⟩) :=
      fun i => hadj ⟨i.val, by omega⟩
    have hnext_ge : 2 ^ d ≤ D1 (r, f' ⟨d, by omega⟩) := by
      dsimp only [f']
      omega
    obtain ⟨D2, hm2, hgoal⟩ := ih f' hadj' D1 hnext_ge
    exact ⟨D2, hm1.trans hm2, hgoal⟩

open Classical in
/-- Chung's 1989 Path-Product Lemma: along an embedded path of length `d` in `H`,
`2^d * pi(G)` pebbles on the `G`-slices of the path suffice to place a pebble at `(r, f 0)`. -/
private lemma chung_path_slice_solvable {V W : Type} [Fintype V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (h2p : HasTwoPebblingProperty G)
    (r : V) :
    ∀ (d : ℕ) (f : Fin (d + 1) → W),
      Function.Injective f →
      (∀ i : Fin d, H.Adj (f ⟨i.val + 1, by omega⟩) (f ⟨i.val, by omega⟩)) →
      ∀ (D : V × W → ℕ),
        2 ^ d * pebblingNumber G ≤ ∑ i : Fin (d + 1), ∑ v : V, D (v, f i) →
        Solvable (G □ H) D (r, f ⟨0, by omega⟩) := by
  intro d
  induction d with
  | zero =>
    intro f _ _ D hsum
    simp only [pow_zero, one_mul] at hsum
    have hsum0 : pebblingNumber G ≤ ∑ v : V, D (v, f ⟨0, by omega⟩) := by
      simpa using hsum
    obtain ⟨D0', hm, h1⟩ := pebblingNumber_solvable_of_ge hG hsum0 r
    have hm' := moves_box_left (H := H) (f ⟨0, by omega⟩) hm D (fun _ => rfl)
    exact ⟨_, hm', by simpa using h1⟩
  | succ d ih =>
    intro f hf_inj hadj D hsum
    let lastW : W := f ⟨d + 1, by omega⟩
    let prevW : W := f ⟨d, by omega⟩
    have hadj_last : H.Adj lastW prevW := hadj ⟨d, by omega⟩
    let Dlast : V → ℕ := fun v => D (v, lastW)
    let p_last := ∑ v : V, Dlast v
    let q_last := (Finset.univ.filter (fun v : V => 0 < Dlast v)).card
    let f' : Fin (d + 1) → W := fun i => f ⟨i.val, by omega⟩
    have hf'_inj : Function.Injective f' := by
      intro i j hij
      have := hf_inj hij
      exact Fin.ext (by simpa using congrArg Fin.val this)
    have hadj' : ∀ i : Fin d, H.Adj (f' ⟨i.val + 1, by omega⟩) (f' ⟨i.val, by omega⟩) :=
      fun i => hadj ⟨i.val, by omega⟩
    have hsplit : ∑ i : Fin (d + 2), ∑ v : V, D (v, f i) =
        (∑ i : Fin (d + 1), ∑ v : V, D (v, f' i)) + p_last := by
      rw [Fin.sum_univ_castSucc]
      rfl
    let t := ∑ v : V, D (v, lastW) / 2
    have h2t_ge : p_last ≤ 2 * t + q_last := by
      have hterm : ∀ v : V, Dlast v ≤ 2 * (Dlast v / 2) + if 0 < Dlast v then 1 else 0 := by
        intro v
        split_ifs with h <;> omega
      have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hterm v)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
      have hq_eq : ∑ v : V, (if 0 < Dlast v then 1 else 0) = q_last := by
        dsimp only [q_last]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hq_eq] at hsum_le
      exact hsum_le
    by_cases hcase : 2 ^ d * pebblingNumber G ≤ (∑ i : Fin (d + 1), ∑ v : V, D (v, f' i)) + t
    · obtain ⟨D1, hm1, hprev1, _, ho1⟩ := transfer_slice_pairs (G := G) hadj_last D
      have hsum1 : ∑ i : Fin (d + 1), ∑ v : V, D1 (v, f' i) =
          (∑ i : Fin (d + 1), ∑ v : V, D (v, f' i)) + t := by
        have hstep_sum : ∀ i : Fin (d + 1),
            (∑ v : V, D1 (v, f' i)) =
              (∑ v : V, D (v, f' i)) + if i.val = d then t else 0 := by
          intro i
          by_cases hid : i.val = d
          · have hfi : f' i = prevW := by
              dsimp only [f', prevW]; congr 1; exact Fin.ext hid
            rw [if_pos hid, hfi]
            simp only [hprev1, Finset.sum_add_distrib]
            rfl
          · have hne1 : f' i ≠ lastW := by
              intro heq
              have := congrArg Fin.val (hf_inj heq)
              dsimp only [f', lastW] at this
              omega
            have hne2 : f' i ≠ prevW := by
              intro heq
              have := congrArg Fin.val (hf_inj heq)
              dsimp only [f', prevW] at this
              omega
            rw [if_neg hid, add_zero]
            apply Finset.sum_congr rfl
            intro v _
            exact ho1 v (f' i) hne1 hne2
        simp_rw [hstep_sum, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single ⟨d, by omega⟩]
        · simp
        · intro i _ hne
          have : i.val ≠ d := fun h => hne (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      obtain ⟨D2, hm2, hgoal⟩ := ih f' hf'_inj hadj' D1 (by omega)
      exact ⟨D2, hm1.trans hm2, hgoal⟩
    · have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
      have hpow_eq : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have hbig : 2 * 2 ^ d * pebblingNumber G + 1 ≤ p_last + q_last := by
        have h1 : 2 ^ (d + 1) * pebblingNumber G ≤
            (∑ i : Fin (d + 1), ∑ v : V, D (v, f' i)) + p_last := by
          rwa [← hsplit]
        have hmul : 2 ^ (d + 1) * pebblingNumber G = 2 * (2 ^ d * pebblingNumber G) := by
          rw [hpow_eq, mul_assoc]
        have hmul2 : 2 * 2 ^ d * pebblingNumber G = 2 * (2 ^ d * pebblingNumber G) := by
          rw [mul_assoc]
        omega
      obtain ⟨Dlast', hm_last, hge_last⟩ :=
        twoPebbling_implies_evenPebbling hG h2p (2 ^ d) hpow_pos Dlast r hbig
      have hm_box := moves_box_left (H := H) lastW hm_last D (fun _ => rfl)
      let D1 : V × W → ℕ := fun p => if p.2 = lastW then Dlast' p.1 else D p
      have hD1_last : 2 ^ (d + 1) ≤ D1 (r, f ⟨d + 1, by omega⟩) := by
        dsimp only [D1, lastW]
        simp only [ite_true]
        omega
      obtain ⟨D2, hm2, hgoal⟩ := push_along_path_slice (G := G) (H := H) r (d + 1) f hadj D1 hD1_last
      exact ⟨D2, hm_box.trans hm2, hgoal⟩

/-- Potential lower bound: a path graph on `a + 1` vertices has pebbling number at least `2^a`. -/
private lemma pebblingNumber_path_ge {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.Connected) {a : ℕ} (e : Fin (a + 1) ≃ W)
    (he : ∀ i j : Fin (a + 1), H.Adj (e i) (e j) ↔ Nat.dist i.val j.val = 1) :
    2 ^ a ≤ pebblingNumber H := by
  classical
  let Φ : (W → ℕ) → ℕ := fun D => ∑ i : Fin (a + 1), D (e i) * 2 ^ (a - i.val)
  have hΦ_move : ∀ {D D' : W → ℕ}, Move H D D' → Φ D' ≤ Φ D := by
    intro D D' hm
    rcases hm with ⟨u, v, huv, h2, hupd⟩
    let iu := e.symm u
    let iv := e.symm v
    have hdist : Nat.dist iu.val iv.val = 1 := by
      have : H.Adj (e iu) (e iv) := by simpa [iu, iv] using huv
      exact (he iu iv).mp this
    have hne : iu ≠ iv := by
      intro h; rw [h, Nat.dist_self] at hdist; omega
    have hupd_i : ∀ i : Fin (a + 1),
        D' (e i) + (if i = iu then 2 else 0) = D (e i) + (if i = iv then 1 else 0) := by
      intro i
      have h1 := hupd (e i)
      have heu : (e i = u) ↔ (i = iu) := by
        constructor
        · intro h; exact e.injective (by simpa [iu] using h)
        · intro h; subst h; simp [iu]
      have hev : (e i = v) ↔ (i = iv) := by
        constructor
        · intro h; exact e.injective (by simpa [iv] using h)
        · intro h; subst h; simp [iv]
      simpa [heu, hev] using h1
    have hsum_eq :
        Φ D' + 2 * 2 ^ (a - iu.val) = Φ D + 2 ^ (a - iv.val) := by
      have hpoint : ∀ i : Fin (a + 1),
          D' (e i) * 2 ^ (a - i.val) + (if i = iu then 2 * 2 ^ (a - i.val) else 0) =
          D (e i) * 2 ^ (a - i.val) + (if i = iv then 2 ^ (a - i.val) else 0) := by
        intro i
        have hi := hupd_i i
        by_cases h1 : i = iu <;> by_cases h2' : i = iv
        · exact absurd (h1.symm.trans h2') hne
        · rw [if_pos h1, if_neg h2', add_zero] at hi ⊢
          calc D' (e i) * 2 ^ (a - i.val) + 2 * 2 ^ (a - i.val)
              = (D' (e i) + 2) * 2 ^ (a - i.val) := by ring
            _ = D (e i) * 2 ^ (a - i.val) := by rw [hi]
        · rw [if_neg h1, if_pos h2', add_zero] at hi ⊢
          calc D' (e i) * 2 ^ (a - i.val)
              = (D (e i) + 1) * 2 ^ (a - i.val) := by rw [hi]
            _ = D (e i) * 2 ^ (a - i.val) + 2 ^ (a - i.val) := by ring
        · rw [if_neg h1, if_neg h2', add_zero, add_zero] at hi ⊢
          rw [hi]
      have htot := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => hpoint i)
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at htot
      exact htot
    have hpow_le : 2 ^ (a - iv.val) ≤ 2 * 2 ^ (a - iu.val) := by
      have hle_diff : a - iv.val ≤ (a - iu.val) + 1 := by
        have hiu := iu.isLt
        have hiv := iv.isLt
        by_cases hlt : iu.val ≤ iv.val
        · rw [Nat.dist_eq_sub_of_le hlt] at hdist; omega
        · rw [Nat.dist_eq_sub_of_le_right (by omega)] at hdist; omega
      calc 2 ^ (a - iv.val)
          ≤ 2 ^ ((a - iu.val) + 1) := Nat.pow_le_pow_right (by omega) hle_diff
        _ = 2 * 2 ^ (a - iu.val) := by rw [pow_succ, mul_comm]
    omega
  have hΦ_moves : ∀ {D D' : W → ℕ}, Relation.ReflTransGen (Move H) D D' → Φ D' ≤ Φ D := by
    intro D D' hm
    induction hm with
    | refl => exact le_refl _
    | tail _ hstep ih => exact le_trans (hΦ_move hstep) ih
  let D0 : W → ℕ := fun w => if e.symm w = ⟨a, by omega⟩ then 2 ^ a - 1 else 0
  have hD0_sum : ∑ w : W, D0 w = 2 ^ a - 1 := by
    rw [← Equiv.sum_comp e D0]
    simp only [D0, Equiv.symm_apply_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hD0_Φ : Φ D0 = 2 ^ a - 1 := by
    dsimp only [Φ, D0]
    simp only [Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single ⟨a, by omega⟩]
    · simp
    · intro i _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  by_contra hlt
  push Not at hlt
  obtain ⟨D', hm, h1⟩ := pebblingNumber_solvable_of_ge hH (D := D0) (by omega) (e ⟨0, by omega⟩)
  have hΦ_le := hΦ_moves hm
  have h0_le : D' (e ⟨0, by omega⟩) * 2 ^ a ≤ Φ D' := by
    have hmem : (⟨0, by omega⟩ : Fin (a + 1)) ∈ Finset.univ := Finset.mem_univ _
    have hsingle := Finset.single_le_sum (f := fun i : Fin (a + 1) => D' (e i) * 2 ^ (a - i.val))
      (fun _ _ => Nat.zero_le _) hmem
    simpa using hsingle
  have hpow_ge : 2 ^ a ≤ D' (e ⟨0, by omega⟩) * 2 ^ a := by
    calc 2 ^ a = 1 * 2 ^ a := (one_mul _).symm
      _ ≤ D' (e ⟨0, by omega⟩) * 2 ^ a := Nat.mul_le_mul_right _ h1
  have hpow_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
  omega

/-- Chung's 1989 Path-Product Theorem: if `G` has the 2-pebbling property and `H` is a
path graph, then `pi(G box H) <= pi(G) * pi(H)`. -/
private lemma graham_path_right {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : G.Connected) (hH : H.Connected)
    (h2p : HasTwoPebblingProperty G) (hpath : IsPathGraph H) :
    pebblingNumber (G □ H) ≤ pebblingNumber G * pebblingNumber H := by
  rcases hpath with ⟨a, e, he⟩
  have hpiH : 2 ^ a ≤ pebblingNumber H := pebblingNumber_path_ge hH e he
  have hle : pebblingNumber (G □ H) ≤ 2 ^ a * pebblingNumber G := by
    apply pebblingNumber_le_of_solvable
    intro D hsum ⟨rG, rW⟩
    let t : Fin (a + 1) := e.symm rW
    have hrW : rW = e t := (e.apply_symm_apply rW).symm
    rw [hrW]
    have hsum_idx : ∑ i : Fin (a + 1), ∑ v : V, D (v, e i) = 2 ^ a * pebblingNumber G := by
      have h1 : ∑ p : V × W, D p = ∑ w : W, ∑ v : V, D (v, w) := by
        rw [Fintype.sum_prod_type_right]
      rw [h1, ← Equiv.sum_comp e (fun w => ∑ v : V, D (v, w))] at hsum
      exact hsum
    -- Left path of length t.val ending at e t:
    let fL : Fin (t.val + 1) → W := fun j => e ⟨t.val - j.val, by omega⟩
    have hfL_inj : Function.Injective fL := by
      intro i j hij
      have hval := congrArg Fin.val (e.injective hij)
      dsimp only at hval
      exact Fin.ext (by omega)
    have hfL_adj : ∀ i : Fin t.val,
        H.Adj (fL ⟨i.val + 1, by omega⟩) (fL ⟨i.val, by omega⟩) := by
      intro i
      rw [he]
      dsimp only
      rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
    -- Right path of length (a - t.val) ending at e t:
    let fR : Fin (a - t.val + 1) → W := fun j => e ⟨t.val + j.val, by omega⟩
    have hfR_inj : Function.Injective fR := by
      intro i j hij
      have hval := congrArg Fin.val (e.injective hij)
      dsimp only at hval
      exact Fin.ext (by omega)
    have hfR_adj : ∀ i : Fin (a - t.val),
        H.Adj (fR ⟨i.val + 1, by omega⟩) (fR ⟨i.val, by omega⟩) := by
      intro i
      rw [he]
      dsimp only
      rw [Nat.dist_eq_sub_of_le_right (by omega)]
      omega
    by_cases ht0 : t.val = 0
    · have ha_sub : a - t.val = a := by omega
      have hsumR : 2 ^ (a - t.val) * pebblingNumber G ≤
          ∑ j : Fin (a - t.val + 1), ∑ v : V, D (v, fR j) := by
        have hpow_eq : 2 ^ (a - t.val) = 2 ^ a := by rw [ha_sub]
        have heq : ∑ j : Fin (a - t.val + 1), ∑ v : V, D (v, fR j) =
            ∑ i : Fin (a + 1), ∑ v : V, D (v, e i) := by
          refine Fintype.sum_equiv (finCongr (by omega)) _ _ (fun j => ?_)
          apply Finset.sum_congr rfl
          intro v _
          dsimp only [fR, finCongr]
          congr 1; exact Prod.ext rfl (congrArg e (Fin.ext (by simp [ht0])))
        rw [hpow_eq, heq, hsum_idx]
      have hsol := chung_path_slice_solvable hG h2p rG (a - t.val) fR hfR_inj hfR_adj D hsumR
      have hfR0 : fR ⟨0, by omega⟩ = e t := by simp [fR]
      rwa [hfR0] at hsol
    · by_cases hta : t.val = a
      · have hsumL : 2 ^ t.val * pebblingNumber G ≤
            ∑ j : Fin (t.val + 1), ∑ v : V, D (v, fL j) := by
          have hpow_eq : 2 ^ t.val = 2 ^ a := by rw [hta]
          let revEquiv : Fin (t.val + 1) ≃ Fin (a + 1) :=
            { toFun := fun j => ⟨t.val - j.val, by omega⟩
              invFun := fun i => ⟨t.val - i.val, by omega⟩
              left_inv := fun j => Fin.ext (by dsimp only; omega)
              right_inv := fun i => Fin.ext (by dsimp only; omega) }
          have heq : ∑ j : Fin (t.val + 1), ∑ v : V, D (v, fL j) =
              ∑ i : Fin (a + 1), ∑ v : V, D (v, e i) :=
            Fintype.sum_equiv revEquiv _ _ (fun j => rfl)
          rw [hpow_eq, heq, hsum_idx]
        have hsol := chung_path_slice_solvable hG h2p rG t.val fL hfL_inj hfL_adj D hsumL
        have hfL0 : fL ⟨0, by omega⟩ = e t := by simp [fL]
        rwa [hfL0] at hsol
      · -- Strict interior vertex: 0 < t.val < a, so 2^t + 2^(a - t) <= 2^a
        have h2pow : 2 ^ t.val + 2 ^ (a - t.val) ≤ 2 ^ a := by
          have h1 : 2 ≤ 2 ^ t.val := by
            have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ t.val by omega)
            simpa using this
          have h2 : 2 ≤ 2 ^ (a - t.val) := by
            have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ a - t.val by omega)
            simpa using this
          have hmul : 2 ^ t.val * 2 ^ (a - t.val) = 2 ^ a := by
            rw [← pow_add, show t.val + (a - t.val) = a by omega]
          nlinarith
        -- Sum of left path + sum of right path >= total sum (vertex t counted twice)
        have hcover : ∑ i : Fin (a + 1), ∑ v : V, D (v, e i) ≤
            (∑ j : Fin (t.val + 1), ∑ v : V, D (v, fL j)) +
            (∑ j : Fin (a - t.val + 1), ∑ v : V, D (v, fR j)) := by
          let g : Fin (a + 1) → ℕ := fun i => ∑ v : V, D (v, e i)
          have hL_eq : ∑ j : Fin (t.val + 1), ∑ v : V, D (v, fL j) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin (a + 1) => i.val ≤ t.val), g i := by
            refine Finset.sum_bij (fun j _ => ⟨t.val - j.val, by omega⟩) ?_ ?_ ?_ ?_
            · intro j _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            · intro j1 _ j2 _ heq
              have hval := congrArg Fin.val heq
              exact Fin.ext (by dsimp only at hval; omega)
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact ⟨⟨t.val - i.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
            · intro j _; rfl
          have hR_eq : ∑ j : Fin (a - t.val + 1), ∑ v : V, D (v, fR j) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin (a + 1) => t.val ≤ i.val), g i := by
            refine Finset.sum_bij (fun j _ => ⟨t.val + j.val, by omega⟩) ?_ ?_ ?_ ?_
            · intro j _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            · intro j1 _ j2 _ heq
              have hval := congrArg Fin.val heq
              exact Fin.ext (by dsimp only at hval; omega)
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact ⟨⟨i.val - t.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
            · intro j _; rfl
          rw [hL_eq, hR_eq]
          let SL := Finset.univ.filter (fun i : Fin (a + 1) => i.val ≤ t.val)
          let SR := Finset.univ.filter (fun i : Fin (a + 1) => t.val ≤ i.val)
          have hsub : Finset.univ ⊆ SL ∪ SR := by
            intro i _
            simp only [SL, SR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          have hle_u : ∑ i : Fin (a + 1), g i ≤ ∑ i ∈ SL ∪ SR, g i :=
            Finset.sum_le_sum_of_subset hsub
          have hui := Finset.sum_union_inter (s₁ := SL) (s₂ := SR) (f := g)
          change ∑ i : Fin (a + 1), g i ≤ ∑ x ∈ SL, g x + ∑ x ∈ SR, g x
          omega
        by_cases hL : 2 ^ t.val * pebblingNumber G ≤
            ∑ j : Fin (t.val + 1), ∑ v : V, D (v, fL j)
        · have hsol := chung_path_slice_solvable hG h2p rG t.val fL hfL_inj hfL_adj D hL
          have hfL0 : fL ⟨0, by omega⟩ = e t := by simp [fL]
          rwa [hfL0] at hsol
        · have hR : 2 ^ (a - t.val) * pebblingNumber G ≤
              ∑ j : Fin (a - t.val + 1), ∑ v : V, D (v, fR j) := by
            have hmul : (2 ^ t.val + 2 ^ (a - t.val)) * pebblingNumber G ≤
                2 ^ a * pebblingNumber G := Nat.mul_le_mul_right _ h2pow
            linarith
          have hsol := chung_path_slice_solvable hG h2p rG (a - t.val) fR hfR_inj hfR_adj D hR
          have hfR0 : fR ⟨0, by omega⟩ = e t := by simp [fR]
          rwa [hfR0] at hsol
  calc pebblingNumber (G □ H)
      ≤ 2 ^ a * pebblingNumber G := hle
    _ = pebblingNumber G * 2 ^ a := Nat.mul_comm _ _
    _ ≤ pebblingNumber G * pebblingNumber H := Nat.mul_le_mul_left _ hpiH

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1905_08683.main := by
  intro h1 h2 V W _ _ G H hG hH
  have : Nonempty V := hG.nonempty
  have : Nonempty W := hH.nonempty
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hW_pos : 1 ≤ Fintype.card W := Fintype.card_pos
  by_cases hW1 : Fintype.card W = 1
  · rw [pebblingNumber_box_of_card_one_right G H hG hH hW1]
  · by_cases hV1 : Fintype.card V = 1
    · rw [pebblingNumber_box_comm G H hG hH,
        pebblingNumber_box_of_card_one_right H G hH hG hV1, Nat.mul_comm]
    · by_cases hcaseR : H.IsTree ∧ HasTwoPebblingProperty G
      · by_cases hpH : IsPathGraph H
        · exact graham_path_right G H hG hH hcaseR.2 hpH
        · exact h1 V W G H hG hcaseR.1 hpH hcaseR.2
      · by_cases hcaseL : G.IsTree ∧ HasTwoPebblingProperty H
        · rw [pebblingNumber_box_comm G H hG hH, Nat.mul_comm]
          by_cases hpG : IsPathGraph G
          · exact graham_path_right H G hH hG hcaseL.2 hpG
          · exact h1 W V H G hH hcaseL.1 hpG hcaseL.2
        · exact h2 V W G H hG hH (by omega) (by omega) hcaseR hcaseL

end OMA.R_arxiv_1905_08683_R1
