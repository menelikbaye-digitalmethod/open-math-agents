import OMAStatements.S_mo_177910
import Mathlib

-- Disproof: on the 7-vertex spider (hub 1 with leaves 2, 3, 4 and the path 1 - 0 - 5 - 6) the
-- centrality B is maximal only at 0 (value 48), but the total distance is 10 at 0 and 9 at 1.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_177910
open OMA.S_mo_177910

/-- Edges of the spider: hub `1` with leaves `2, 3, 4` and the path `1 - 0 - 5 - 6`. -/
def E : List (ℕ × ℕ) := [(0, 1), (0, 5), (1, 2), (1, 3), (1, 4), (5, 6)]

/-- The seven-vertex tree used as the counterexample. -/
def T : SimpleGraph (Fin 7) where
  Adj a b := (a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun a => by fin_cases a <;> decide⟩

instance : DecidableRel T.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E))

/-- The distance table of `T`. -/
def dT : Fin 7 → Fin 7 → ℕ :=
  ![![0, 1, 2, 2, 2, 1, 2], ![1, 0, 1, 1, 1, 2, 3], ![2, 1, 0, 2, 2, 3, 4],
    ![2, 1, 2, 0, 2, 3, 4], ![2, 1, 2, 2, 0, 3, 4], ![1, 2, 3, 3, 3, 0, 1],
    ![2, 3, 4, 4, 4, 1, 0]]

lemma walk_bound {V : Type} {G : SimpleGraph V} (f : V → ℕ)
    (hf : ∀ x y, G.Adj x y → f y ≤ f x + 1) :
    ∀ {u w : V} (p : G.Walk u w), f w ≤ f u + p.length
  | _, _, .nil => by simp
  | _, _, .cons h p => by
    have h1 := walk_bound f hf p
    have h2 := hf _ _ h
    rw [SimpleGraph.Walk.length_cons]
    omega

lemma exists_walk {V : Type} {G : SimpleGraph V} (u : V) (f : V → ℕ)
    (h0 : ∀ w, f w = 0 → w = u)
    (hs : ∀ w, f w ≠ 0 → ∃ y, G.Adj w y ∧ f y + 1 = f w) :
    ∀ n, ∀ w, f w = n → ∃ p : G.Walk u w, p.length = n := by
  intro n
  induction n with
  | zero =>
    intro w hw
    obtain rfl := h0 w hw
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ n ih =>
    intro w hw
    obtain ⟨y, hy, hyw⟩ := hs w (by omega)
    obtain ⟨p, hp⟩ := ih y (by omega)
    exact ⟨p.concat hy.symm, by simp [hp]⟩

lemma dist_eq_of_table {V : Type} {G : SimpleGraph V} (d : V → V → ℕ)
    (hlip : ∀ u x y, G.Adj x y → d u y ≤ d u x + 1)
    (hz : ∀ u w, d u w = 0 ↔ w = u)
    (hs : ∀ u w, d u w ≠ 0 → ∃ y, G.Adj w y ∧ d u y + 1 = d u w) (u w : V) :
    G.dist u w = d u w := by
  obtain ⟨p, hp⟩ := exists_walk u (d u) (fun w h => (hz u w).1 h) (hs u) _ w rfl
  have hle := SimpleGraph.dist_le p
  obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (show G.Reachable u w from ⟨p⟩)
  have hge := walk_bound (d u) (hlip u) q
  rw [(hz u u).2 rfl] at hge
  omega

lemma hlipT : ∀ u x y, T.Adj x y → dT u y ≤ dT u x + 1 := by decide

lemma hzT : ∀ u w, dT u w = 0 ↔ w = u := by decide

lemma hsT : ∀ u w, dT u w ≠ 0 → ∃ y, T.Adj w y ∧ dT u y + 1 = dT u w := by decide

lemma distT (u w : Fin 7) : T.dist u w = dT u w :=
  dist_eq_of_table dT hlipT hzT hsT u w

lemma T_isTree : T.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · have hpre : T.Preconnected := fun u w => by
      obtain ⟨p, _⟩ := exists_walk u (dT u) (fun w h => (hzT u w).1 h) (hsT u) _ w rfl
      exact ⟨p⟩
    exact SimpleGraph.Connected.mk hpre
  · have hdeg : ∑ v, T.degree v = 12 := by decide
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hdeg
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    omega

lemma bfs_max : ∀ w, bfsCentrality T w ≤ bfsCentrality T 0 := by
  simp only [bfsCentrality, layer, distT, Fintype.card_fin]
  decide

lemma total0 : totalDist T 0 = 10 := by
  simp only [totalDist, distT]
  decide

lemma total1 : totalDist T 1 = 9 := by
  simp only [totalDist, distT]
  decide

theorem solution : ¬ (∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsTree →
    ∀ v : V, (∀ w, bfsCentrality G w ≤ bfsCentrality G v) →
      ∀ w, totalDist G v ≤ totalDist G w) := by
  intro h
  have key := h (Fin 7) T T_isTree 0 bfs_max 1
  rw [total0, total1] at key
  omega

end OMA.P_mo_177910

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_177910.main) := OMA.P_mo_177910.solution
