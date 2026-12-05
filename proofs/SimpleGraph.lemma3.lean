import FormalConjectures.Paper.DegreeSequencesTriangleFree

/-! Use Mathlib's adjacency sum for the degrees in the existing block graph.
The first proof is credited to DarkWingMcQuack. -/

open SimpleGraph Finset Fintype

namespace OMA
def blockGraph (n : ℕ) : SimpleGraph ((Fin 4 × Fin n) ⊕ (Fin 4 × Fin n)) where
  Adj
    | .inl u, .inr v | .inr v, .inl u => (u.1 = v.1 ∧ u.2.rev ≤ v.2) ∨ (u.1 = 2 ∧ v.1 ≠ 2) ∨ (u.1 = 3 ∧ v.1 ≠ 3) ∨ (u.1 < 2 ∧ v.1 = 3)
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u => by cases u <;> exact id⟩

def lB (b : Fin 4) : ℕ := if b < 2 then 1 else 3
def rB (b : Fin 4) : ℕ := if b < 2 then 2 else if b = 2 then 1 else 3

lemma mult3 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hd : countDegreeK G d = 3) (hb : ∀ e, countDegreeK G e ≤ 3) : degreeSequenceMultiplicity G = 3 := by
  let ds := degreeSequence G
  have hc (x : ℕ) : ds.count x = countDegreeK G x := by
    simp [ds, degreeSequence, ← Multiset.coe_count, Multiset.count_map, countDegreeK, ← filter_val, card_val, eq_comm]
  have hM : (ds.map fun x => ds.count x).max? = some 3 := List.max?_eq_some_iff.mpr
    ⟨List.mem_map.mpr ⟨d, List.count_pos_iff.mp (by rw [hc, hd]; decide), (hc _).trans hd⟩,
      fun _ h => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp h; simpa [hc] using hb a⟩
  change ((ds.map fun x => ds.count x).max?).getD 0 = 3; simp [hM]
end OMA

open OMA in
theorem OMA.solution : type_of% @SimpleGraph.lemma3 := by
  classical
  intro n hn
  let V := (Fin 4 × Fin n) ⊕ (Fin 4 × Fin n)
  let e : Fin (8 * n) ≃ V := Fintype.equivOfCardEq (by simp [V]; omega)
  let G := (blockGraph n).comap e
  have ds := (blockGraph n).degree_eq_sum_if_adj (R := ℕ)
  simp only [Nat.cast_id] at ds
  have hdl (b : Fin 4) (i : Fin n) : (blockGraph n).degree (.inl (b, i)) = lB b * n + (i : ℕ) + 1 := by
    rw [ds, sum_sum_type]
    simp only [sum_prod_type]
    fin_cases b <;> simp [Fin.sum_univ_four, blockGraph, lB, filter_le_eq_Ici, Fin.card_Ici, Fin.val_rev] <;> omega
  have hdr (b : Fin 4) (i : Fin n) : (blockGraph n).degree (.inr (b, i)) = rB b * n + (i : ℕ) + 1 := by
    have h (j : Fin n) : j.rev ≤ i ↔ i.rev ≤ j := Fin.rev_le_iff
    rw [ds, sum_sum_type]
    simp only [sum_prod_type]
    fin_cases b <;> simp [Fin.sum_univ_four, blockGraph, rB, h, filter_le_eq_Ici, Fin.card_Ici, Fin.val_rev] <;> omega
  have hdeg (v) : G.degree v = (blockGraph n).degree (e v) := ((Iso.comap e (blockGraph n)).degree_eq v).symm
  have hcnt (d : ℕ) : countDegreeK G d =
      (if n < d ∧ d ≤ n + n then 3 else 0) + (if 2 * n < d ∧ d ≤ 2 * n + n then 2 else 0) +
      (if 3 * n < d ∧ d ≤ 3 * n + n then 3 else 0) := by
    have h1 : countDegreeK G d = countDegreeK (blockGraph n) d := by
      simp only [countDegreeK, card_filter]; exact Fintype.sum_equiv e _ _ fun v => by simp [hdeg]
    have hint (base : ℕ) : (∑ i : Fin n, if base + (i : ℕ) + 1 = d then 1 else 0) =
        if base < d ∧ d ≤ base + n then 1 else 0 := by
      rw [Fintype.sum_ite_eq_ite_exists _ fun i j hi hj => Fin.ext (by omega)]
      congr 1; exact propext ⟨fun ⟨i, hi⟩ => by have := i.isLt; omega,
        fun h => ⟨⟨d - base - 1, by omega⟩, by dsimp; omega⟩⟩
    rw [h1, countDegreeK, card_filter, sum_sum_type]
    simp only [sum_prod_type]
    simp only [hdl, hdr, hint, Fin.sum_univ_four, lB, rB]; norm_num; split_ifs <;> omega
  have hbip : (blockGraph n).IsBipartite := ⟨Coloring.mk (Sum.elim (fun _ => 0) fun _ => 1) fun {u v} h => by
    cases u <;> cases v <;> simp [blockGraph] at h ⊢⟩
  refine ⟨G, Classical.decRel _, hbip.of_hom ⟨e, fun h => h⟩, ?_, ?_⟩
  · let : Nonempty (Fin (8 * n)) := ⟨⟨0, by omega⟩⟩
    refine le_antisymm ((G.minDegree_le_degree (e.symm (.inl (0, ⟨0, hn⟩)))).trans <| by
        rw [hdeg, e.apply_symm_apply, hdl]; simp [lB])
      (G.le_minDegree_of_forall_le_degree _ fun v => by
        rw [hdeg]; rcases e v with ⟨b, i⟩ | ⟨b, i⟩ <;> simp only [hdl, hdr, lB, rB] <;> split_ifs <;> omega)
  · refine mult3 G (d := n + 1) ?_ fun d => ?_ <;> rw [hcnt] <;> split_ifs <;> omega
