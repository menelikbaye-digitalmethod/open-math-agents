import FormalConjectures.ErdosProblems.«902»

-- Problem: Erdős Problem 902 — f two
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/902.lean:130 (declaration Erdos902.erdos_902.variants.f_two)
/-! Tournament counting: shortened adaptation of @luciusacarr’s merged proof, using the double-counting method in Wilder’s Erdos902Counting.lean. -/
-- Credit: @jaredwilder; original merged proof @luciusacarr
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset

theorem OMA.solution : type_of% @Erdos902.erdos_902.variants.f_two := by
  refine le_antisymm Erdos902.f_two_le (le_csInf ⟨7, ?_⟩ ?_)
  · exact ⟨by norm_num, ⟨fun a b => b - a ∈ ({1, 2, 4} : Finset (Fin 7))⟩,
      ⟨by decide, by decide⟩, by unfold Erdos902.HasPropertyS; decide +kernel⟩
  · rintro m ⟨hm, G, hG, hS⟩
    classical
    have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
    have noLoop {a b} (h : G.Adj a b) : a ≠ b := fun e => hG.1 a (e ▸ h)
    let edge (x y : Fin m) : ℕ := if G.Adj x y then 1 else 0
    have indeg (v) : 3 ≤ ∑ x, edge x v := by
      simp only [edge, ← card_filter]
      have common (u) (hu : u ≠ v) : ∃ a, G.Adj a v ∧ G.Adj a u := by
        obtain ⟨a, -, ha⟩ := hS {v, u} (card_pair hu.symm)
        exact ⟨a, ha v (by simp), ha u (by simp)⟩
      obtain ⟨u, hu⟩ := exists_ne v
      obtain ⟨a, ha, _⟩ := common u hu
      obtain ⟨b, hb, hba⟩ := common a (noLoop ha)
      obtain ⟨c, hc, hcb⟩ := common b (noLoop hb)
      have hac : a ≠ c := fun e => (hG.2 a b (noLoop hba).symm).1 (e ▸ hcb) hba
      exact (card_eq_three.2 ⟨a, b, c, (noLoop hba).symm, hac, (noLoop hcb).symm, rfl⟩).symm.le.trans
        (card_le_card (by simp [insert_subset_iff, ha, hb, hc]))
    have oneEdge (x y : Fin m) : edge x y + edge y x + (if x = y then 1 else 0) = 1 := by
      by_cases h : x = y
      · subst y; simp [edge, hG.1]
      · by_cases e : G.Adj y x <;> simp [edge, h, e, hG.2 x y h]
    have total : ∑ y, ∑ x, (edge x y + edge y x + (if x = y then 1 else 0)) = m * m := by
      simp [oneEdge]
    simp [sum_add_distrib, sum_comm (f := fun y x => edge y x)] at total
    have lower : m * 3 ≤ ∑ v, ∑ x, edge x v := by
      simpa using sum_le_sum fun v (_ : v ∈ univ) => indeg v
    exact Nat.le_of_mul_le_mul_left (by nlinarith : m * 7 ≤ m * m) (by omega)
