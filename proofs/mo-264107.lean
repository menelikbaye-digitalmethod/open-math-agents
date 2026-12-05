import OMAStatements.S_mo_264107
import Mathlib

open OMA.S_mo_264107 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_264107.main := by
  intro L _ _ _ μ hμtop hμ
  classical
  have K : ∀ a : L, ∑ b ∈ univ.filter (a ≤ ·), coatomSum b = if a = ⊤ then 1 else 0 := by
    intro a
    simp only [coatomSum]
    rw [sum_comm]
    simp [sum_ite_eq]
    rw [← sum_filter, show coatoms.powerset.filter (fun x : Finset L => ∀ b ∈ x, a ≤ b) = (coatoms.filter (a ≤ ·)).powerset by ext; simp [subset_iff]; grind, sum_powerset_neg_one_pow_card]
    congr 1; simp [filter_eq_empty_iff, coatoms]
    exact ⟨fun h => (eq_top_or_exists_le_coatom a).resolve_right fun ⟨c, hc, hac⟩ => h hc hac, by rintro rfl c hc h; exact hc.1 (top_le_iff.1 h)⟩
  intro a
  induction a using WellFoundedGT.induction with
  | _ a ih =>
  have k := K a
  rw [show univ.filter (a ≤ ·) = insert a (strictUpper a) by ext; simp [strictUpper, le_iff_eq_or_lt, eq_comm], sum_insert (by simp [strictUpper])] at k
  by_cases ha : a = ⊤
  · subst ha; simp [strictUpper] at k; rw [hμtop, k]
  · rw [hμ a ha, sum_congr rfl fun b hb => ih b (by simpa [strictUpper] using hb)]; simp [ha] at k; linarith
