import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R3.H1:
-- hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R3.
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3.H1 := by
  intro R decreases unique r root q reaches
  have path_le {u v : ℕ} (h : Relation.ReflTransGen R u v) : v ≤ u := by
    induction h with
    | refl => exact le_rfl
    | tail hxy hyz ih => exact (decreases _ _ hyz).le.trans ih
  induction reaches with
  | refl =>
    intro t htr
    rcases htr.cases_tail with h | ⟨p, htp, hpr⟩
    · exact h.symm.le
    · exact False.elim (root p hpr)
  | @tail u v hru huv ih =>
    intro t htv
    rcases htv.cases_tail with h | ⟨w, htw, hwv⟩
    · exact h.symm.le.trans (path_le (hru.tail huv))
    · have heq : u = w := unique u w v huv hwv
      exact ih t (heq.symm ▸ htw)
