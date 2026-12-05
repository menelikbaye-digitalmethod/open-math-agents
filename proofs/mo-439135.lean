import OMAStatements.S_mo_439135
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439135.main := by
  intro V _ G c a b d hab had hbd hca hcb hcd hnab hnad hnbd
  rintro ⟨f, r, _, hr, hf⟩
  have ha := (hf c a hca.ne).mp hca
  have hb := (hf c b hcb.ne).mp hcb
  have hd := (hf c d hcd.ne).mp hcd
  have hab' : r ≤ dist (f a) (f b) := le_of_not_gt (fun h => hnab ((hf a b hab).mpr h))
  have had' : r ≤ dist (f a) (f d) := le_of_not_gt (fun h => hnad ((hf a d had).mpr h))
  have hbd' : r ≤ dist (f b) (f d) := le_of_not_gt (fun h => hnbd ((hf b d hbd).mpr h))
  simp only [Real.dist_eq, abs_lt] at ha hb hd
  simp only [Real.dist_eq, le_abs] at hab' had' hbd'
  rcases hab' with h | h <;> rcases had' with k | k <;>
    rcases hbd' with l | l <;> linarith
