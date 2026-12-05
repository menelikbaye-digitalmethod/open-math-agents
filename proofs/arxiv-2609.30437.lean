import OMAStatements.S_arxiv_2609_30437
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30437.main := by
  rintro χ ⟨-, hs, -, hone, hz⟩
  have := congrFun (hs.analyticOnNhd.eq_of_eventuallyEq analyticOnNhd_const (Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos) fun x hx => hone x (abs_le.2 ⟨hx.1.le, hx.2.le⟩))) 3
  rw [hz 3 (by norm_num)] at this
  norm_num at this
