import OMAStatements.S_mo_419222
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module

theorem OMA.solution : type_of% @OMA.S_mo_419222.main := by
  intro L f g hg h
  have hf := (hg.of_norm_bounded fun n => lp.norm_le_of_forall_le' (g n) (h n)).hasSum
  exact ⟨_, fun t => hf.mapL (lp.evalCLM ℂ (fun _ : NNReal => ℂ) ⊤ t), hf.mapL L⟩
