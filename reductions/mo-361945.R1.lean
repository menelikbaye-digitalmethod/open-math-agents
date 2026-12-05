import OMAStatements.S_mo_361945

namespace OMA.R_mo_361945_R1
open OMA.S_mo_361945
open Filter
open scoped Topology
def H1 : Prop := ∃ᶠ n : ℕ in atTop, exponent n ≤ 0
def H2 : Prop := ∀ x y : ℝ, 1<x → x≤y → conv x → conv y
def H3 : Prop := (∀ᶠ n : ℕ in atTop, exponent n ≤ -(n:ℝ)) → ∀ x : ℝ, 1<x → conv x

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_361945.main := by
  intro h h2 h3
  refine ⟨?_,h2,h3⟩
  intro x hx h1 hc
  have he := hc.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  obtain ⟨n,hn,hlt⟩ := (h.and_eventually he).exists
  exact (not_lt_of_ge (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx h1 hn)) hlt

end OMA.R_mo_361945_R1
