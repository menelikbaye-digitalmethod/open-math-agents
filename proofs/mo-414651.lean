import OMAStatements.S_mo_414651
import Mathlib
open OMA.S_mo_414651

theorem OMA.solution : type_of% @OMA.S_mo_414651.main := by
  intro F hK hp
  constructor
  · intro r
    have H := hp r.val K
    rw [hK] at H
    exact H.trans r.property
  intro x
  have hr : pair (rootPart x) K = 0 := by
    simp [rootPart, pair, K, Fin.sum_univ_succ] <;> ring
  refine ⟨hr, ?_⟩
  intro g hg y
  have he : (3:ℤ) • F x = (g ⟨rootPart x,hr⟩).val + pair x K • K := by
    rw [hg]
    change (3:ℤ) • F x = F ((3:ℤ) • x - pair x K • K) + pair x K • K
    rw [map_sub, F.map_smul, F.map_smul, hK, sub_add_cancel]
  rw [← he]
  constructor
  · rintro rfl
    rfl
  intro hy
  apply Prod.ext
  · have H := congrArg Prod.fst hy
    change (3:ℤ)*y.1 = 3*(F x).1 at H
    omega
  · funext i
    have H := congrArg (fun z : Pic => z.2 i) hy
    change (3:ℤ)*y.2 i = 3*(F x).2 i at H
    omega
