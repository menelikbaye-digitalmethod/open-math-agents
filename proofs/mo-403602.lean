import OMAStatements.S_mo_403602
import Mathlib
open OMA.S_mo_403602

theorem OMA.solution : type_of% @OMA.S_mo_403602.main := by
  intro R _
  constructor
  · intro C B _ _ _ _ b
    ext w c
    rfl
  · intro f g hg hc
    apply Finsupp.lhom_ext
    intro p t
    change I₁ g (Finsupp.single p t) = I₀ f (bd (Finsupp.single p t))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := p.1) (b := p.2)
      (fun x _ => hg x) (hc.intervalIntegrable _ _)
    simp [I₁, I₀, bd, Finsupp.linearCombination_single, h]
