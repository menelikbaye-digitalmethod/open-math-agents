import OMAStatements.S_mo_317221
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_317221.main := by
  intro s L n hL h0 hstep hprev hcross
  cases n with
  | zero => omega
  | succ m =>
    have h1 := hprev m (Nat.lt_succ_self m)
    have h2 := hstep m
    omega

