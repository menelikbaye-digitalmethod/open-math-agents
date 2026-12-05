import OMAStatements.S_mo_361714
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_361714.main := by
  intro n hn a b c ha hb hc
  have h : FermatLastTheoremFor n := by
    rcases hn with h3 | h4
    · exact FermatLastTheoremFor.mono h3 fermatLastTheoremThree
    · exact FermatLastTheoremFor.mono h4 fermatLastTheoremFour
  exact h a b c ha.ne' hb.ne' hc.ne'
