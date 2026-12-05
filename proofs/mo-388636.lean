import OMAStatements.S_mo_388636
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_388636.main :=
  fun a b c ha hb hc => fermatLastTheoremThree a b c ha.ne' hb.ne' hc.ne'
