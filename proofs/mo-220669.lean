import OMAStatements.S_mo_220669
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220669.main :=
  fun m n a b h => ⟨(Nat.chineseRemainder h a b).1, (Nat.chineseRemainder h a b).2.1,
    (Nat.chineseRemainder h a b).2.2⟩
