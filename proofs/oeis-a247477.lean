import OMAStatements.S_oeis_a247477


/-- `12` is the only, hence the largest, superdivisor of `300`. -/
theorem a_300 : OMA.S_oeis_a247477.a 300 = 12 := by decide


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a247477.main) := by
  intro h
  have h12 : OMA.S_oeis_a247477.b 12 = 312 := by
    have := congrArg (fun l => l.getD 12 0) h
    simpa using this
  have hle : OMA.S_oeis_a247477.b 12 ≤ 300 := Nat.sInf_le ⟨by norm_num, a_300⟩
  omega
