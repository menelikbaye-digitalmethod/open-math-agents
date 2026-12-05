import OMAStatements.S_mo_164749

theorem OMA.solution : type_of% @OMA.S_mo_164749.main :=
  ⟨fun t => ⟨13393879771130298181598037002227531234569402488775521078140395611119793171992497530106585825054871287387708230249894365550186057431531343083492510657544448 / 4 ^ t.1 % 4, by omega⟩, fun j => j.castLE (by omega), (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide +kernel, by simp⟩⟩
