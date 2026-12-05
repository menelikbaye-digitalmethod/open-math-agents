import OMAStatements.S_mo_449316


open OMA.S_mo_449316

theorem OMA.solution : type_of% @OMA.S_mo_449316.main := by
  intro G _ H f
  constructor
  · intro hf
    refine ⟨fun g => f g * g⁻¹, ?_, ?_⟩
    · intro g h hh
      have h1 : f (g * h) = f g * h := hf g h hh
      calc
        f (g * h) * (g * h)⁻¹ = (f g * h) * (g * h)⁻¹ := by rw [h1]
        _ = f g * g⁻¹ := by group
    · intro g
      group
  · rintro ⟨F, hF, hfg⟩ g h hh
    rw [hfg (g * h), hfg g, hF g h hh]
    group
