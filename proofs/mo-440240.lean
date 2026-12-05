import OMAStatements.S_mo_440240

theorem OMA.solution : type_of% @OMA.S_mo_440240.main := by
  intro f g x f1 f2 g1 g2 hf hf' hg hg'
  have e1 : deriv f x = f1 := hf.deriv
  have e2 : deriv g x = g1 := hg.deriv
  have := (hf.mul hg').sub (hg.mul hf')
  have hv : f x * g2 - g x * f2 = f1 * deriv g x + f x * g2 - (g1 * deriv f x + g x * f2) := by
    rw [e1, e2]; ring
  rw [hv]
  exact this
