import OMAStatements.S_mo_461835

/-!
Proof of `mo-461835`: joint smoothness, initial condition, and ODE derivative for
the explicit linear flow `flow a (t, y₀) = exp (a * t) * y₀`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_461835.main := by
  intro a
  refine ⟨?_, ?_, ?_⟩
  · exact ((contDiff_const.mul contDiff_fst).exp).mul contDiff_snd
  · intro y₀
    simp [OMA.S_mo_461835.flow]
  · intro t y₀
    have hd :
        HasDerivAt (fun s => OMA.S_mo_461835.flow a (s, y₀))
          (Real.exp (a * t) * (a * 1) * y₀) t :=
      (((hasDerivAt_id t).const_mul a).exp).mul_const y₀
    have heq :
        Real.exp (a * t) * (a * 1) * y₀ = a * OMA.S_mo_461835.flow a (t, y₀) := by
      simp only [OMA.S_mo_461835.flow]
      ring
    exact heq ▸ hd
