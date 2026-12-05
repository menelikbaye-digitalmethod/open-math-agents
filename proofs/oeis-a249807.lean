import OMAStatements.S_oeis_a249807

namespace OMA.S_oeis_a249807

private theorem nextSquares_nonempty (hF : hardyLittlewoodF) (total : ℕ)
    (htotal : 0 < total) : (nextSquares total).Nonempty := by
  have hdisc : ¬ IsSquare ((0 : ℤ)^2 - 4 * 1 * (total : ℤ)) := by
    rintro ⟨r, hr⟩
    have htotalZ : 0 < (total : ℤ) := by exact_mod_cast htotal
    linarith [mul_self_nonneg r]
  have hprimeValues := (hF 1 0 (total : ℤ) (by norm_num) (by simp)
    (by norm_num) hdisc).1
  obtain ⟨p, hp, m, hm, hvalue⟩ := hprimeValues.nonempty
  refine ⟨m^2, pow_pos hm _, ⟨m, pow_two m⟩, ?_⟩
  have hcast : ((total + m^2 : ℕ) : ℤ) = (p : ℤ) := by
    push_cast
    simpa [add_comm] using hvalue
  have heq : total + m^2 = p := by exact_mod_cast hcast
  exact heq ▸ hp

private theorem state_exists (hF : hardyLittlewoodF) (n : ℕ) :
    ∃ total s : ℕ, state n = some (total, s) ∧ 0 < total := by
  classical
  induction n with
  | zero => exact ⟨1, 1, rfl, Nat.one_pos⟩
  | succ n ih =>
    obtain ⟨total, s, hstate, htotal⟩ := ih
    have h := nextSquares_nonempty hF total htotal
    refine ⟨total + Nat.find h, Nat.find h, ?_, by omega⟩
    simp [state, hstate, nextTerm, h]

end OMA.S_oeis_a249807

theorem OMA.solution : type_of% @OMA.S_oeis_a249807.main := by
  intro hF n
  obtain ⟨total, s, hstate, _⟩ := OMA.S_oeis_a249807.state_exists hF n
  exact ⟨s, by simp [OMA.S_oeis_a249807.a, hstate]⟩
