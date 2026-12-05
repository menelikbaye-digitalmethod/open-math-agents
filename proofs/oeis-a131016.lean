import OMAStatements.S_oeis_a131016

open OMA.S_oeis_a131016

theorem OMA.solution : type_of% @OMA.S_oeis_a131016.main := fun s hs => by
  have f {n} : IsSemiprime n → 4 ≤ n := fun ⟨p, q, hp, hq, e⟩ => e ▸ Nat.mul_le_mul hp.two_le hq.two_le
  have := f hs
  have m : s ∈ {m | IsSemiprime m ∧ m ≡ 1 [MOD s - 1]} := ⟨hs, ((Nat.modEq_iff_dvd' (by omega)).2 dvd_rfl).symm⟩
  have h := Nat.sInf_mem ⟨s, m⟩
  have := f h.1
  have := Nat.le_of_dvd (by omega) h.2.symm.dvd'
  exact ⟨s - 1, by omega, le_antisymm (Nat.sInf_le m) (by unfold a; omega)⟩
