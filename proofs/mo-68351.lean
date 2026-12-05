import OMAStatements.S_mo_68351

namespace RooJac

/-- Each of the 86 consecutive integers starting at 11909319841073626 is divisible by some
`p` with `2 ≤ p ≤ 43` (checked by the kernel). -/
private theorem cover : ∀ i : ℕ, i < 86 →
    ∃ p : ℕ, p < 44 ∧ 2 ≤ p ∧ (11909319841073626 + i) % p = 0 := by
  decide +kernel

end RooJac

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68351.main) := by
  intro h
  obtain ⟨i, hi, hlt⟩ := h 43 (by norm_num) 11909319841073626 (by norm_num)
  obtain ⟨p, hp, hp2, hmod⟩ := RooJac.cover i (by omega)
  have hle : Nat.minFac (11909319841073626 + i) ≤ p :=
    Nat.minFac_le_of_dvd hp2 (Nat.dvd_of_mod_eq_zero hmod)
  omega
