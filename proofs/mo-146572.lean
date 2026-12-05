import OMAStatements.S_mo_146572
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_146572.main := by
  intro n a hn ha
  rcases Nat.lt_or_ge a 2 with h1 | h2
  · have : a = 1 := by omega
    subst this
    simp
  · have hlt : 1 < a ^ n := Nat.one_lt_pow hn.ne' h2
    obtain ⟨m, hm⟩ : ∃ m, m = a ^ n - 1 := ⟨_, rfl⟩
    rw [← hm]
    have hm1 : a ^ n = m + 1 := by omega
    have hmpos : 0 < m := by omega
    have : NeZero m := ⟨hmpos.ne'⟩
    have hcop : Nat.Coprime a m := by
      have hd : a ∣ m + 1 := by
        rw [← hm1]; exact dvd_pow_self a hn.ne'
      have : Nat.Coprime (m + 1) m := by simp
      exact Nat.Coprime.coprime_dvd_left hd this
    let u := ZMod.unitOfCoprime a hcop
    have hu : ∀ j : ℕ, ((u ^ j : (ZMod m)ˣ) : ZMod m) = ((a ^ j : ℕ) : ZMod m) := by
      intro j
      simp [u]
    have hord : orderOf u = n := by
      rw [orderOf_eq_iff hn]
      refine ⟨?_, ?_⟩
      · apply Units.ext
        rw [hu]
        have : ((a ^ n : ℕ) : ZMod m) = ((m + 1 : ℕ) : ZMod m) := by rw [hm1]
        rw [this]
        simp
      · intro j hjn hj0 hj1
        have h3 : ((a ^ j : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
          have := congrArg (fun x : (ZMod m)ˣ => (x : ZMod m)) hj1
          simpa [hu] using this
        rw [ZMod.natCast_eq_natCast_iff] at h3
        have hpos : 1 ≤ a ^ j := Nat.one_le_pow _ _ (by omega)
        have h4 := (Nat.modEq_iff_dvd' hpos).1 h3.symm
        have h5 := Nat.le_of_dvd (by
          have : a ^ j > 1 := Nat.one_lt_pow hj0.ne' h2
          omega) h4
        have h6 : a ^ j < a ^ n := Nat.pow_lt_pow_right h2 hjn
        omega
    rw [← hord, ← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
