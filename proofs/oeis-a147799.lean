import OMAStatements.S_oeis_a147799

open UniqueFactorizationMonoid

theorem OMA.solution : type_of% @OMA.S_oeis_a147799.main := by
  intro n hn
  have hne : {r : ℕ | ∃ m : ℕ, Nat.Coprime m 7 ∧ m < 7 ^ n ∧
      radical (m * (7 ^ n - m)) = r}.Nonempty :=
    ⟨_, 1, by norm_num, Nat.one_lt_pow (by omega) (by norm_num), rfl⟩
  obtain ⟨m, hm, hlt, hr⟩ := Nat.sInf_mem hne
  unfold OMA.S_oeis_a147799.a
  rw [← hr]
  have hm0 : m ≠ 0 := by
    rintro rfl
    norm_num at hm
  have h0 : m * (7 ^ n - m) ≠ 0 := Nat.mul_ne_zero hm0 (by omega)
  have h7 : Odd (7 ^ n) := Odd.pow (by decide)
  have h2 : 2 ∣ m * (7 ^ n - m) := by
    rcases Nat.even_or_odd m with he | ho
    · exact (even_iff_two_dvd.mp he).mul_right _
    · exact (even_iff_two_dvd.mp (Nat.Odd.sub_odd h7 ho)).mul_left _
  exact even_iff_two_dvd.mpr
    ((dvd_radical_iff_of_irreducible Nat.prime_two.prime.irreducible h0).mpr h2)
