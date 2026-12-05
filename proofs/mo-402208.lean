import OMAStatements.S_mo_402208

theorem OMA.solution : type_of% @OMA.S_mo_402208.main := by
  intro p n hp h5
  dsimp
  set a := (p + 3)/6
  have h2 : p % 2 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h6 : p.Coprime 6 := hp.coprime_iff_not_dvd.2 (by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 6) h
    interval_cases p
    · exact (by decide : ¬ 5 ∣ 6) h
    · exact (by decide : ¬ Nat.Prime 6) hp)
  have h1p : 1 < p := by omega
  have hpp : p - 1 < p := by omega
  have hap : a < p := by dsimp [a]; omega
  have hab : p - a < p := by dsimp [a]; omega
  have transport (b r : ℕ) (hb : b < p) (hbr : (6*b) % p = r) :
      n % p = b ↔ (6*n) % p = r := by
    rw [← hbr]
    change n % p = b ↔ (6*n : ℕ) ≡ 6*b [MOD p]
    have he : b % p = b := Nat.mod_eq_of_lt hb
    have eqv : n ≡ b [MOD p] ↔ (6*n : ℕ) ≡ 6*b [MOD p] :=
      ⟨Nat.ModEq.mul_left 6, Nat.ModEq.cancel_left_of_coprime h6⟩
    rw [← eqv]
    change _ ↔ n % p = b % p
    rw [he]
  have cases : p % 6 = 1 ∨ p % 6 = 5 := by omega
  rcases cases with hr | hr
  · have ha : (6*a) % p = p-1 := by
      rw [show 6*a = 0*p + (p-1) by dsimp [a]; omega]
      simp [Nat.mod_eq_of_lt hpp]
    have hb : (6*(p-a)) % p = 1 := by
      rw [show 6*(p-a) = 1 + 5*p by dsimp [a]; omega, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt h1p
    rw [transport a (p-1) hap ha, transport (p-a) 1 hab hb, or_comm]
  · have ha : (6*a) % p = 1 := by
      rw [show 6*a = 1 + 1*p by dsimp [a]; omega, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt h1p
    have hb : (6*(p-a)) % p = p-1 := by
      rw [show 6*(p-a) = (p-1) + 4*p by dsimp [a]; omega, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt hpp
    rw [transport a 1 hap ha, transport (p-a) (p-1) hab hb]