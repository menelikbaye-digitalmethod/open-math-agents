import OMAReductions.R_oeis_a262061_R1

-- Step oeis-a262061.R1.H1: hypothesis H1 of reduction oeis-a262061.R1

/-- The first 51 primes. -/
def OMA.A262061H1.L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

lemma OMA.A262061H1.table : ∀ i < 51,
    Nat.Prime (OMA.A262061H1.L.getD i 0) ∧ Nat.count Nat.Prime (OMA.A262061H1.L.getD i 0) = i := by
  decide +kernel

lemma OMA.A262061H1.ineq : ∀ n < 50,
    (OMA.A262061H1.L.getD (n + 1) 0) ^ (n + 1) < (OMA.A262061H1.L.getD n 0) ^ (n + 2) := by
  decide +kernel

lemma OMA.A262061H1.nth_eq (i : ℕ) (hi : i < 51) :
    Nat.nth Nat.Prime i = OMA.A262061H1.L.getD i 0 := by
  obtain ⟨h1, h2⟩ := OMA.A262061H1.table i hi
  have := Nat.nth_count h1
  rw [h2] at this
  exact this

lemma OMA.A262061H1.key (a b m : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hm : 0 < m)
    (h : b ^ m < a ^ (m + 1)) :
    (Real.log b / Real.log a) ^ m < Real.exp 1 := by
  have hla : 0 < Real.log a := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hlb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog : (m : ℝ) * Real.log b < ((m : ℝ) + 1) * Real.log a := by
    have h' : ((b : ℝ)) ^ m < (a : ℝ) ^ (m + 1) := by exact_mod_cast h
    have := Real.log_lt_log (by positivity) h'
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this
    exact this
  have hx : Real.log b / Real.log a < 1 + 1 / (m : ℝ) := by
    rw [div_lt_iff₀ hla]
    have : (1 + 1 / (m : ℝ)) * Real.log a = (((m : ℝ) + 1) * Real.log a) / m := by
      field_simp
    rw [this, lt_div_iff₀ hm']
    linarith
  have hx0 : 0 ≤ Real.log b / Real.log a := (div_pos hlb hla).le
  calc (Real.log b / Real.log a) ^ m < (1 + 1 / (m : ℝ)) ^ m :=
        pow_lt_pow_left₀ hx hx0 hm.ne'
    _ < (Real.exp (1 / (m : ℝ))) ^ m := by
        apply pow_lt_pow_left₀ _ (by positivity) hm.ne'
        have := Real.add_one_lt_exp (x := 1 / (m : ℝ)) (by positivity)
        linarith
    _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp

theorem OMA.solution : OMA.R_oeis_a262061_R1.H1 := by
  intro n hn1 hn50
  unfold OMA.S_oeis_a262061.prime
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [OMA.A262061H1.nth_eq (k + 1) (by omega), OMA.A262061H1.nth_eq k (by omega)]
  have h2 : ∀ i < 51, 2 ≤ OMA.A262061H1.L.getD i 0 :=
    fun i hi => (OMA.A262061H1.table i hi).1.two_le
  exact OMA.A262061H1.key _ _ (k + 1) (h2 _ (by omega)) (h2 _ (by omega)) (by omega)
    (OMA.A262061H1.ineq k (by omega))
