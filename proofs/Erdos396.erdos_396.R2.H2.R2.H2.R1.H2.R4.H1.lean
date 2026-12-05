import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4

/-!
# Equivalence of higher base-`p` carries and digits above `p / 2`

For an odd prime `p` and `n` with `2 * (n % p) < p`, the base-`p` remainder recurrence
`n % p ^ (j + 1) = n % p ^ j + p ^ j * ((n / p ^ j) % p)` shows that a carry occurs
at some `p ^ j` (`j ≥ 2`) if and only if some digit `(n / p ^ r) % p` (`r ≥ 1`)
satisfies `p < 2 * ((n / p ^ r) % p)`.
-/

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R4
-- Credit: @tarnhold

private lemma mod_pow_succ_eq (n p j : ℕ) :
    n % p ^ (j + 1) = n % p ^ j + p ^ j * ((n / p ^ j) % p) := by
  rw [pow_succ, Nat.mod_mul]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4.H1 := by
  intro n p hp hp2 h0
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  constructor
  · intro h
    by_contra hall
    push Not at hall
    have hlt : ∀ j : ℕ, 2 * (n % p ^ j) < p ^ j := by
      intro j
      induction j with
      | zero => simp [Nat.mod_one]
      | succ j ih =>
        rw [mod_pow_succ_eq, pow_succ]
        have hd : 2 * ((n / p ^ j) % p) < p := by
          cases j with
          | zero => simpa using h0
          | succ k =>
            have hle := hall (k + 1) (by omega)
            omega
        have hd' : 2 * ((n / p ^ j) % p) + 1 ≤ p := hd
        have hmul : p ^ j * (2 * ((n / p ^ j) % p) + 1) ≤ p ^ j * p :=
          Nat.mul_le_mul_left (p ^ j) hd'
        linarith
    obtain ⟨j, _, hj⟩ := h
    exact (not_le_of_gt (hlt j)) hj
  · rintro ⟨r, hr, hdig⟩
    refine ⟨r + 1, by omega, ?_⟩
    rw [mod_pow_succ_eq, pow_succ, Nat.mul_add]
    have hmul := Nat.mul_le_mul_left (p ^ r) (le_of_lt hdig)
    have hassoc : p ^ r * (2 * (n / p ^ r % p)) = 2 * (p ^ r * (n / p ^ r % p)) := by ring
    omega
