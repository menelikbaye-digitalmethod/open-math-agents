import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R4.H1
-- Credit: @Lexovian

private lemma mod_mul_eq (n a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    n % (a * b) = n % a + a * ((n / a) % b) := by
  set q := n / a
  set rem := n % a
  have hn : a * q + rem = n := Nat.div_add_mod n a
  have hrem : rem < a := Nat.mod_lt n ha
  set Q := q / b
  set d := q % b
  have hq : b * Q + d = q := Nat.div_add_mod q b
  have hd : d + 1 ≤ b := Nat.succ_le_of_lt (Nat.mod_lt q hb)
  have had : a * (d + 1) ≤ a * b := Nat.mul_le_mul_left a hd
  have hlt : rem + a * d < a * b := by
    have : a * (d + 1) = a * d + a := by ring
    linarith
  have hdecomp : n = (rem + a * d) + (a * b) * Q := by
    calc n = a * q + rem := hn.symm
      _ = a * (b * Q + d) + rem := by rw [← hq]
      _ = (rem + a * d) + (a * b) * Q := by ring
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma mod_pow_succ_eq (n p r : ℕ) (hp : 0 < p) :
    n % p ^ (r + 1) = n % p ^ r + p ^ r * ((n / p ^ r) % p) := by
  rw [pow_succ]
  exact mod_mul_eq n (p ^ r) p (pow_pos hp r) hp

private lemma odd_prime_ne_two_mul {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (d : ℕ) :
    p ≠ 2 * d := by
  intro heq
  rcases hp.eq_one_or_self_of_dvd 2 ⟨d, heq⟩ with h | h <;> omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4.H1 := by
  intro n p hp hp2 h0
  constructor
  · rintro ⟨r, hr, hdig⟩
    refine ⟨r + 1, by omega, ?_⟩
    have hmul : p ^ r * p ≤ p ^ r * (2 * ((n / p ^ r) % p)) :=
      Nat.mul_le_mul_left (p ^ r) hdig
    have hexp : 2 * (n % p ^ (r + 1)) = 2 * (n % p ^ r) + p ^ r * (2 * ((n / p ^ r) % p)) := by
      rw [mod_pow_succ_eq n p r hp.pos]
      ring
    have hpow : p ^ (r + 1) = p ^ r * p := pow_succ p r
    omega
  · rintro ⟨j, hj, hcarry⟩
    by_contra hall
    have hbound : ∀ r : ℕ, 1 ≤ r → 2 * ((n / p ^ r) % p) + 1 ≤ p := by
      intro r hr
      have hnot : ¬ p ≤ 2 * ((n / p ^ r) % p) := fun h => hall ⟨r, hr, h⟩
      have hne := odd_prime_ne_two_mul hp hp2 ((n / p ^ r) % p)
      omega
    have hind : ∀ m : ℕ, 2 * (n % p ^ (m + 1)) < p ^ (m + 1) := by
      intro m
      induction m with
      | zero => simpa using h0
      | succ k ih =>
        set r := k + 1
        have hd_le : 2 * ((n / p ^ r) % p) + 1 ≤ p := hbound r (Nat.succ_pos k)
        have hmul : p ^ r * (2 * ((n / p ^ r) % p) + 1) ≤ p ^ r * p :=
          Nat.mul_le_mul_left (p ^ r) hd_le
        have hmul' : p ^ r * (2 * ((n / p ^ r) % p)) + p ^ r ≤ p ^ (r + 1) := by
          calc p ^ r * (2 * ((n / p ^ r) % p)) + p ^ r
              = p ^ r * (2 * ((n / p ^ r) % p) + 1) := by ring
            _ ≤ p ^ r * p := hmul
            _ = p ^ (r + 1) := (pow_succ p r).symm
        have hexp : 2 * (n % p ^ (r + 1)) = 2 * (n % p ^ r) + p ^ r * (2 * ((n / p ^ r) % p)) := by
          rw [mod_pow_succ_eq n p r hp.pos]
          ring
        linarith
    have hj_eq : (j - 1) + 1 = j := by omega
    have hlt := hind (j - 1)
    rw [hj_eq] at hlt
    omega
