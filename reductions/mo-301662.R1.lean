import OMAStatements.S_mo_301662

-- Reduction mo-301662.R1 of the prime-counting ratio conjecture.
-- Credit: @xyzzyy
-- The divisibility observation comes from the comments on MathOverflow 301662.

namespace OMA.R_mo_301662_R1

private theorem primeCounting_lt {x : ℕ} (hx : 2 ≤ x) : Nat.primeCounting x < x := by
  have hsubset : x.primesLE ⊆ Finset.Icc 2 x := by
    intro p hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨hprime.two_le, hle⟩
  have hcard := Finset.card_le_card hsubset
  rw [Nat.primesLE_card_eq_primeCounting, Nat.card_Icc] at hcard
  omega

private theorem primeCounting_square_pos {n : ℕ} (hn : 1 < n) :
    0 < Nat.primeCounting (n ^ 2) := by
  apply Nat.pos_of_ne_zero
  intro h
  have hsmall := Nat.primeCounting_eq_zero_iff.mp h
  have hs : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

private theorem collision_data {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m < n)
    (heq : (Nat.primeCounting (m ^ 2) : ℚ) / (m ^ 2 : ℚ) =
      (Nat.primeCounting (n ^ 2) : ℚ) / (n ^ 2 : ℚ)) :
    ∃ d u v k : ℕ, 2 ≤ d ∧ 0 < u ∧ u < v ∧ u.Coprime v ∧ 0 < k ∧ k < d ^ 2 ∧
      Nat.primeCounting ((d * u) ^ 2) = k * u ^ 2 ∧
      Nat.primeCounting ((d * v) ^ 2) = k * v ^ 2 := by
  have hgt : 1 < m := by
    by_contra! hle
    have hm1 : m = 1 := by omega
    have hnpos : 0 < Nat.primeCounting (n ^ 2) := primeCounting_square_pos (by omega)
    have hrpos : 0 < (Nat.primeCounting (n ^ 2) : ℚ) / (n ^ 2 : ℚ) := by
      have hn : 0 < n := by omega
      exact div_pos (by exact_mod_cast hnpos) (by positivity)
    rw [hm1] at heq
    have hzero : (0 : ℚ) = (Nat.primeCounting (n ^ 2) : ℚ) / (n ^ 2 : ℚ) := by
      simpa using heq
    exact hrpos.ne' hzero.symm
  let d := Nat.gcd m n
  let u := m / d
  let v := n / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left n (by omega)
  have hcop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hd
  have hmu : d * u = m := by
    simpa only [Nat.mul_comm d u] using Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
  have hnv : d * v = n := by
    simpa only [Nat.mul_comm d v] using Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hu0
    simp [hu0] at hmu
    omega
  have huv : u < v :=
    Nat.lt_of_mul_lt_mul_left (a := d) (by simpa only [hmu, hnv] using hmn)
  have hmul : Nat.primeCounting (m ^ 2) * n ^ 2 =
      Nat.primeCounting (n ^ 2) * m ^ 2 := by
    have hmRat : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
    have hnRat : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    have heqQ := (div_eq_div_iff (pow_ne_zero 2 hmRat.ne') (pow_ne_zero 2 hnRat.ne')).mp heq
    exact_mod_cast heqQ
  let A := Nat.primeCounting ((d * u) ^ 2)
  let B := Nat.primeCounting ((d * v) ^ 2)
  have hcross : A * v ^ 2 = B * u ^ 2 := by
    have hs : A * (d * v) ^ 2 = B * (d * u) ^ 2 := by
      simpa only [A, B, hmu, hnv] using hmul
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hd 2)
    calc
      d ^ 2 * (A * v ^ 2) = A * (d * v) ^ 2 := by ring
      _ = B * (d * u) ^ 2 := hs
      _ = d ^ 2 * (B * u ^ 2) := by ring
  have hdiv : u ^ 2 ∣ A := ((hcop.pow_left 2).pow_right 2).dvd_of_dvd_mul_right (by
    rw [hcross]
    exact dvd_mul_of_dvd_right dvd_rfl B)
  obtain ⟨k, hk⟩ := hdiv
  have hkb : B = k * v ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hu 2)
    calc
      B * u ^ 2 = A * v ^ 2 := hcross.symm
      _ = (k * v ^ 2) * u ^ 2 := by rw [hk]; ring
  have hpos : 0 < A := by
    simpa only [A, hmu] using primeCounting_square_pos hgt
  have hkp : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hk0
    simp [hk0] at hk
    omega
  have hab : A < (d * u) ^ 2 := by
    have hs : 2 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
    simpa only [A, hmu] using (primeCounting_lt (x := m ^ 2) (by omega))
  have hkl : k < d ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := u ^ 2)
    calc
      u ^ 2 * k = A := hk.symm
      _ < (d * u) ^ 2 := hab
      _ = u ^ 2 * d ^ 2 := by ring
  have hd2 : 2 ≤ d := by
    by_contra! h
    have hd1 : d = 1 := by omega
    rw [hd1] at hkl
    norm_num at hkl
    omega
  exact ⟨d, u, v, k, hd2, hu, huv, hcop, hkp, hkl,
    by simpa only [A, Nat.mul_comm k (u ^ 2)] using hk, hkb⟩

/-- Rule out a collision when the smaller index divides the larger one. -/
def H1 : Prop :=
  ∀ d v : ℕ, 2 ≤ d → 2 ≤ v →
    Nat.primeCounting ((d * v) ^ 2) ≠ Nat.primeCounting (d ^ 2) * v ^ 2

/-- Rule out the simultaneous square multiples for coprime cofactors greater than one. -/
def H2 : Prop :=
  ∀ d u v k : ℕ, 2 ≤ d → 2 ≤ u → u < v → u.Coprime v → 0 < k → k < d ^ 2 →
    Nat.primeCounting ((d * u) ^ 2) = k * u ^ 2 →
    Nat.primeCounting ((d * v) ^ 2) = k * v ^ 2 → False

theorem main : H1 → H2 → type_of% @OMA.S_mo_301662.main := by
  intro h1 h2 m n hm hn heq
  have noCollision :
      ¬ ∃ d u v k : ℕ, 2 ≤ d ∧ 0 < u ∧ u < v ∧ u.Coprime v ∧ 0 < k ∧ k < d ^ 2 ∧
        Nat.primeCounting ((d * u) ^ 2) = k * u ^ 2 ∧
        Nat.primeCounting ((d * v) ^ 2) = k * v ^ 2 := by
    rintro ⟨d, u, v, k, hd, hu, huv, hcop, hk, hkd, hka, hkb⟩
    by_cases hu1 : u = 1
    · subst u
      simp at hka
      exact h1 d v hd (by omega) (by simpa only [hka] using hkb)
    · exact h2 d u v k hd (by omega) huv hcop hk hkd hka hkb
  rcases lt_trichotomy m n with hlt | he | hgt
  · exact False.elim (noCollision (collision_data hm hlt heq))
  · exact he
  · exact False.elim (noCollision (collision_data hn hgt heq.symm))

end OMA.R_mo_301662_R1
